module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram109_run : box17503_11_gram43_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram43_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram43_right

private def box17503_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram43_right 0 0 1 8 (150940375035785) false).map Grid.toRows)
private def box17503_11_gram109_left : Option (Grid 11) := box17503_11_gram109_leftRows.map Grid.ofRows
private theorem box17503_11_gram109_left_eq : splitChild? row17503Orientation.signs box17503_11_gram43_right 0 0 1 8 (150940375035785) false = box17503_11_gram109_left := by decide +kernel

private def box17503_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram43_right 0 0 1 8 (150940375035785) true).map Grid.toRows)
private def box17503_11_gram109_right : Option (Grid 11) := box17503_11_gram109_rightRows.map Grid.ofRows
private theorem box17503_11_gram109_right_eq : splitChild? row17503Orientation.signs box17503_11_gram43_right 0 0 1 8 (150940375035785) true = box17503_11_gram109_right := by decide +kernel

private def box17503_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram109_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_11_gram110_run0 : Option (Grid 11) := box17503_11_gram110_run0Rows.map Grid.ofRows
private theorem box17503_11_gram110_run0_eq : (box17503_11_gram109_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_11_gram110_run0 := by decide +kernel

private theorem box17503_11_gram110_run : box17503_11_gram109_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_11_gram110_run0 :=
  box17503_11_gram110_run0_eq

private def box17503_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram110_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram110_left : Option (Grid 11) := box17503_11_gram110_leftRows.map Grid.ofRows
private theorem box17503_11_gram110_left_eq : splitChild? row17503Orientation.signs box17503_11_gram110_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram110_left := by decide +kernel

private def box17503_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram110_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram110_right : Option (Grid 11) := box17503_11_gram110_rightRows.map Grid.ofRows
private theorem box17503_11_gram110_right_eq : splitChild? row17503Orientation.signs box17503_11_gram110_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram110_right := by decide +kernel

private def box17503_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram110_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_11_gram111_run0 : Option (Grid 11) := box17503_11_gram111_run0Rows.map Grid.ofRows
private theorem box17503_11_gram111_run0_eq : (box17503_11_gram110_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_11_gram111_run0 := by decide +kernel

private theorem box17503_11_gram111_run : box17503_11_gram110_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_11_gram111_run0 :=
  box17503_11_gram111_run0_eq

private def box17503_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram111_run0 0 0 1 10 (24707699522148) false).map Grid.toRows)
private def box17503_11_gram111_left : Option (Grid 11) := box17503_11_gram111_leftRows.map Grid.ofRows
private theorem box17503_11_gram111_left_eq : splitChild? row17503Orientation.signs box17503_11_gram111_run0 0 0 1 10 (24707699522148) false = box17503_11_gram111_left := by decide +kernel

private def box17503_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram111_run0 0 0 1 10 (24707699522148) true).map Grid.toRows)
private def box17503_11_gram111_right : Option (Grid 11) := box17503_11_gram111_rightRows.map Grid.ofRows
private theorem box17503_11_gram111_right_eq : splitChild? row17503Orientation.signs box17503_11_gram111_run0 0 0 1 10 (24707699522148) true = box17503_11_gram111_right := by decide +kernel

private def box17503_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram111_left.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184758371837083817387a184a182a1a081))).map Grid.toRows)
private def box17503_11_gram112_run0 : Option (Grid 11) := box17503_11_gram112_run0Rows.map Grid.ofRows
private theorem box17503_11_gram112_run0_eq : (box17503_11_gram111_left.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184758371837083817387a184a182a1a081)) = box17503_11_gram112_run0 := by decide +kernel

private def box17503_11_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram112_run0.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184))).map Grid.toRows)
private def box17503_11_gram112_run8 : Option (Grid 11) := box17503_11_gram112_run8Rows.map Grid.ofRows
private theorem box17503_11_gram112_run8_eq : (box17503_11_gram112_run0.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184)) = box17503_11_gram112_run8 := by decide +kernel

private def box17503_11_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram112_run8.bind (run row17503Orientation.signs 6 0x976292a172a1a9819781a871))).map Grid.toRows)
private def box17503_11_gram112_run16 : Option (Grid 11) := box17503_11_gram112_run16Rows.map Grid.ofRows
private theorem box17503_11_gram112_run16_eq : (box17503_11_gram112_run8.bind (run row17503Orientation.signs 6 0x976292a172a1a9819781a871)) = box17503_11_gram112_run16 := by decide +kernel

private theorem box17503_11_gram112_run : box17503_11_gram111_left.bind (run row17503Orientation.signs 22 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184758371837083817387a184a182a1a081) = box17503_11_gram112_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184758371837083817387a184a182a1a081 box17503_11_gram112_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184 box17503_11_gram112_run8_eq (box17503_11_gram112_run16_eq))

def box17503_11_gram112 : Tree 11 := .close 22 0x976292a172a1a9819781a871a251873121a021a85187a087a2859184758371837083817387a184a182a1a081
private theorem box17503_11_gram112_checked : box17503_11_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram111_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram112_run (by decide +kernel)

private def box17503_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram111_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram113_run0 : Option (Grid 11) := box17503_11_gram113_run0Rows.map Grid.ofRows
private theorem box17503_11_gram113_run0_eq : (box17503_11_gram111_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram113_run0 := by decide +kernel

private theorem box17503_11_gram113_run : box17503_11_gram111_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram113_run0 :=
  box17503_11_gram113_run0_eq

private def box17503_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram113_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram113_left : Option (Grid 11) := box17503_11_gram113_leftRows.map Grid.ofRows
private theorem box17503_11_gram113_left_eq : splitChild? row17503Orientation.signs box17503_11_gram113_run0 0 0 1 8 (126722505192529) false = box17503_11_gram113_left := by decide +kernel

private def box17503_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram113_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram113_right : Option (Grid 11) := box17503_11_gram113_rightRows.map Grid.ofRows
private theorem box17503_11_gram113_right_eq : splitChild? row17503Orientation.signs box17503_11_gram113_run0 0 0 1 8 (126722505192529) true = box17503_11_gram113_right := by decide +kernel

private def box17503_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram113_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_11_gram114_run0 : Option (Grid 11) := box17503_11_gram114_run0Rows.map Grid.ofRows
private theorem box17503_11_gram114_run0_eq : (box17503_11_gram113_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_11_gram114_run0 := by decide +kernel

private theorem box17503_11_gram114_run : box17503_11_gram113_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_11_gram114_run0 :=
  box17503_11_gram114_run0_eq

def box17503_11_gram114 : Tree 11 := .close 2 0x817387a1
private theorem box17503_11_gram114_checked : box17503_11_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram114_run (by decide +kernel)

private def box17503_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram113_right.bind (run row17503Orientation.signs 8 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a851a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram115_run0 : Option (Grid 11) := box17503_11_gram115_run0Rows.map Grid.ofRows
private theorem box17503_11_gram115_run0_eq : (box17503_11_gram113_right.bind (run row17503Orientation.signs 8 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a851a8918487a3518384a1a381a0818031)) = box17503_11_gram115_run0 := by decide +kernel

private def box17503_11_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram115_run0.bind (run row17503Orientation.signs 8 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a8))).map Grid.toRows)
private def box17503_11_gram115_run8 : Option (Grid 11) := box17503_11_gram115_run8Rows.map Grid.ofRows
private theorem box17503_11_gram115_run8_eq : (box17503_11_gram115_run0.bind (run row17503Orientation.signs 8 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a8)) = box17503_11_gram115_run8 := by decide +kernel

private def box17503_11_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram115_run8.bind (run row17503Orientation.signs 8 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083))).map Grid.toRows)
private def box17503_11_gram115_run16 : Option (Grid 11) := box17503_11_gram115_run16Rows.map Grid.ofRows
private theorem box17503_11_gram115_run16_eq : (box17503_11_gram115_run8.bind (run row17503Orientation.signs 8 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083)) = box17503_11_gram115_run16 := by decide +kernel

private def box17503_11_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram115_run16.bind (run row17503Orientation.signs 7 0x802121a021a9a0879276a2857285))).map Grid.toRows)
private def box17503_11_gram115_run24 : Option (Grid 11) := box17503_11_gram115_run24Rows.map Grid.ofRows
private theorem box17503_11_gram115_run24_eq : (box17503_11_gram115_run16.bind (run row17503Orientation.signs 7 0x802121a021a9a0879276a2857285)) = box17503_11_gram115_run24 := by decide +kernel

private theorem box17503_11_gram115_run : box17503_11_gram113_right.bind (run row17503Orientation.signs 31 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a851a8918487a3518384a1a381a0818031) = box17503_11_gram115_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a851a8918487a3518384a1a381a0818031 box17503_11_gram115_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a8 box17503_11_gram115_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083 box17503_11_gram115_run16_eq (box17503_11_gram115_run24_eq)))

def box17503_11_gram115 : Tree 11 := .close 31 0x802121a021a9a0879276a28572859781873182a0a980a087a28571837083904387a175a182a14381a251904175a851a8918487a3518384a1a381a0818031
private theorem box17503_11_gram115_checked : box17503_11_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram113_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram115_run (by decide +kernel)

def box17503_11_gram113 : Tree 11 := .split 1 0xa041 1 8 (126722505192529) box17503_11_gram114 box17503_11_gram115
private theorem box17503_11_gram113_checked : box17503_11_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram113_run box17503_11_gram113_left_eq box17503_11_gram113_right_eq box17503_11_gram114_checked box17503_11_gram115_checked

def box17503_11_gram111 : Tree 11 := .split 3 0x53a882a5a285 1 10 (24707699522148) box17503_11_gram112 box17503_11_gram113
private theorem box17503_11_gram111_checked : box17503_11_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram110_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram111_run box17503_11_gram111_left_eq box17503_11_gram111_right_eq box17503_11_gram112_checked box17503_11_gram113_checked

private def box17503_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram110_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_11_gram116_run0 : Option (Grid 11) := box17503_11_gram116_run0Rows.map Grid.ofRows
private theorem box17503_11_gram116_run0_eq : (box17503_11_gram110_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a25151a8518353a8a381)) = box17503_11_gram116_run0 := by decide +kernel

private def box17503_11_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram116_run0.bind (run row17503Orientation.signs 5 0xa28582a1a28582a1a285))).map Grid.toRows)
private def box17503_11_gram116_run8 : Option (Grid 11) := box17503_11_gram116_run8Rows.map Grid.ofRows
private theorem box17503_11_gram116_run8_eq : (box17503_11_gram116_run0.bind (run row17503Orientation.signs 5 0xa28582a1a28582a1a285)) = box17503_11_gram116_run8 := by decide +kernel

private theorem box17503_11_gram116_run : box17503_11_gram110_right.bind (run row17503Orientation.signs 13 0xa28582a1a28582a1a28582a1a28582a1a25151a8518353a8a381) = box17503_11_gram116_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a1a28582a1a28582a1a28582a1a25151a8518353a8a381 box17503_11_gram116_run0_eq (box17503_11_gram116_run8_eq)

private def box17503_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram116_run8 0 0 1 10 (24707699522148) false).map Grid.toRows)
private def box17503_11_gram116_left : Option (Grid 11) := box17503_11_gram116_leftRows.map Grid.ofRows
private theorem box17503_11_gram116_left_eq : splitChild? row17503Orientation.signs box17503_11_gram116_run8 0 0 1 10 (24707699522148) false = box17503_11_gram116_left := by decide +kernel

private def box17503_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram116_run8 0 0 1 10 (24707699522148) true).map Grid.toRows)
private def box17503_11_gram116_right : Option (Grid 11) := box17503_11_gram116_rightRows.map Grid.ofRows
private theorem box17503_11_gram116_right_eq : splitChild? row17503Orientation.signs box17503_11_gram116_run8 0 0 1 10 (24707699522148) true = box17503_11_gram116_right := by decide +kernel

private def box17503_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram116_left.bind (run row17503Orientation.signs 4 0xa87287a182a172a1))).map Grid.toRows)
private def box17503_11_gram117_run0 : Option (Grid 11) := box17503_11_gram117_run0Rows.map Grid.ofRows
private theorem box17503_11_gram117_run0_eq : (box17503_11_gram116_left.bind (run row17503Orientation.signs 4 0xa87287a182a172a1)) = box17503_11_gram117_run0 := by decide +kernel

private theorem box17503_11_gram117_run : box17503_11_gram116_left.bind (run row17503Orientation.signs 4 0xa87287a182a172a1) = box17503_11_gram117_run0 :=
  box17503_11_gram117_run0_eq

def box17503_11_gram117 : Tree 11 := .close 4 0xa87287a182a172a1
private theorem box17503_11_gram117_checked : box17503_11_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram117_run (by decide +kernel)

private def box17503_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram116_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_11_gram118_run0 : Option (Grid 11) := box17503_11_gram118_run0Rows.map Grid.ofRows
private theorem box17503_11_gram118_run0_eq : (box17503_11_gram116_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_11_gram118_run0 := by decide +kernel

private theorem box17503_11_gram118_run : box17503_11_gram116_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_11_gram118_run0 :=
  box17503_11_gram118_run0_eq

def box17503_11_gram118 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_11_gram118_checked : box17503_11_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram118_run (by decide +kernel)

def box17503_11_gram116 : Tree 11 := .split 13 0xa28582a1a28582a1a28582a1a28582a1a25151a8518353a8a381 1 10 (24707699522148) box17503_11_gram117 box17503_11_gram118
private theorem box17503_11_gram116_checked : box17503_11_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram110_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram116_run box17503_11_gram116_left_eq box17503_11_gram116_right_eq box17503_11_gram117_checked box17503_11_gram118_checked

def box17503_11_gram110 : Tree 11 := .split 3 0x408184a18031 8 10 (-124518222493662) box17503_11_gram111 box17503_11_gram116
private theorem box17503_11_gram110_checked : box17503_11_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram109_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram110_run box17503_11_gram110_left_eq box17503_11_gram110_right_eq box17503_11_gram111_checked box17503_11_gram116_checked

private theorem box17503_11_gram119_run : box17503_11_gram109_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram109_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram109_right

private def box17503_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram109_right 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram119_left : Option (Grid 11) := box17503_11_gram119_leftRows.map Grid.ofRows
private theorem box17503_11_gram119_left_eq : splitChild? row17503Orientation.signs box17503_11_gram109_right 0 0 8 10 (-124518222493662) false = box17503_11_gram119_left := by decide +kernel

private def box17503_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram109_right 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram119_right : Option (Grid 11) := box17503_11_gram119_rightRows.map Grid.ofRows
private theorem box17503_11_gram119_right_eq : splitChild? row17503Orientation.signs box17503_11_gram109_right 0 0 8 10 (-124518222493662) true = box17503_11_gram119_right := by decide +kernel

private def box17503_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram119_left.bind (run row17503Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box17503_11_gram120_run0 : Option (Grid 11) := box17503_11_gram120_run0Rows.map Grid.ofRows
private theorem box17503_11_gram120_run0_eq : (box17503_11_gram119_left.bind (run row17503Orientation.signs 2 0x53a8a285)) = box17503_11_gram120_run0 := by decide +kernel

private theorem box17503_11_gram120_run : box17503_11_gram119_left.bind (run row17503Orientation.signs 2 0x53a8a285) = box17503_11_gram120_run0 :=
  box17503_11_gram120_run0_eq

private def box17503_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram120_run0 0 0 1 10 (24707699522148) false).map Grid.toRows)
private def box17503_11_gram120_left : Option (Grid 11) := box17503_11_gram120_leftRows.map Grid.ofRows
private theorem box17503_11_gram120_left_eq : splitChild? row17503Orientation.signs box17503_11_gram120_run0 0 0 1 10 (24707699522148) false = box17503_11_gram120_left := by decide +kernel

private def box17503_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram120_run0 0 0 1 10 (24707699522148) true).map Grid.toRows)
private def box17503_11_gram120_right : Option (Grid 11) := box17503_11_gram120_rightRows.map Grid.ofRows
private theorem box17503_11_gram120_right_eq : splitChild? row17503Orientation.signs box17503_11_gram120_run0 0 0 1 10 (24707699522148) true = box17503_11_gram120_right := by decide +kernel

private def box17503_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram120_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371))).map Grid.toRows)
private def box17503_11_gram121_run0 : Option (Grid 11) := box17503_11_gram121_run0Rows.map Grid.ofRows
private theorem box17503_11_gram121_run0_eq : (box17503_11_gram120_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371)) = box17503_11_gram121_run0 := by decide +kernel

private theorem box17503_11_gram121_run : box17503_11_gram120_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371) = box17503_11_gram121_run0 :=
  box17503_11_gram121_run0_eq

private def box17503_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram121_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram121_left : Option (Grid 11) := box17503_11_gram121_leftRows.map Grid.ofRows
private theorem box17503_11_gram121_left_eq : splitChild? row17503Orientation.signs box17503_11_gram121_run0 0 0 1 8 (175158244879040) false = box17503_11_gram121_left := by decide +kernel

private def box17503_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram121_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram121_right : Option (Grid 11) := box17503_11_gram121_rightRows.map Grid.ofRows
private theorem box17503_11_gram121_right_eq : splitChild? row17503Orientation.signs box17503_11_gram121_run0 0 0 1 8 (175158244879040) true = box17503_11_gram121_right := by decide +kernel

private def box17503_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram121_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a19381438175a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram122_run0 : Option (Grid 11) := box17503_11_gram122_run0Rows.map Grid.ofRows
private theorem box17503_11_gram122_run0_eq : (box17503_11_gram121_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a19381438175a8918487a3518384a1a381a0818031)) = box17503_11_gram122_run0 := by decide +kernel

private def box17503_11_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram122_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a193814381))).map Grid.toRows)
private def box17503_11_gram122_run8 : Option (Grid 11) := box17503_11_gram122_run8Rows.map Grid.ofRows
private theorem box17503_11_gram122_run8_eq : (box17503_11_gram122_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a193814381)) = box17503_11_gram122_run8 := by decide +kernel

private def box17503_11_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram122_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a251))).map Grid.toRows)
private def box17503_11_gram122_run16 : Option (Grid 11) := box17503_11_gram122_run16Rows.map Grid.ofRows
private theorem box17503_11_gram122_run16_eq : (box17503_11_gram122_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a251)) = box17503_11_gram122_run16 := by decide +kernel

private def box17503_11_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram122_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276))).map Grid.toRows)
private def box17503_11_gram122_run24 : Option (Grid 11) := box17503_11_gram122_run24Rows.map Grid.ofRows
private theorem box17503_11_gram122_run24_eq : (box17503_11_gram122_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0a98051879276)) = box17503_11_gram122_run24 := by decide +kernel

private def box17503_11_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram122_run24.bind (run row17503Orientation.signs 3 0x9276976297a1))).map Grid.toRows)
private def box17503_11_gram122_run32 : Option (Grid 11) := box17503_11_gram122_run32Rows.map Grid.ofRows
private theorem box17503_11_gram122_run32_eq : (box17503_11_gram122_run24.bind (run row17503Orientation.signs 3 0x9276976297a1)) = box17503_11_gram122_run32 := by decide +kernel

private theorem box17503_11_gram122_run : box17503_11_gram121_left.bind (run row17503Orientation.signs 35 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a19381438175a8918487a3518384a1a381a0818031) = box17503_11_gram122_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a19381438175a8918487a3518384a1a381a0818031 box17503_11_gram122_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a193814381 box17503_11_gram122_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a251 box17503_11_gram122_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9276976297a192a172a1a251a92121a0a98051879276 box17503_11_gram122_run24_eq (box17503_11_gram122_run32_eq))))

def box17503_11_gram122 : Tree 11 := .close 35 0x9276976297a192a172a1a251a92121a0a98051879276a285904375a182a172a140a19781a2515187a0879083708387a175a19381438175a8918487a3518384a1a381a0818031
private theorem box17503_11_gram122_checked : box17503_11_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram121_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram122_run (by decide +kernel)

private def box17503_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram121_right.bind (run row17503Orientation.signs 8 0x50a8a07370a8a041403187a35183a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram123_run0 : Option (Grid 11) := box17503_11_gram123_run0Rows.map Grid.ofRows
private theorem box17503_11_gram123_run0_eq : (box17503_11_gram121_right.bind (run row17503Orientation.signs 8 0x50a8a07370a8a041403187a35183a3814381a08184318031)) = box17503_11_gram123_run0 := by decide +kernel

private def box17503_11_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram123_run0.bind (run row17503Orientation.signs 4 0x50a8a07370a8a041))).map Grid.toRows)
private def box17503_11_gram123_run8 : Option (Grid 11) := box17503_11_gram123_run8Rows.map Grid.ofRows
private theorem box17503_11_gram123_run8_eq : (box17503_11_gram123_run0.bind (run row17503Orientation.signs 4 0x50a8a07370a8a041)) = box17503_11_gram123_run8 := by decide +kernel

private theorem box17503_11_gram123_run : box17503_11_gram121_right.bind (run row17503Orientation.signs 12 0x50a8a07370a8a041403187a35183a3814381a08184318031) = box17503_11_gram123_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x50a8a07370a8a041403187a35183a3814381a08184318031 box17503_11_gram123_run0_eq (box17503_11_gram123_run8_eq)

private def box17503_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram123_run8 0 0 1 10 (12231384150709) false).map Grid.toRows)
private def box17503_11_gram123_left : Option (Grid 11) := box17503_11_gram123_leftRows.map Grid.ofRows
private theorem box17503_11_gram123_left_eq : splitChild? row17503Orientation.signs box17503_11_gram123_run8 0 0 1 10 (12231384150709) false = box17503_11_gram123_left := by decide +kernel

private def box17503_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram123_run8 0 0 1 10 (12231384150709) true).map Grid.toRows)
private def box17503_11_gram123_right : Option (Grid 11) := box17503_11_gram123_rightRows.map Grid.ofRows
private theorem box17503_11_gram123_right_eq : splitChild? row17503Orientation.signs box17503_11_gram123_run8 0 0 1 10 (12231384150709) true = box17503_11_gram123_right := by decide +kernel

private def box17503_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram123_left.bind (run row17503Orientation.signs 8 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a07375a184a170a140a1a381a941a0415120))).map Grid.toRows)
private def box17503_11_gram124_run0 : Option (Grid 11) := box17503_11_gram124_run0Rows.map Grid.ofRows
private theorem box17503_11_gram124_run0_eq : (box17503_11_gram123_left.bind (run row17503Orientation.signs 8 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a07375a184a170a140a1a381a941a0415120)) = box17503_11_gram124_run0 := by decide +kernel

private def box17503_11_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram124_run0.bind (run row17503Orientation.signs 8 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a073))).map Grid.toRows)
private def box17503_11_gram124_run8 : Option (Grid 11) := box17503_11_gram124_run8Rows.map Grid.ofRows
private theorem box17503_11_gram124_run8_eq : (box17503_11_gram124_run0.bind (run row17503Orientation.signs 8 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a073)) = box17503_11_gram124_run8 := by decide +kernel

private def box17503_11_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram124_run8.bind (run row17503Orientation.signs 8 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381))).map Grid.toRows)
private def box17503_11_gram124_run16 : Option (Grid 11) := box17503_11_gram124_run16Rows.map Grid.ofRows
private theorem box17503_11_gram124_run16_eq : (box17503_11_gram124_run8.bind (run row17503Orientation.signs 8 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381)) = box17503_11_gram124_run16 := by decide +kernel

private def box17503_11_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram124_run16.bind (run row17503Orientation.signs 8 0x4098809490a29052a251403121505187))).map Grid.toRows)
private def box17503_11_gram124_run24 : Option (Grid 11) := box17503_11_gram124_run24Rows.map Grid.ofRows
private theorem box17503_11_gram124_run24_eq : (box17503_11_gram124_run16.bind (run row17503Orientation.signs 8 0x4098809490a29052a251403121505187)) = box17503_11_gram124_run24 := by decide +kernel

private theorem box17503_11_gram124_run : box17503_11_gram123_left.bind (run row17503Orientation.signs 32 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a07375a184a170a140a1a381a941a0415120) = box17503_11_gram124_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a07375a184a170a140a1a381a941a0415120 box17503_11_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a073 box17503_11_gram124_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381 box17503_11_gram124_run16_eq (box17503_11_gram124_run24_eq)))

def box17503_11_gram124 : Tree 11 := .close 32 0x4098809490a29052a2514031215051875087927650a297a187a175a172a14381a251904151a85187a984918487a3a07375a184a170a140a1a381a941a0415120
private theorem box17503_11_gram124_checked : box17503_11_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram123_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram124_run (by decide +kernel)

private def box17503_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram123_right.bind (run row17503Orientation.signs 8 0x97a175a193819041512050a8a984918487a3a07384a170a140a1a381))).map Grid.toRows)
private def box17503_11_gram125_run0 : Option (Grid 11) := box17503_11_gram125_run0Rows.map Grid.ofRows
private theorem box17503_11_gram125_run0_eq : (box17503_11_gram123_right.bind (run row17503Orientation.signs 8 0x97a175a193819041512050a8a984918487a3a07384a170a140a1a381)) = box17503_11_gram125_run0 := by decide +kernel

private def box17503_11_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram125_run0.bind (run row17503Orientation.signs 6 0x97a175a193819041512050a8))).map Grid.toRows)
private def box17503_11_gram125_run8 : Option (Grid 11) := box17503_11_gram125_run8Rows.map Grid.ofRows
private theorem box17503_11_gram125_run8_eq : (box17503_11_gram125_run0.bind (run row17503Orientation.signs 6 0x97a175a193819041512050a8)) = box17503_11_gram125_run8 := by decide +kernel

private theorem box17503_11_gram125_run : box17503_11_gram123_right.bind (run row17503Orientation.signs 14 0x97a175a193819041512050a8a984918487a3a07384a170a140a1a381) = box17503_11_gram125_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x97a175a193819041512050a8a984918487a3a07384a170a140a1a381 box17503_11_gram125_run0_eq (box17503_11_gram125_run8_eq)

private def box17503_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram125_run8 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram125_left : Option (Grid 11) := box17503_11_gram125_leftRows.map Grid.ofRows
private theorem box17503_11_gram125_left_eq : splitChild? row17503Orientation.signs box17503_11_gram125_run8 0 0 8 10 (-136994537865101) false = box17503_11_gram125_left := by decide +kernel

private def box17503_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram125_run8 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram125_right : Option (Grid 11) := box17503_11_gram125_rightRows.map Grid.ofRows
private theorem box17503_11_gram125_right_eq : splitChild? row17503Orientation.signs box17503_11_gram125_run8 0 0 8 10 (-136994537865101) true = box17503_11_gram125_right := by decide +kernel

private def box17503_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram125_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1a25151a850a85187a98487a184a1))).map Grid.toRows)
private def box17503_11_gram126_run0 : Option (Grid 11) := box17503_11_gram126_run0Rows.map Grid.ofRows
private theorem box17503_11_gram126_run0_eq : (box17503_11_gram125_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1a25151a850a85187a98487a184a1)) = box17503_11_gram126_run0 := by decide +kernel

private def box17503_11_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram126_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a1))).map Grid.toRows)
private def box17503_11_gram126_run8 : Option (Grid 11) := box17503_11_gram126_run8Rows.map Grid.ofRows
private theorem box17503_11_gram126_run8_eq : (box17503_11_gram126_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a1)) = box17503_11_gram126_run8 := by decide +kernel

private def box17503_11_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram126_run8.bind (run row17503Orientation.signs 4 0x976297a192a172a1))).map Grid.toRows)
private def box17503_11_gram126_run16 : Option (Grid 11) := box17503_11_gram126_run16Rows.map Grid.ofRows
private theorem box17503_11_gram126_run16_eq : (box17503_11_gram126_run8.bind (run row17503Orientation.signs 4 0x976297a192a172a1)) = box17503_11_gram126_run16 := by decide +kernel

private theorem box17503_11_gram126_run : box17503_11_gram125_left.bind (run row17503Orientation.signs 20 0x976297a192a172a1a251a92121305120321021a9927697a172a1a25151a850a85187a98487a184a1) = box17503_11_gram126_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x976297a192a172a1a251a92121305120321021a9927697a172a1a25151a850a85187a98487a184a1 box17503_11_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a172a1a251a92121305120321021a9927697a1 box17503_11_gram126_run8_eq (box17503_11_gram126_run16_eq))

def box17503_11_gram126 : Tree 11 := .close 20 0x976297a192a172a1a251a92121305120321021a9927697a172a1a25151a850a85187a98487a184a1
private theorem box17503_11_gram126_checked : box17503_11_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram125_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram126_run (by decide +kernel)

private def box17503_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram125_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a05187927675a172a190a140a1a25151a85187a087708387a1))).map Grid.toRows)
private def box17503_11_gram127_run0 : Option (Grid 11) := box17503_11_gram127_run0Rows.map Grid.ofRows
private theorem box17503_11_gram127_run0_eq : (box17503_11_gram125_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a05187927675a172a190a140a1a25151a85187a087708387a1)) = box17503_11_gram127_run0 := by decide +kernel

private def box17503_11_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram127_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a05187927675a172a1))).map Grid.toRows)
private def box17503_11_gram127_run8 : Option (Grid 11) := box17503_11_gram127_run8Rows.map Grid.ofRows
private theorem box17503_11_gram127_run8_eq : (box17503_11_gram127_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a05187927675a172a1)) = box17503_11_gram127_run8 := by decide +kernel

private def box17503_11_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram127_run8.bind (run row17503Orientation.signs 3 0x8094409390a2))).map Grid.toRows)
private def box17503_11_gram127_run16 : Option (Grid 11) := box17503_11_gram127_run16Rows.map Grid.ofRows
private theorem box17503_11_gram127_run16_eq : (box17503_11_gram127_run8.bind (run row17503Orientation.signs 3 0x8094409390a2)) = box17503_11_gram127_run16 := by decide +kernel

private theorem box17503_11_gram127_run : box17503_11_gram125_right.bind (run row17503Orientation.signs 19 0x8094409390a2905292a1a25121a05187927675a172a190a140a1a25151a85187a087708387a1) = box17503_11_gram127_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094409390a2905292a1a25121a05187927675a172a190a140a1a25151a85187a087708387a1 box17503_11_gram127_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390a2905292a1a25121a05187927675a172a1 box17503_11_gram127_run8_eq (box17503_11_gram127_run16_eq))

def box17503_11_gram127 : Tree 11 := .close 19 0x8094409390a2905292a1a25121a05187927675a172a190a140a1a25151a85187a087708387a1
private theorem box17503_11_gram127_checked : box17503_11_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram125_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram127_run (by decide +kernel)

def box17503_11_gram125 : Tree 11 := .split 14 0x97a175a193819041512050a8a984918487a3a07384a170a140a1a381 8 10 (-136994537865101) box17503_11_gram126 box17503_11_gram127
private theorem box17503_11_gram125_checked : box17503_11_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram123_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram125_run box17503_11_gram125_left_eq box17503_11_gram125_right_eq box17503_11_gram126_checked box17503_11_gram127_checked

def box17503_11_gram123 : Tree 11 := .split 12 0x50a8a07370a8a041403187a35183a3814381a08184318031 1 10 (12231384150709) box17503_11_gram124 box17503_11_gram125
private theorem box17503_11_gram123_checked : box17503_11_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram121_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram123_run box17503_11_gram123_left_eq box17503_11_gram123_right_eq box17503_11_gram124_checked box17503_11_gram125_checked

def box17503_11_gram121 : Tree 11 := .split 5 0xa0414031438184a1a371 1 8 (175158244879040) box17503_11_gram122 box17503_11_gram123
private theorem box17503_11_gram121_checked : box17503_11_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram121_run box17503_11_gram121_left_eq box17503_11_gram121_right_eq box17503_11_gram122_checked box17503_11_gram123_checked

private def box17503_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram120_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_11_gram128_run0 : Option (Grid 11) := box17503_11_gram128_run0Rows.map Grid.ofRows
private theorem box17503_11_gram128_run0_eq : (box17503_11_gram120_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram128_run0 := by decide +kernel

private theorem box17503_11_gram128_run : box17503_11_gram120_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram128_run0 :=
  box17503_11_gram128_run0_eq

private def box17503_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram128_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram128_left : Option (Grid 11) := box17503_11_gram128_leftRows.map Grid.ofRows
private theorem box17503_11_gram128_left_eq : splitChild? row17503Orientation.signs box17503_11_gram128_run0 0 0 1 8 (175158244879040) false = box17503_11_gram128_left := by decide +kernel

private def box17503_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram128_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram128_right : Option (Grid 11) := box17503_11_gram128_rightRows.map Grid.ofRows
private theorem box17503_11_gram128_right_eq : splitChild? row17503Orientation.signs box17503_11_gram128_run0 0 0 1 8 (175158244879040) true = box17503_11_gram128_right := by decide +kernel

private def box17503_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram128_left.bind (run row17503Orientation.signs 5 0xa041403175a843818031))).map Grid.toRows)
private def box17503_11_gram129_run0 : Option (Grid 11) := box17503_11_gram129_run0Rows.map Grid.ofRows
private theorem box17503_11_gram129_run0_eq : (box17503_11_gram128_left.bind (run row17503Orientation.signs 5 0xa041403175a843818031)) = box17503_11_gram129_run0 := by decide +kernel

private theorem box17503_11_gram129_run : box17503_11_gram128_left.bind (run row17503Orientation.signs 5 0xa041403175a843818031) = box17503_11_gram129_run0 :=
  box17503_11_gram129_run0_eq

private def box17503_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram129_run0 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram129_left : Option (Grid 11) := box17503_11_gram129_leftRows.map Grid.ofRows
private theorem box17503_11_gram129_left_eq : splitChild? row17503Orientation.signs box17503_11_gram129_run0 0 0 1 10 (37184014893587) false = box17503_11_gram129_left := by decide +kernel

private def box17503_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram129_run0 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram129_right : Option (Grid 11) := box17503_11_gram129_rightRows.map Grid.ofRows
private theorem box17503_11_gram129_right_eq : splitChild? row17503Orientation.signs box17503_11_gram129_run0 0 0 1 10 (37184014893587) true = box17503_11_gram129_right := by decide +kernel

private def box17503_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram129_left.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a1512051a850a8918487a384a1a981a381a081))).map Grid.toRows)
private def box17503_11_gram130_run0 : Option (Grid 11) := box17503_11_gram130_run0Rows.map Grid.ofRows
private theorem box17503_11_gram130_run0_eq : (box17503_11_gram129_left.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a1512051a850a8918487a384a1a981a381a081)) = box17503_11_gram130_run0 := by decide +kernel

private def box17503_11_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram130_run0.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a15120))).map Grid.toRows)
private def box17503_11_gram130_run8 : Option (Grid 11) := box17503_11_gram130_run8Rows.map Grid.ofRows
private theorem box17503_11_gram130_run8_eq : (box17503_11_gram130_run0.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a15120)) = box17503_11_gram130_run8 := by decide +kernel

private def box17503_11_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram130_run8.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781))).map Grid.toRows)
private def box17503_11_gram130_run16 : Option (Grid 11) := box17503_11_gram130_run16Rows.map Grid.ofRows
private theorem box17503_11_gram130_run16_eq : (box17503_11_gram130_run8.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781)) = box17503_11_gram130_run16 := by decide +kernel

private def box17503_11_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram130_run16.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a1))).map Grid.toRows)
private def box17503_11_gram130_run24 : Option (Grid 11) := box17503_11_gram130_run24Rows.map Grid.ofRows
private theorem box17503_11_gram130_run24_eq : (box17503_11_gram130_run16.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a254a1)) = box17503_11_gram130_run24 := by decide +kernel

private def box17503_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram130_run24.bind (run row17503Orientation.signs 3 0xa94242a1a291))).map Grid.toRows)
private def box17503_11_gram130_run32 : Option (Grid 11) := box17503_11_gram130_run32Rows.map Grid.ofRows
private theorem box17503_11_gram130_run32_eq : (box17503_11_gram130_run24.bind (run row17503Orientation.signs 3 0xa94242a1a291)) = box17503_11_gram130_run32 := by decide +kernel

private theorem box17503_11_gram130_run : box17503_11_gram129_left.bind (run row17503Orientation.signs 35 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a1512051a850a8918487a384a1a981a381a081) = box17503_11_gram130_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a1512051a850a8918487a384a1a981a381a081 box17503_11_gram130_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a15120 box17503_11_gram130_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781 box17503_11_gram130_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa94242a1a291a2514251a941a92121a0927691a254a1 box17503_11_gram130_run24_eq (box17503_11_gram130_run32_eq))))

def box17503_11_gram130 : Tree 11 := .close 35 0xa94242a1a291a2514251a941a92121a0927691a254a172a1a25121a05187927675a172a19781a25151a85187a087708387a175a1512051a850a8918487a384a1a981a381a081
private theorem box17503_11_gram130_checked : box17503_11_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram129_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram130_run (by decide +kernel)

private def box17503_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram129_right.bind (run row17503Orientation.signs 5 0x512050a887a3a381a081))).map Grid.toRows)
private def box17503_11_gram131_run0 : Option (Grid 11) := box17503_11_gram131_run0Rows.map Grid.ofRows
private theorem box17503_11_gram131_run0_eq : (box17503_11_gram129_right.bind (run row17503Orientation.signs 5 0x512050a887a3a381a081)) = box17503_11_gram131_run0 := by decide +kernel

private theorem box17503_11_gram131_run : box17503_11_gram129_right.bind (run row17503Orientation.signs 5 0x512050a887a3a381a081) = box17503_11_gram131_run0 :=
  box17503_11_gram131_run0_eq

private def box17503_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram131_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram131_left : Option (Grid 11) := box17503_11_gram131_leftRows.map Grid.ofRows
private theorem box17503_11_gram131_left_eq : splitChild? row17503Orientation.signs box17503_11_gram131_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram131_left := by decide +kernel

private def box17503_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram131_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram131_right : Option (Grid 11) := box17503_11_gram131_rightRows.map Grid.ofRows
private theorem box17503_11_gram131_right_eq : splitChild? row17503Orientation.signs box17503_11_gram131_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram131_right := by decide +kernel

private def box17503_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram131_left.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a25151a850a85187a984918487a184a1a081))).map Grid.toRows)
private def box17503_11_gram132_run0 : Option (Grid 11) := box17503_11_gram132_run0Rows.map Grid.ofRows
private theorem box17503_11_gram132_run0_eq : (box17503_11_gram131_left.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a25151a850a85187a984918487a184a1a081)) = box17503_11_gram132_run0 := by decide +kernel

private def box17503_11_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram132_run0.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a251))).map Grid.toRows)
private def box17503_11_gram132_run8 : Option (Grid 11) := box17503_11_gram132_run8Rows.map Grid.ofRows
private theorem box17503_11_gram132_run8_eq : (box17503_11_gram132_run0.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a251)) = box17503_11_gram132_run8 := by decide +kernel

private def box17503_11_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram132_run8.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a0))).map Grid.toRows)
private def box17503_11_gram132_run16 : Option (Grid 11) := box17503_11_gram132_run16Rows.map Grid.ofRows
private theorem box17503_11_gram132_run16_eq : (box17503_11_gram132_run8.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a0)) = box17503_11_gram132_run16 := by decide +kernel

private def box17503_11_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram132_run16.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a051203210))).map Grid.toRows)
private def box17503_11_gram132_run24 : Option (Grid 11) := box17503_11_gram132_run24Rows.map Grid.ofRows
private theorem box17503_11_gram132_run24_eq : (box17503_11_gram132_run16.bind (run row17503Orientation.signs 8 0x943242a1a2919381a2514251a94121a051203210)) = box17503_11_gram132_run24 := by decide +kernel

private def box17503_11_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram132_run24.bind (run row17503Orientation.signs 2 0x943242a1))).map Grid.toRows)
private def box17503_11_gram132_run32 : Option (Grid 11) := box17503_11_gram132_run32Rows.map Grid.ofRows
private theorem box17503_11_gram132_run32_eq : (box17503_11_gram132_run24.bind (run row17503Orientation.signs 2 0x943242a1)) = box17503_11_gram132_run32 := by decide +kernel

private theorem box17503_11_gram132_run : box17503_11_gram131_left.bind (run row17503Orientation.signs 34 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a25151a850a85187a984918487a184a1a081) = box17503_11_gram132_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a25151a850a85187a984918487a184a1a081 box17503_11_gram132_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a251 box17503_11_gram132_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a0 box17503_11_gram132_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x943242a1a2919381a2514251a94121a051203210 box17503_11_gram132_run24_eq (box17503_11_gram132_run32_eq))))

def box17503_11_gram132 : Tree 11 := .close 34 0x943242a1a2919381a2514251a94121a05120321021a99276a28591a2a251725182a021a05187927697a175a154a172a14381a25151a850a85187a984918487a184a1a081
private theorem box17503_11_gram132_checked : box17503_11_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram131_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram132_run (by decide +kernel)

private def box17503_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram131_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a85187a087a9849184708387a184a1a081))).map Grid.toRows)
private def box17503_11_gram133_run0 : Option (Grid 11) := box17503_11_gram133_run0Rows.map Grid.ofRows
private theorem box17503_11_gram133_run0_eq : (box17503_11_gram131_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a85187a087a9849184708387a184a1a081)) = box17503_11_gram133_run0 := by decide +kernel

private def box17503_11_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram133_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a8))).map Grid.toRows)
private def box17503_11_gram133_run8 : Option (Grid 11) := box17503_11_gram133_run8Rows.map Grid.ofRows
private theorem box17503_11_gram133_run8_eq : (box17503_11_gram133_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a8)) = box17503_11_gram133_run8 := by decide +kernel

private def box17503_11_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram133_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976292a1a251725182a021a05187))).map Grid.toRows)
private def box17503_11_gram133_run16 : Option (Grid 11) := box17503_11_gram133_run16Rows.map Grid.ofRows
private theorem box17503_11_gram133_run16_eq : (box17503_11_gram133_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976292a1a251725182a021a05187)) = box17503_11_gram133_run16 := by decide +kernel

private def box17503_11_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram133_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_11_gram133_run24 : Option (Grid 11) := box17503_11_gram133_run24Rows.map Grid.ofRows
private theorem box17503_11_gram133_run24_eq : (box17503_11_gram133_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_11_gram133_run24 := by decide +kernel

private theorem box17503_11_gram133_run : box17503_11_gram131_right.bind (run row17503Orientation.signs 28 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a85187a087a9849184708387a184a1a081) = box17503_11_gram133_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a85187a087a9849184708387a184a1a081 box17503_11_gram133_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a8 box17503_11_gram133_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a285a974976292a1a251725182a021a05187 box17503_11_gram133_run16_eq (box17503_11_gram133_run24_eq)))

def box17503_11_gram133 : Tree 11 := .close 28 0xa21021a99276a285a974976292a1a251725182a021a05187927675a174a172a197817481a25151a85187a087a9849184708387a184a1a081
private theorem box17503_11_gram133_checked : box17503_11_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram131_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram133_run (by decide +kernel)

def box17503_11_gram131 : Tree 11 := .split 5 0x512050a887a3a381a081 8 10 (-136994537865101) box17503_11_gram132 box17503_11_gram133
private theorem box17503_11_gram131_checked : box17503_11_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram129_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram131_run box17503_11_gram131_left_eq box17503_11_gram131_right_eq box17503_11_gram132_checked box17503_11_gram133_checked

def box17503_11_gram129 : Tree 11 := .split 5 0xa041403175a843818031 1 10 (37184014893587) box17503_11_gram130 box17503_11_gram131
private theorem box17503_11_gram129_checked : box17503_11_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram128_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram129_run box17503_11_gram129_left_eq box17503_11_gram129_right_eq box17503_11_gram130_checked box17503_11_gram131_checked

private def box17503_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram128_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_11_gram134_run0 : Option (Grid 11) := box17503_11_gram134_run0Rows.map Grid.ofRows
private theorem box17503_11_gram134_run0_eq : (box17503_11_gram128_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_11_gram134_run0 := by decide +kernel

private theorem box17503_11_gram134_run : box17503_11_gram128_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_11_gram134_run0 :=
  box17503_11_gram134_run0_eq

private def box17503_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram134_run0 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram134_left : Option (Grid 11) := box17503_11_gram134_leftRows.map Grid.ofRows
private theorem box17503_11_gram134_left_eq : splitChild? row17503Orientation.signs box17503_11_gram134_run0 0 0 1 10 (37184014893587) false = box17503_11_gram134_left := by decide +kernel

private def box17503_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram134_run0 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram134_right : Option (Grid 11) := box17503_11_gram134_rightRows.map Grid.ofRows
private theorem box17503_11_gram134_right_eq : splitChild? row17503Orientation.signs box17503_11_gram134_run0 0 0 1 10 (37184014893587) true = box17503_11_gram134_right := by decide +kernel

private def box17503_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram134_left.bind (run row17503Orientation.signs 6 0xa04140314381a984918484a1))).map Grid.toRows)
private def box17503_11_gram135_run0 : Option (Grid 11) := box17503_11_gram135_run0Rows.map Grid.ofRows
private theorem box17503_11_gram135_run0_eq : (box17503_11_gram134_left.bind (run row17503Orientation.signs 6 0xa04140314381a984918484a1)) = box17503_11_gram135_run0 := by decide +kernel

private theorem box17503_11_gram135_run : box17503_11_gram134_left.bind (run row17503Orientation.signs 6 0xa04140314381a984918484a1) = box17503_11_gram135_run0 :=
  box17503_11_gram135_run0_eq

private def box17503_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram135_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram135_left : Option (Grid 11) := box17503_11_gram135_leftRows.map Grid.ofRows
private theorem box17503_11_gram135_left_eq : splitChild? row17503Orientation.signs box17503_11_gram135_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram135_left := by decide +kernel

private def box17503_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram135_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram135_right : Option (Grid 11) := box17503_11_gram135_rightRows.map Grid.ofRows
private theorem box17503_11_gram135_right_eq : splitChild? row17503Orientation.signs box17503_11_gram135_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram135_right := by decide +kernel

private def box17503_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram135_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a251a041403151a897a14381512050a8a984918484a1a081))).map Grid.toRows)
private def box17503_11_gram136_run0 : Option (Grid 11) := box17503_11_gram136_run0Rows.map Grid.ofRows
private theorem box17503_11_gram136_run0_eq : (box17503_11_gram135_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a251a041403151a897a14381512050a8a984918484a1a081)) = box17503_11_gram136_run0 := by decide +kernel

private def box17503_11_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram136_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a251a041403151a8))).map Grid.toRows)
private def box17503_11_gram136_run8 : Option (Grid 11) := box17503_11_gram136_run8Rows.map Grid.ofRows
private theorem box17503_11_gram136_run8_eq : (box17503_11_gram136_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a251a041403151a8)) = box17503_11_gram136_run8 := by decide +kernel

private def box17503_11_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram136_run8.bind (run row17503Orientation.signs 4 0x8051512021a99276))).map Grid.toRows)
private def box17503_11_gram136_run16 : Option (Grid 11) := box17503_11_gram136_run16Rows.map Grid.ofRows
private theorem box17503_11_gram136_run16_eq : (box17503_11_gram136_run8.bind (run row17503Orientation.signs 4 0x8051512021a99276)) = box17503_11_gram136_run16 := by decide +kernel

private theorem box17503_11_gram136_run : box17503_11_gram135_left.bind (run row17503Orientation.signs 20 0x8051512021a99276a251725121a075a1a251a041403151a897a14381512050a8a984918484a1a081) = box17503_11_gram136_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8051512021a99276a251725121a075a1a251a041403151a897a14381512050a8a984918484a1a081 box17503_11_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8051512021a99276a251725121a075a1a251a041403151a8 box17503_11_gram136_run8_eq (box17503_11_gram136_run16_eq))

def box17503_11_gram136 : Tree 11 := .close 20 0x8051512021a99276a251725121a075a1a251a041403151a897a14381512050a8a984918484a1a081
private theorem box17503_11_gram136_checked : box17503_11_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram135_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram136_run (by decide +kernel)

private def box17503_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram135_right.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a19781a25151a8518387a153a887a3a381))).map Grid.toRows)
private def box17503_11_gram137_run0 : Option (Grid 11) := box17503_11_gram137_run0Rows.map Grid.ofRows
private theorem box17503_11_gram137_run0_eq : (box17503_11_gram135_right.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a19781a25151a8518387a153a887a3a381)) = box17503_11_gram137_run0 := by decide +kernel

private def box17503_11_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram137_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a1))).map Grid.toRows)
private def box17503_11_gram137_run8 : Option (Grid 11) := box17503_11_gram137_run8Rows.map Grid.ofRows
private theorem box17503_11_gram137_run8_eq : (box17503_11_gram137_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a1)) = box17503_11_gram137_run8 := by decide +kernel

private def box17503_11_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram137_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0927691a2a2517251))).map Grid.toRows)
private def box17503_11_gram137_run16 : Option (Grid 11) := box17503_11_gram137_run16Rows.map Grid.ofRows
private theorem box17503_11_gram137_run16_eq : (box17503_11_gram137_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0927691a2a2517251)) = box17503_11_gram137_run16 := by decide +kernel

private def box17503_11_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram137_run16.bind (run row17503Orientation.signs 3 0x976297a192a1))).map Grid.toRows)
private def box17503_11_gram137_run24 : Option (Grid 11) := box17503_11_gram137_run24Rows.map Grid.ofRows
private theorem box17503_11_gram137_run24_eq : (box17503_11_gram137_run16.bind (run row17503Orientation.signs 3 0x976297a192a1)) = box17503_11_gram137_run24 := by decide +kernel

private theorem box17503_11_gram137_run : box17503_11_gram135_right.bind (run row17503Orientation.signs 27 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a19781a25151a8518387a153a887a3a381) = box17503_11_gram137_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a19781a25151a8518387a153a887a3a381 box17503_11_gram137_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a1 box17503_11_gram137_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x976297a192a17251a941a92121a0927691a2a2517251 box17503_11_gram137_run16_eq (box17503_11_gram137_run24_eq)))

def box17503_11_gram137 : Tree 11 := .close 27 0x976297a192a17251a941a92121a0927691a2a251725121a09276a251725121a0518797a175a19781a25151a8518387a153a887a3a381
private theorem box17503_11_gram137_checked : box17503_11_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram135_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram137_run (by decide +kernel)

def box17503_11_gram135 : Tree 11 := .split 6 0xa04140314381a984918484a1 8 10 (-136994537865101) box17503_11_gram136 box17503_11_gram137
private theorem box17503_11_gram135_checked : box17503_11_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram134_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram135_run box17503_11_gram135_left_eq box17503_11_gram135_right_eq box17503_11_gram136_checked box17503_11_gram137_checked

private def box17503_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram134_right.bind (run row17503Orientation.signs 8 0xa041904140314381918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram138_run0 : Option (Grid 11) := box17503_11_gram138_run0Rows.map Grid.ofRows
private theorem box17503_11_gram138_run0_eq : (box17503_11_gram134_right.bind (run row17503Orientation.signs 8 0xa041904140314381918484a140a1a081)) = box17503_11_gram138_run0 := by decide +kernel

private theorem box17503_11_gram138_run : box17503_11_gram134_right.bind (run row17503Orientation.signs 8 0xa041904140314381918484a140a1a081) = box17503_11_gram138_run0 :=
  box17503_11_gram138_run0_eq

private def box17503_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram138_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram138_left : Option (Grid 11) := box17503_11_gram138_leftRows.map Grid.ofRows
private theorem box17503_11_gram138_left_eq : splitChild? row17503Orientation.signs box17503_11_gram138_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram138_left := by decide +kernel

private def box17503_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram138_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram138_right : Option (Grid 11) := box17503_11_gram138_rightRows.map Grid.ofRows
private theorem box17503_11_gram138_right_eq : splitChild? row17503Orientation.signs box17503_11_gram138_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram138_right := by decide +kernel

private def box17503_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram138_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081))).map Grid.toRows)
private def box17503_11_gram139_run0 : Option (Grid 11) := box17503_11_gram139_run0Rows.map Grid.ofRows
private theorem box17503_11_gram139_run0_eq : (box17503_11_gram138_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081)) = box17503_11_gram139_run0 := by decide +kernel

private theorem box17503_11_gram139_run : box17503_11_gram138_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081) = box17503_11_gram139_run0 :=
  box17503_11_gram139_run0_eq

private def box17503_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram139_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram139_left : Option (Grid 11) := box17503_11_gram139_leftRows.map Grid.ofRows
private theorem box17503_11_gram139_left_eq : splitChild? row17503Orientation.signs box17503_11_gram139_run0 0 0 1 8 (187267179800668) false = box17503_11_gram139_left := by decide +kernel

private def box17503_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram139_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram139_right : Option (Grid 11) := box17503_11_gram139_rightRows.map Grid.ofRows
private theorem box17503_11_gram139_right_eq : splitChild? row17503Orientation.signs box17503_11_gram139_run0 0 0 1 8 (187267179800668) true = box17503_11_gram139_right := by decide +kernel

private def box17503_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram139_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a891849084904384a190a140a14381a0818031))).map Grid.toRows)
private def box17503_11_gram140_run0 : Option (Grid 11) := box17503_11_gram140_run0Rows.map Grid.ofRows
private theorem box17503_11_gram140_run0_eq : (box17503_11_gram139_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a891849084904384a190a140a14381a0818031)) = box17503_11_gram140_run0 := by decide +kernel

private def box17503_11_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram140_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a89184))).map Grid.toRows)
private def box17503_11_gram140_run8 : Option (Grid 11) := box17503_11_gram140_run8Rows.map Grid.ofRows
private theorem box17503_11_gram140_run8_eq : (box17503_11_gram140_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a89184)) = box17503_11_gram140_run8 := by decide +kernel

private def box17503_11_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram140_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_11_gram140_run16 : Option (Grid 11) := box17503_11_gram140_run16Rows.map Grid.ofRows
private theorem box17503_11_gram140_run16_eq : (box17503_11_gram140_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_11_gram140_run16 := by decide +kernel

private theorem box17503_11_gram140_run : box17503_11_gram139_left.bind (run row17503Orientation.signs 20 0x21a921a77296927697a192a172a1a25121a0a98051a891849084904384a190a140a14381a0818031) = box17503_11_gram140_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a921a77296927697a192a172a1a25121a0a98051a891849084904384a190a140a14381a0818031 box17503_11_gram140_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a77296927697a192a172a1a25121a0a98051a89184 box17503_11_gram140_run8_eq (box17503_11_gram140_run16_eq))

def box17503_11_gram140 : Tree 11 := .close 20 0x21a921a77296927697a192a172a1a25121a0a98051a891849084904384a190a140a14381a0818031
private theorem box17503_11_gram140_checked : box17503_11_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram139_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram140_run (by decide +kernel)

private def box17503_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram139_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908490a140a1a081))).map Grid.toRows)
private def box17503_11_gram141_run0 : Option (Grid 11) := box17503_11_gram141_run0Rows.map Grid.ofRows
private theorem box17503_11_gram141_run0_eq : (box17503_11_gram139_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908490a140a1a081)) = box17503_11_gram141_run0 := by decide +kernel

private def box17503_11_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram141_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_11_gram141_run8 : Option (Grid 11) := box17503_11_gram141_run8Rows.map Grid.ofRows
private theorem box17503_11_gram141_run8_eq : (box17503_11_gram141_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_11_gram141_run8 := by decide +kernel

private theorem box17503_11_gram141_run : box17503_11_gram139_right.bind (run row17503Orientation.signs 12 0x927697a192a172a1a25121a0a98051a8908490a140a1a081) = box17503_11_gram141_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a25121a0a98051a8908490a140a1a081 box17503_11_gram141_run0_eq (box17503_11_gram141_run8_eq)

def box17503_11_gram141 : Tree 11 := .close 12 0x927697a192a172a1a25121a0a98051a8908490a140a1a081
private theorem box17503_11_gram141_checked : box17503_11_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram139_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram141_run (by decide +kernel)

def box17503_11_gram139 : Tree 11 := .split 5 0x512050a8a285a984a081 1 8 (187267179800668) box17503_11_gram140 box17503_11_gram141
private theorem box17503_11_gram139_checked : box17503_11_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram138_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram139_run box17503_11_gram139_left_eq box17503_11_gram139_right_eq box17503_11_gram140_checked box17503_11_gram141_checked

private def box17503_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram138_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_11_gram142_run0 : Option (Grid 11) := box17503_11_gram142_run0Rows.map Grid.ofRows
private theorem box17503_11_gram142_run0_eq : (box17503_11_gram138_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_11_gram142_run0 := by decide +kernel

private theorem box17503_11_gram142_run : box17503_11_gram138_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_11_gram142_run0 :=
  box17503_11_gram142_run0_eq

private def box17503_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram142_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram142_left : Option (Grid 11) := box17503_11_gram142_leftRows.map Grid.ofRows
private theorem box17503_11_gram142_left_eq : splitChild? row17503Orientation.signs box17503_11_gram142_run0 0 0 1 8 (187267179800668) false = box17503_11_gram142_left := by decide +kernel

private def box17503_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram142_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram142_right : Option (Grid 11) := box17503_11_gram142_rightRows.map Grid.ofRows
private theorem box17503_11_gram142_right_eq : splitChild? row17503Orientation.signs box17503_11_gram142_run0 0 0 1 8 (187267179800668) true = box17503_11_gram142_right := by decide +kernel

private def box17503_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram142_left.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084904384a190a140a1a9814381a0818031))).map Grid.toRows)
private def box17503_11_gram143_run0 : Option (Grid 11) := box17503_11_gram143_run0Rows.map Grid.ofRows
private theorem box17503_11_gram143_run0_eq : (box17503_11_gram142_left.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084904384a190a140a1a9814381a0818031)) = box17503_11_gram143_run0 := by decide +kernel

private def box17503_11_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram143_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084))).map Grid.toRows)
private def box17503_11_gram143_run8 : Option (Grid 11) := box17503_11_gram143_run8Rows.map Grid.ofRows
private theorem box17503_11_gram143_run8_eq : (box17503_11_gram143_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084)) = box17503_11_gram143_run8 := by decide +kernel

private def box17503_11_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram143_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a1))).map Grid.toRows)
private def box17503_11_gram143_run16 : Option (Grid 11) := box17503_11_gram143_run16Rows.map Grid.ofRows
private theorem box17503_11_gram143_run16_eq : (box17503_11_gram143_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a1)) = box17503_11_gram143_run16 := by decide +kernel

private def box17503_11_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram143_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210))).map Grid.toRows)
private def box17503_11_gram143_run24 : Option (Grid 11) := box17503_11_gram143_run24Rows.map Grid.ofRows
private theorem box17503_11_gram143_run24_eq : (box17503_11_gram143_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a25142a021a05120a210)) = box17503_11_gram143_run24 := by decide +kernel

private theorem box17503_11_gram143_run : box17503_11_gram142_left.bind (run row17503Orientation.signs 32 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084904384a190a140a1a9814381a0818031) = box17503_11_gram143_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084904384a190a140a1a9814381a0818031 box17503_11_gram143_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084 box17503_11_gram143_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a1 box17503_11_gram143_run16_eq (box17503_11_gram143_run24_eq)))

def box17503_11_gram143 : Tree 11 := .close 32 0x943292a142a1a25142a021a05120a210321021a94298927682a5938497a172a14381a251a980215051a850a891849084904384a190a140a1a9814381a0818031
private theorem box17503_11_gram143_checked : box17503_11_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram142_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram143_run (by decide +kernel)

private def box17503_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram142_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a140a1a981a0818431))).map Grid.toRows)
private def box17503_11_gram144_run0 : Option (Grid 11) := box17503_11_gram144_run0Rows.map Grid.ofRows
private theorem box17503_11_gram144_run0_eq : (box17503_11_gram142_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a140a1a981a0818431)) = box17503_11_gram144_run0 := by decide +kernel

private def box17503_11_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram144_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0))).map Grid.toRows)
private def box17503_11_gram144_run8 : Option (Grid 11) := box17503_11_gram144_run8Rows.map Grid.ofRows
private theorem box17503_11_gram144_run8_eq : (box17503_11_gram144_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0)) = box17503_11_gram144_run8 := by decide +kernel

private theorem box17503_11_gram144_run : box17503_11_gram142_right.bind (run row17503Orientation.signs 16 0x512021a950a8927697a172a1a25121a0a98051a8908490a140a1a981a0818431) = box17503_11_gram144_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a140a1a981a0818431 box17503_11_gram144_run0_eq (box17503_11_gram144_run8_eq)

def box17503_11_gram144 : Tree 11 := .close 16 0x512021a950a8927697a172a1a25121a0a98051a8908490a140a1a981a0818431
private theorem box17503_11_gram144_checked : box17503_11_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram142_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram144_run (by decide +kernel)

def box17503_11_gram142 : Tree 11 := .split 2 0x512050a8 1 8 (187267179800668) box17503_11_gram143 box17503_11_gram144
private theorem box17503_11_gram142_checked : box17503_11_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram142_run box17503_11_gram142_left_eq box17503_11_gram142_right_eq box17503_11_gram143_checked box17503_11_gram144_checked

def box17503_11_gram138 : Tree 11 := .split 8 0xa041904140314381918484a140a1a081 8 10 (-136994537865101) box17503_11_gram139 box17503_11_gram142
private theorem box17503_11_gram138_checked : box17503_11_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram134_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram138_run box17503_11_gram138_left_eq box17503_11_gram138_right_eq box17503_11_gram139_checked box17503_11_gram142_checked

def box17503_11_gram134 : Tree 11 := .split 3 0xa08184318031 1 10 (37184014893587) box17503_11_gram135 box17503_11_gram138
private theorem box17503_11_gram134_checked : box17503_11_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram128_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram134_run box17503_11_gram134_left_eq box17503_11_gram134_right_eq box17503_11_gram135_checked box17503_11_gram138_checked

def box17503_11_gram128 : Tree 11 := .split 1 0x84a1 1 8 (175158244879040) box17503_11_gram129 box17503_11_gram134
private theorem box17503_11_gram128_checked : box17503_11_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram128_run box17503_11_gram128_left_eq box17503_11_gram128_right_eq box17503_11_gram129_checked box17503_11_gram134_checked

def box17503_11_gram120 : Tree 11 := .split 2 0x53a8a285 1 10 (24707699522148) box17503_11_gram121 box17503_11_gram128
private theorem box17503_11_gram120_checked : box17503_11_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram120_run box17503_11_gram120_left_eq box17503_11_gram120_right_eq box17503_11_gram121_checked box17503_11_gram128_checked

private theorem box17503_11_gram145_run : box17503_11_gram119_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram119_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram119_right

private def box17503_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram119_right 0 0 1 10 (24707699522148) false).map Grid.toRows)
private def box17503_11_gram145_left : Option (Grid 11) := box17503_11_gram145_leftRows.map Grid.ofRows
private theorem box17503_11_gram145_left_eq : splitChild? row17503Orientation.signs box17503_11_gram119_right 0 0 1 10 (24707699522148) false = box17503_11_gram145_left := by decide +kernel

private def box17503_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram119_right 0 0 1 10 (24707699522148) true).map Grid.toRows)
private def box17503_11_gram145_right : Option (Grid 11) := box17503_11_gram145_rightRows.map Grid.ofRows
private theorem box17503_11_gram145_right_eq : splitChild? row17503Orientation.signs box17503_11_gram119_right 0 0 1 10 (24707699522148) true = box17503_11_gram145_right := by decide +kernel

private def box17503_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram145_left.bind (run row17503Orientation.signs 7 0x87a575a1518353a851a884a1a381))).map Grid.toRows)
private def box17503_11_gram146_run0 : Option (Grid 11) := box17503_11_gram146_run0Rows.map Grid.ofRows
private theorem box17503_11_gram146_run0_eq : (box17503_11_gram145_left.bind (run row17503Orientation.signs 7 0x87a575a1518353a851a884a1a381)) = box17503_11_gram146_run0 := by decide +kernel

private theorem box17503_11_gram146_run : box17503_11_gram145_left.bind (run row17503Orientation.signs 7 0x87a575a1518353a851a884a1a381) = box17503_11_gram146_run0 :=
  box17503_11_gram146_run0_eq

private def box17503_11_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram146_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram146_left : Option (Grid 11) := box17503_11_gram146_leftRows.map Grid.ofRows
private theorem box17503_11_gram146_left_eq : splitChild? row17503Orientation.signs box17503_11_gram146_run0 0 0 1 8 (175158244879040) false = box17503_11_gram146_left := by decide +kernel

private def box17503_11_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram146_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram146_right : Option (Grid 11) := box17503_11_gram146_rightRows.map Grid.ofRows
private theorem box17503_11_gram146_right_eq : splitChild? row17503Orientation.signs box17503_11_gram146_run0 0 0 1 8 (175158244879040) true = box17503_11_gram146_right := by decide +kernel

private def box17503_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram146_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a1a9819781a871a251215050a8a1875187a0875087918470838173807387a18031))).map Grid.toRows)
private def box17503_11_gram147_run0 : Option (Grid 11) := box17503_11_gram147_run0Rows.map Grid.ofRows
private theorem box17503_11_gram147_run0_eq : (box17503_11_gram146_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a1a9819781a871a251215050a8a1875187a0875087918470838173807387a18031)) = box17503_11_gram147_run0 := by decide +kernel

private def box17503_11_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram147_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a1a9819781a871a251215050a8a1875187))).map Grid.toRows)
private def box17503_11_gram147_run8 : Option (Grid 11) := box17503_11_gram147_run8Rows.map Grid.ofRows
private theorem box17503_11_gram147_run8_eq : (box17503_11_gram147_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a1a9819781a871a251215050a8a1875187)) = box17503_11_gram147_run8 := by decide +kernel

private def box17503_11_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram147_run8.bind (run row17503Orientation.signs 5 0x7296728575a192a182a1))).map Grid.toRows)
private def box17503_11_gram147_run16 : Option (Grid 11) := box17503_11_gram147_run16Rows.map Grid.ofRows
private theorem box17503_11_gram147_run16_eq : (box17503_11_gram147_run8.bind (run row17503Orientation.signs 5 0x7296728575a192a182a1)) = box17503_11_gram147_run16 := by decide +kernel

private theorem box17503_11_gram147_run : box17503_11_gram146_left.bind (run row17503Orientation.signs 21 0x7296728575a192a182a1a9819781a871a251215050a8a1875187a0875087918470838173807387a18031) = box17503_11_gram147_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x7296728575a192a182a1a9819781a871a251215050a8a1875187a0875087918470838173807387a18031 box17503_11_gram147_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x7296728575a192a182a1a9819781a871a251215050a8a1875187 box17503_11_gram147_run8_eq (box17503_11_gram147_run16_eq))

def box17503_11_gram147 : Tree 11 := .close 21 0x7296728575a192a182a1a9819781a871a251215050a8a1875187a0875087918470838173807387a18031
private theorem box17503_11_gram147_checked : box17503_11_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram146_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram147_run (by decide +kernel)

private def box17503_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram146_right.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041403151a8918487a384a1a38143818431))).map Grid.toRows)
private def box17503_11_gram148_run0 : Option (Grid 11) := box17503_11_gram148_run0Rows.map Grid.ofRows
private theorem box17503_11_gram148_run0_eq : (box17503_11_gram146_right.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041403151a8918487a384a1a38143818431)) = box17503_11_gram148_run0 := by decide +kernel

private def box17503_11_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram148_run0.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041))).map Grid.toRows)
private def box17503_11_gram148_run8 : Option (Grid 11) := box17503_11_gram148_run8Rows.map Grid.ofRows
private theorem box17503_11_gram148_run8_eq : (box17503_11_gram148_run0.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041)) = box17503_11_gram148_run8 := by decide +kernel

private def box17503_11_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram148_run8.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187))).map Grid.toRows)
private def box17503_11_gram148_run16 : Option (Grid 11) := box17503_11_gram148_run16Rows.map Grid.ofRows
private theorem box17503_11_gram148_run16_eq : (box17503_11_gram148_run8.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187)) = box17503_11_gram148_run16 := by decide +kernel

private def box17503_11_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram148_run16.bind (run row17503Orientation.signs 6 0xa94242a1a251a92142a021a0))).map Grid.toRows)
private def box17503_11_gram148_run24 : Option (Grid 11) := box17503_11_gram148_run24Rows.map Grid.ofRows
private theorem box17503_11_gram148_run24_eq : (box17503_11_gram148_run16.bind (run row17503Orientation.signs 6 0xa94242a1a251a92142a021a0)) = box17503_11_gram148_run24 := by decide +kernel

private theorem box17503_11_gram148_run : box17503_11_gram146_right.bind (run row17503Orientation.signs 30 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041403151a8918487a384a1a38143818431) = box17503_11_gram148_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041403151a8918487a384a1a38143818431 box17503_11_gram148_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041 box17503_11_gram148_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187 box17503_11_gram148_run16_eq (box17503_11_gram148_run24_eq)))

def box17503_11_gram148 : Tree 11 := .close 30 0xa94242a1a251a92142a021a0a980927690439781a251725121a05187a0877083a07387a175a1a251a0419041403151a8918487a384a1a38143818431
private theorem box17503_11_gram148_checked : box17503_11_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram146_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram148_run (by decide +kernel)

def box17503_11_gram146 : Tree 11 := .split 7 0x87a575a1518353a851a884a1a381 1 8 (175158244879040) box17503_11_gram147 box17503_11_gram148
private theorem box17503_11_gram146_checked : box17503_11_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram145_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram146_run box17503_11_gram146_left_eq box17503_11_gram146_right_eq box17503_11_gram147_checked box17503_11_gram148_checked

private theorem box17503_11_gram149_run : box17503_11_gram145_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram145_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram145_right

private def box17503_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram145_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram149_left : Option (Grid 11) := box17503_11_gram149_leftRows.map Grid.ofRows
private theorem box17503_11_gram149_left_eq : splitChild? row17503Orientation.signs box17503_11_gram145_right 0 0 1 8 (175158244879040) false = box17503_11_gram149_left := by decide +kernel

private def box17503_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram145_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram149_right : Option (Grid 11) := box17503_11_gram149_rightRows.map Grid.ofRows
private theorem box17503_11_gram149_right_eq : splitChild? row17503Orientation.signs box17503_11_gram145_right 0 0 1 8 (175158244879040) true = box17503_11_gram149_right := by decide +kernel

private def box17503_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram149_left.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_11_gram150_run0 : Option (Grid 11) := box17503_11_gram150_run0Rows.map Grid.ofRows
private theorem box17503_11_gram150_run0_eq : (box17503_11_gram149_left.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031)) = box17503_11_gram150_run0 := by decide +kernel

private def box17503_11_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram150_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1))).map Grid.toRows)
private def box17503_11_gram150_run8 : Option (Grid 11) := box17503_11_gram150_run8Rows.map Grid.ofRows
private theorem box17503_11_gram150_run8_eq : (box17503_11_gram150_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1)) = box17503_11_gram150_run8 := by decide +kernel

private def box17503_11_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram150_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98051879276a285728575a154a1))).map Grid.toRows)
private def box17503_11_gram150_run16 : Option (Grid 11) := box17503_11_gram150_run16Rows.map Grid.ofRows
private theorem box17503_11_gram150_run16_eq : (box17503_11_gram150_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98051879276a285728575a154a1)) = box17503_11_gram150_run16 := by decide +kernel

private def box17503_11_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram150_run16.bind (run row17503Orientation.signs 5 0xa94242a1a2514251a921))).map Grid.toRows)
private def box17503_11_gram150_run24 : Option (Grid 11) := box17503_11_gram150_run24Rows.map Grid.ofRows
private theorem box17503_11_gram150_run24_eq : (box17503_11_gram150_run16.bind (run row17503Orientation.signs 5 0xa94242a1a2514251a921)) = box17503_11_gram150_run24 := by decide +kernel

private theorem box17503_11_gram150_run : box17503_11_gram149_left.bind (run row17503Orientation.signs 29 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031) = box17503_11_gram150_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031 box17503_11_gram150_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1 box17503_11_gram150_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa94242a1a2514251a92121a0a98051879276a285728575a154a1 box17503_11_gram150_run16_eq (box17503_11_gram150_run24_eq)))

def box17503_11_gram150 : Tree 11 := .close 29 0xa94242a1a2514251a92121a0a98051879276a285728575a154a182a09781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031
private theorem box17503_11_gram150_checked : box17503_11_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram149_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram150_run (by decide +kernel)

private def box17503_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram149_right.bind (run row17503Orientation.signs 6 0xa0414031438184a184318031))).map Grid.toRows)
private def box17503_11_gram151_run0 : Option (Grid 11) := box17503_11_gram151_run0Rows.map Grid.ofRows
private theorem box17503_11_gram151_run0_eq : (box17503_11_gram149_right.bind (run row17503Orientation.signs 6 0xa0414031438184a184318031)) = box17503_11_gram151_run0 := by decide +kernel

private theorem box17503_11_gram151_run : box17503_11_gram149_right.bind (run row17503Orientation.signs 6 0xa0414031438184a184318031) = box17503_11_gram151_run0 :=
  box17503_11_gram151_run0_eq

private def box17503_11_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram151_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram151_left : Option (Grid 11) := box17503_11_gram151_leftRows.map Grid.ofRows
private theorem box17503_11_gram151_left_eq : splitChild? row17503Orientation.signs box17503_11_gram151_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram151_left := by decide +kernel

private def box17503_11_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram151_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram151_right : Option (Grid 11) := box17503_11_gram151_rightRows.map Grid.ofRows
private theorem box17503_11_gram151_right_eq : splitChild? row17503Orientation.signs box17503_11_gram151_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram151_right := by decide +kernel

private def box17503_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram151_left.bind (run row17503Orientation.signs 8 0x518787a187a575a151a8518353a8a381))).map Grid.toRows)
private def box17503_11_gram152_run0 : Option (Grid 11) := box17503_11_gram152_run0Rows.map Grid.ofRows
private theorem box17503_11_gram152_run0_eq : (box17503_11_gram151_left.bind (run row17503Orientation.signs 8 0x518787a187a575a151a8518353a8a381)) = box17503_11_gram152_run0 := by decide +kernel

private theorem box17503_11_gram152_run : box17503_11_gram151_left.bind (run row17503Orientation.signs 8 0x518787a187a575a151a8518353a8a381) = box17503_11_gram152_run0 :=
  box17503_11_gram152_run0_eq

private def box17503_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram152_run0 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram152_left : Option (Grid 11) := box17503_11_gram152_leftRows.map Grid.ofRows
private theorem box17503_11_gram152_left_eq : splitChild? row17503Orientation.signs box17503_11_gram152_run0 0 0 1 10 (37184014893587) false = box17503_11_gram152_left := by decide +kernel

private def box17503_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram152_run0 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram152_right : Option (Grid 11) := box17503_11_gram152_rightRows.map Grid.ofRows
private theorem box17503_11_gram152_right_eq : splitChild? row17503Orientation.signs box17503_11_gram152_run0 0 0 1 10 (37184014893587) true = box17503_11_gram152_right := by decide +kernel

private def box17503_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram152_left.bind (run row17503Orientation.signs 8 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187a087a984918487a175a184a1a081a251))).map Grid.toRows)
private def box17503_11_gram153_run0 : Option (Grid 11) := box17503_11_gram153_run0Rows.map Grid.ofRows
private theorem box17503_11_gram153_run0_eq : (box17503_11_gram152_left.bind (run row17503Orientation.signs 8 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187a087a984918487a175a184a1a081a251)) = box17503_11_gram153_run0 := by decide +kernel

private def box17503_11_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram153_run0.bind (run row17503Orientation.signs 8 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187))).map Grid.toRows)
private def box17503_11_gram153_run8 : Option (Grid 11) := box17503_11_gram153_run8Rows.map Grid.ofRows
private theorem box17503_11_gram153_run8_eq : (box17503_11_gram153_run0.bind (run row17503Orientation.signs 8 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187)) = box17503_11_gram153_run8 := by decide +kernel

private def box17503_11_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram153_run8.bind (run row17503Orientation.signs 7 0xa192a942a251425121a042989276))).map Grid.toRows)
private def box17503_11_gram153_run16 : Option (Grid 11) := box17503_11_gram153_run16Rows.map Grid.ofRows
private theorem box17503_11_gram153_run16_eq : (box17503_11_gram153_run8.bind (run row17503Orientation.signs 7 0xa192a942a251425121a042989276)) = box17503_11_gram153_run16 := by decide +kernel

private theorem box17503_11_gram153_run : box17503_11_gram152_left.bind (run row17503Orientation.signs 23 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187a087a984918487a175a184a1a081a251) = box17503_11_gram153_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187a087a984918487a175a184a1a081a251 box17503_11_gram153_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187 box17503_11_gram153_run8_eq (box17503_11_gram153_run16_eq))

def box17503_11_gram153 : Tree 11 := .close 23 0xa192a942a251425121a04298927682a597a154a19781a251725121a05187a087a984918487a175a184a1a081a251
private theorem box17503_11_gram153_checked : box17503_11_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram152_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram153_run (by decide +kernel)

private def box17503_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram152_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_11_gram154_run0 : Option (Grid 11) := box17503_11_gram154_run0Rows.map Grid.ofRows
private theorem box17503_11_gram154_run0_eq : (box17503_11_gram152_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_11_gram154_run0 := by decide +kernel

private theorem box17503_11_gram154_run : box17503_11_gram152_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_11_gram154_run0 :=
  box17503_11_gram154_run0_eq

private def box17503_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram154_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram154_left : Option (Grid 11) := box17503_11_gram154_leftRows.map Grid.ofRows
private theorem box17503_11_gram154_left_eq : splitChild? row17503Orientation.signs box17503_11_gram154_run0 0 0 1 8 (187267179800668) false = box17503_11_gram154_left := by decide +kernel

private def box17503_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram154_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram154_right : Option (Grid 11) := box17503_11_gram154_rightRows.map Grid.ofRows
private theorem box17503_11_gram154_right_eq : splitChild? row17503Orientation.signs box17503_11_gram154_run0 0 0 1 8 (187267179800668) true = box17503_11_gram154_right := by decide +kernel

private def box17503_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram154_left.bind (run row17503Orientation.signs 8 0x729692a19781a251725121a05187a984918487a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram155_run0 : Option (Grid 11) := box17503_11_gram155_run0Rows.map Grid.ofRows
private theorem box17503_11_gram155_run0_eq : (box17503_11_gram154_left.bind (run row17503Orientation.signs 8 0x729692a19781a251725121a05187a984918487a184a1a0818031)) = box17503_11_gram155_run0 := by decide +kernel

private def box17503_11_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram155_run0.bind (run row17503Orientation.signs 5 0x729692a19781a2517251))).map Grid.toRows)
private def box17503_11_gram155_run8 : Option (Grid 11) := box17503_11_gram155_run8Rows.map Grid.ofRows
private theorem box17503_11_gram155_run8_eq : (box17503_11_gram155_run0.bind (run row17503Orientation.signs 5 0x729692a19781a2517251)) = box17503_11_gram155_run8 := by decide +kernel

private theorem box17503_11_gram155_run : box17503_11_gram154_left.bind (run row17503Orientation.signs 13 0x729692a19781a251725121a05187a984918487a184a1a0818031) = box17503_11_gram155_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x729692a19781a251725121a05187a984918487a184a1a0818031 box17503_11_gram155_run0_eq (box17503_11_gram155_run8_eq)

def box17503_11_gram155 : Tree 11 := .close 13 0x729692a19781a251725121a05187a984918487a184a1a0818031
private theorem box17503_11_gram155_checked : box17503_11_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram154_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram155_run (by decide +kernel)

private def box17503_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram154_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a051a85187918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram156_run0 : Option (Grid 11) := box17503_11_gram156_run0Rows.map Grid.ofRows
private theorem box17503_11_gram156_run0_eq : (box17503_11_gram154_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a051a85187918484a1a0818031)) = box17503_11_gram156_run0 := by decide +kernel

private def box17503_11_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram156_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251))).map Grid.toRows)
private def box17503_11_gram156_run8 : Option (Grid 11) := box17503_11_gram156_run8Rows.map Grid.ofRows
private theorem box17503_11_gram156_run8_eq : (box17503_11_gram156_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251)) = box17503_11_gram156_run8 := by decide +kernel

private theorem box17503_11_gram156_run : box17503_11_gram154_right.bind (run row17503Orientation.signs 16 0x21a921a77296927697a192a1a2517251a94121a051a85187918484a1a0818031) = box17503_11_gram156_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a921a77296927697a192a1a2517251a94121a051a85187918484a1a0818031 box17503_11_gram156_run0_eq (box17503_11_gram156_run8_eq)

def box17503_11_gram156 : Tree 11 := .close 16 0x21a921a77296927697a192a1a2517251a94121a051a85187918484a1a0818031
private theorem box17503_11_gram156_checked : box17503_11_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram154_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram156_run (by decide +kernel)

def box17503_11_gram154 : Tree 11 := .split 2 0xa25151a8 1 8 (187267179800668) box17503_11_gram155 box17503_11_gram156
private theorem box17503_11_gram154_checked : box17503_11_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram152_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram154_run box17503_11_gram154_left_eq box17503_11_gram154_right_eq box17503_11_gram155_checked box17503_11_gram156_checked

def box17503_11_gram152 : Tree 11 := .split 8 0x518787a187a575a151a8518353a8a381 1 10 (37184014893587) box17503_11_gram153 box17503_11_gram154
private theorem box17503_11_gram152_checked : box17503_11_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram151_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram152_run box17503_11_gram152_left_eq box17503_11_gram152_right_eq box17503_11_gram153_checked box17503_11_gram154_checked

private def box17503_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram151_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187a087708387a175a887a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram157_run0 : Option (Grid 11) := box17503_11_gram157_run0Rows.map Grid.ofRows
private theorem box17503_11_gram157_run0_eq : (box17503_11_gram151_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187a087708387a175a887a384a1a381a081)) = box17503_11_gram157_run0 := by decide +kernel

private def box17503_11_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram157_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187))).map Grid.toRows)
private def box17503_11_gram157_run8 : Option (Grid 11) := box17503_11_gram157_run8Rows.map Grid.ofRows
private theorem box17503_11_gram157_run8_eq : (box17503_11_gram157_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187)) = box17503_11_gram157_run8 := by decide +kernel

private def box17503_11_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram157_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a251))).map Grid.toRows)
private def box17503_11_gram157_run16 : Option (Grid 11) := box17503_11_gram157_run16Rows.map Grid.ofRows
private theorem box17503_11_gram157_run16_eq : (box17503_11_gram157_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a251)) = box17503_11_gram157_run16 := by decide +kernel

private def box17503_11_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram157_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187))).map Grid.toRows)
private def box17503_11_gram157_run24 : Option (Grid 11) := box17503_11_gram157_run24Rows.map Grid.ofRows
private theorem box17503_11_gram157_run24_eq : (box17503_11_gram157_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187)) = box17503_11_gram157_run24 := by decide +kernel

private def box17503_11_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram157_run24.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251))).map Grid.toRows)
private def box17503_11_gram157_run32 : Option (Grid 11) := box17503_11_gram157_run32Rows.map Grid.ofRows
private theorem box17503_11_gram157_run32_eq : (box17503_11_gram157_run24.bind (run row17503Orientation.signs 8 0xa94242a1a92121a04298927692a19781a251)) = box17503_11_gram157_run32 := by decide +kernel

private def box17503_11_gram157_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram157_run32.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_11_gram157_run40 : Option (Grid 11) := box17503_11_gram157_run40Rows.map Grid.ofRows
private theorem box17503_11_gram157_run40_eq : (box17503_11_gram157_run32.bind (run row17503Orientation.signs 1 0xa942)) = box17503_11_gram157_run40 := by decide +kernel

private theorem box17503_11_gram157_run : box17503_11_gram151_right.bind (run row17503Orientation.signs 41 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187a087708387a175a887a384a1a381a081) = box17503_11_gram157_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187a087708387a175a887a384a1a381a081 box17503_11_gram157_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187 box17503_11_gram157_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a251 box17503_11_gram157_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187 box17503_11_gram157_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa94242a1a92121a04298927692a19781a251 box17503_11_gram157_run32_eq (box17503_11_gram157_run40_eq)))))

def box17503_11_gram157 : Tree 11 := .close 41 0xa94242a1a92121a04298927692a19781a251425182a021a091a254a1a25121a05187927675a1a251725121a0a25121a0a25121a0a980518775a1a251904151a85187a087708387a175a887a384a1a381a081
private theorem box17503_11_gram157_checked : box17503_11_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram151_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram157_run (by decide +kernel)

def box17503_11_gram151 : Tree 11 := .split 6 0xa0414031438184a184318031 8 10 (-112041907122223) box17503_11_gram152 box17503_11_gram157
private theorem box17503_11_gram151_checked : box17503_11_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram149_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram151_run box17503_11_gram151_left_eq box17503_11_gram151_right_eq box17503_11_gram152_checked box17503_11_gram157_checked

def box17503_11_gram149 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram150 box17503_11_gram151
private theorem box17503_11_gram149_checked : box17503_11_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram145_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram149_run box17503_11_gram149_left_eq box17503_11_gram149_right_eq box17503_11_gram150_checked box17503_11_gram151_checked

def box17503_11_gram145 : Tree 11 := .split 0 0x0 1 10 (24707699522148) box17503_11_gram146 box17503_11_gram149
private theorem box17503_11_gram145_checked : box17503_11_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram145_run box17503_11_gram145_left_eq box17503_11_gram145_right_eq box17503_11_gram146_checked box17503_11_gram149_checked

def box17503_11_gram119 : Tree 11 := .split 0 0x0 8 10 (-124518222493662) box17503_11_gram120 box17503_11_gram145
private theorem box17503_11_gram119_checked : box17503_11_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram109_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram119_run box17503_11_gram119_left_eq box17503_11_gram119_right_eq box17503_11_gram120_checked box17503_11_gram145_checked

def box17503_11_gram109 : Tree 11 := .split 0 0x0 1 8 (150940375035785) box17503_11_gram110 box17503_11_gram119
theorem box17503_11_gram109_checked : box17503_11_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram109_run box17503_11_gram109_left_eq box17503_11_gram109_right_eq box17503_11_gram110_checked box17503_11_gram119_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
