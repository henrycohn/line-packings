module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram107_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_13_gram108_run0 : Option (Grid 11) := box17503_13_gram108_run0Rows.map Grid.ofRows
private theorem box17503_13_gram108_run0_eq : (box17503_13_gram107_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_13_gram108_run0 := by decide +kernel

private theorem box17503_13_gram108_run : box17503_13_gram107_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_13_gram108_run0 :=
  box17503_13_gram108_run0_eq

private def box17503_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram108_run0 0 0 1 10 (26946558760064) false).map Grid.toRows)
private def box17503_13_gram108_left : Option (Grid 11) := box17503_13_gram108_leftRows.map Grid.ofRows
private theorem box17503_13_gram108_left_eq : splitChild? row17503Orientation.signs box17503_13_gram108_run0 0 0 1 10 (26946558760064) false = box17503_13_gram108_left := by decide +kernel

private def box17503_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram108_run0 0 0 1 10 (26946558760064) true).map Grid.toRows)
private def box17503_13_gram108_right : Option (Grid 11) := box17503_13_gram108_rightRows.map Grid.ofRows
private theorem box17503_13_gram108_right_eq : splitChild? row17503Orientation.signs box17503_13_gram108_run0 0 0 1 10 (26946558760064) true = box17503_13_gram108_right := by decide +kernel

private def box17503_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram108_left.bind (run row17503Orientation.signs 6 0x87a350a2a381a081a371a041))).map Grid.toRows)
private def box17503_13_gram109_run0 : Option (Grid 11) := box17503_13_gram109_run0Rows.map Grid.ofRows
private theorem box17503_13_gram109_run0_eq : (box17503_13_gram108_left.bind (run row17503Orientation.signs 6 0x87a350a2a381a081a371a041)) = box17503_13_gram109_run0 := by decide +kernel

private theorem box17503_13_gram109_run : box17503_13_gram108_left.bind (run row17503Orientation.signs 6 0x87a350a2a381a081a371a041) = box17503_13_gram109_run0 :=
  box17503_13_gram109_run0_eq

private def box17503_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram109_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram109_left : Option (Grid 11) := box17503_13_gram109_leftRows.map Grid.ofRows
private theorem box17503_13_gram109_left_eq : splitChild? row17503Orientation.signs box17503_13_gram109_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram109_left := by decide +kernel

private def box17503_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram109_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram109_right : Option (Grid 11) := box17503_13_gram109_rightRows.map Grid.ofRows
private theorem box17503_13_gram109_right_eq : splitChild? row17503Orientation.signs box17503_13_gram109_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram109_right := by decide +kernel

private def box17503_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram109_left.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a85187a0877183518370838173a07387a1))).map Grid.toRows)
private def box17503_13_gram110_run0 : Option (Grid 11) := box17503_13_gram110_run0Rows.map Grid.ofRows
private theorem box17503_13_gram110_run0_eq : (box17503_13_gram109_left.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a85187a0877183518370838173a07387a1)) = box17503_13_gram110_run0 := by decide +kernel

private def box17503_13_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram110_run0.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a8))).map Grid.toRows)
private def box17503_13_gram110_run8 : Option (Grid 11) := box17503_13_gram110_run8Rows.map Grid.ofRows
private theorem box17503_13_gram110_run8_eq : (box17503_13_gram110_run0.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a8)) = box17503_13_gram110_run8 := by decide +kernel

private def box17503_13_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram110_run8.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a285728550a275a182a1a9819781a081))).map Grid.toRows)
private def box17503_13_gram110_run16 : Option (Grid 11) := box17503_13_gram110_run16Rows.map Grid.ofRows
private theorem box17503_13_gram110_run16_eq : (box17503_13_gram110_run8.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a285728550a275a182a1a9819781a081)) = box17503_13_gram110_run16 := by decide +kernel

private def box17503_13_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram110_run16.bind (run row17503Orientation.signs 6 0x521021a9a187518750879276))).map Grid.toRows)
private def box17503_13_gram110_run24 : Option (Grid 11) := box17503_13_gram110_run24Rows.map Grid.ofRows
private theorem box17503_13_gram110_run24_eq : (box17503_13_gram110_run16.bind (run row17503Orientation.signs 6 0x521021a9a187518750879276)) = box17503_13_gram110_run24 := by decide +kernel

private theorem box17503_13_gram110_run : box17503_13_gram109_left.bind (run row17503Orientation.signs 30 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a85187a0877183518370838173a07387a1) = box17503_13_gram110_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a85187a0877183518370838173a07387a1 box17503_13_gram110_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a8 box17503_13_gram110_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x521021a9a187518750879276a285728550a275a182a1a9819781a081 box17503_13_gram110_run16_eq (box17503_13_gram110_run24_eq)))

def box17503_13_gram110 : Tree 11 := .close 30 0x521021a9a187518750879276a285728550a275a182a1a9819781a081a871a251873180317031215051a850a85187a0877183518370838173a07387a1
private theorem box17503_13_gram110_checked : box17503_13_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram109_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram110_run (by decide +kernel)

private def box17503_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram109_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_13_gram111_run0 : Option (Grid 11) := box17503_13_gram111_run0Rows.map Grid.ofRows
private theorem box17503_13_gram111_run0_eq : (box17503_13_gram109_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_13_gram111_run0 := by decide +kernel

private theorem box17503_13_gram111_run : box17503_13_gram109_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_13_gram111_run0 :=
  box17503_13_gram111_run0_eq

def box17503_13_gram111 : Tree 11 := .close 1 0x87a1
private theorem box17503_13_gram111_checked : box17503_13_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram109_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram111_run (by decide +kernel)

def box17503_13_gram109 : Tree 11 := .split 6 0x87a350a2a381a081a371a041 8 10 (-125969007956764) box17503_13_gram110 box17503_13_gram111
private theorem box17503_13_gram109_checked : box17503_13_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram109_run box17503_13_gram109_left_eq box17503_13_gram109_right_eq box17503_13_gram110_checked box17503_13_gram111_checked

private def box17503_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram108_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram112_run0 : Option (Grid 11) := box17503_13_gram112_run0Rows.map Grid.ofRows
private theorem box17503_13_gram112_run0_eq : (box17503_13_gram108_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram112_run0 := by decide +kernel

private theorem box17503_13_gram112_run : box17503_13_gram108_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram112_run0 :=
  box17503_13_gram112_run0_eq

private def box17503_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram112_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram112_left : Option (Grid 11) := box17503_13_gram112_leftRows.map Grid.ofRows
private theorem box17503_13_gram112_left_eq : splitChild? row17503Orientation.signs box17503_13_gram112_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram112_left := by decide +kernel

private def box17503_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram112_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram112_right : Option (Grid 11) := box17503_13_gram112_rightRows.map Grid.ofRows
private theorem box17503_13_gram112_right_eq : splitChild? row17503Orientation.signs box17503_13_gram112_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram112_right := by decide +kernel

private def box17503_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram112_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_13_gram113_run0 : Option (Grid 11) := box17503_13_gram113_run0Rows.map Grid.ofRows
private theorem box17503_13_gram113_run0_eq : (box17503_13_gram112_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_13_gram113_run0 := by decide +kernel

private theorem box17503_13_gram113_run : box17503_13_gram112_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_13_gram113_run0 :=
  box17503_13_gram113_run0_eq

private def box17503_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram113_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram113_left : Option (Grid 11) := box17503_13_gram113_leftRows.map Grid.ofRows
private theorem box17503_13_gram113_left_eq : splitChild? row17503Orientation.signs box17503_13_gram113_run0 0 0 1 8 (128102879811978) false = box17503_13_gram113_left := by decide +kernel

private def box17503_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram113_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram113_right : Option (Grid 11) := box17503_13_gram113_rightRows.map Grid.ofRows
private theorem box17503_13_gram113_right_eq : splitChild? row17503Orientation.signs box17503_13_gram113_run0 0 0 1 8 (128102879811978) true = box17503_13_gram113_right := by decide +kernel

private def box17503_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram113_left.bind (run row17503Orientation.signs 8 0x805282a1a2518031218082702150723051a850a85187a08751837083817350a287a1a08187318031))).map Grid.toRows)
private def box17503_13_gram114_run0 : Option (Grid 11) := box17503_13_gram114_run0Rows.map Grid.ofRows
private theorem box17503_13_gram114_run0_eq : (box17503_13_gram113_left.bind (run row17503Orientation.signs 8 0x805282a1a2518031218082702150723051a850a85187a08751837083817350a287a1a08187318031)) = box17503_13_gram114_run0 := by decide +kernel

private def box17503_13_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram114_run0.bind (run row17503Orientation.signs 8 0x805282a1a2518031218082702150723051a850a85187a087))).map Grid.toRows)
private def box17503_13_gram114_run8 : Option (Grid 11) := box17503_13_gram114_run8Rows.map Grid.ofRows
private theorem box17503_13_gram114_run8_eq : (box17503_13_gram114_run0.bind (run row17503Orientation.signs 8 0x805282a1a2518031218082702150723051a850a85187a087)) = box17503_13_gram114_run8 := by decide +kernel

private def box17503_13_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram114_run8.bind (run row17503Orientation.signs 4 0x805282a1a2518031))).map Grid.toRows)
private def box17503_13_gram114_run16 : Option (Grid 11) := box17503_13_gram114_run16Rows.map Grid.ofRows
private theorem box17503_13_gram114_run16_eq : (box17503_13_gram114_run8.bind (run row17503Orientation.signs 4 0x805282a1a2518031)) = box17503_13_gram114_run16 := by decide +kernel

private theorem box17503_13_gram114_run : box17503_13_gram113_left.bind (run row17503Orientation.signs 20 0x805282a1a2518031218082702150723051a850a85187a08751837083817350a287a1a08187318031) = box17503_13_gram114_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x805282a1a2518031218082702150723051a850a85187a08751837083817350a287a1a08187318031 box17503_13_gram114_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x805282a1a2518031218082702150723051a850a85187a087 box17503_13_gram114_run8_eq (box17503_13_gram114_run16_eq))

def box17503_13_gram114 : Tree 11 := .close 20 0x805282a1a2518031218082702150723051a850a85187a08751837083817350a287a1a08187318031
private theorem box17503_13_gram114_checked : box17503_13_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram114_run (by decide +kernel)

private def box17503_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram113_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a851a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram115_run0 : Option (Grid 11) := box17503_13_gram115_run0Rows.map Grid.ofRows
private theorem box17503_13_gram115_run0_eq : (box17503_13_gram113_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a851a8918487a3518384a1a381a0818031)) = box17503_13_gram115_run0 := by decide +kernel

private def box17503_13_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram115_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a8))).map Grid.toRows)
private def box17503_13_gram115_run8 : Option (Grid 11) := box17503_13_gram115_run8Rows.map Grid.ofRows
private theorem box17503_13_gram115_run8_eq : (box17503_13_gram115_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a8)) = box17503_13_gram115_run8 := by decide +kernel

private def box17503_13_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram115_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a2857183))).map Grid.toRows)
private def box17503_13_gram115_run16 : Option (Grid 11) := box17503_13_gram115_run16Rows.map Grid.ofRows
private theorem box17503_13_gram115_run16_eq : (box17503_13_gram115_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a2857183)) = box17503_13_gram115_run16 := by decide +kernel

private def box17503_13_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram115_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a1))).map Grid.toRows)
private def box17503_13_gram115_run24 : Option (Grid 11) := box17503_13_gram115_run24Rows.map Grid.ofRows
private theorem box17503_13_gram115_run24_eq : (box17503_13_gram115_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a0a9809276a285728575a174a1)) = box17503_13_gram115_run24 := by decide +kernel

private def box17503_13_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram115_run24.bind (run row17503Orientation.signs 5 0x927697a4976292a172a1))).map Grid.toRows)
private def box17503_13_gram115_run32 : Option (Grid 11) := box17503_13_gram115_run32Rows.map Grid.ofRows
private theorem box17503_13_gram115_run32_eq : (box17503_13_gram115_run24.bind (run row17503Orientation.signs 5 0x927697a4976292a172a1)) = box17503_13_gram115_run32 := by decide +kernel

private theorem box17503_13_gram115_run : box17503_13_gram113_right.bind (run row17503Orientation.signs 37 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a851a8918487a3518384a1a381a0818031) = box17503_13_gram115_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a851a8918487a3518384a1a381a0818031 box17503_13_gram115_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a8 box17503_13_gram115_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a2857183 box17503_13_gram115_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a4976292a172a1a92121a0a9809276a285728575a174a1 box17503_13_gram115_run24_eq (box17503_13_gram115_run32_eq))))

def box17503_13_gram115 : Tree 11 := .close 37 0x927697a4976292a172a1a92121a0a9809276a285728575a174a197817481904182a05187a087a28571837083904387a175a182a14381a25175a851a8918487a3518384a1a381a0818031
private theorem box17503_13_gram115_checked : box17503_13_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram113_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram115_run (by decide +kernel)

def box17503_13_gram113 : Tree 11 := .split 2 0x53a882a5 1 8 (128102879811978) box17503_13_gram114 box17503_13_gram115
private theorem box17503_13_gram113_checked : box17503_13_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram113_run box17503_13_gram113_left_eq box17503_13_gram113_right_eq box17503_13_gram114_checked box17503_13_gram115_checked

private def box17503_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram112_right.bind (run row17503Orientation.signs 5 0xa25151a8518353a8a381))).map Grid.toRows)
private def box17503_13_gram116_run0 : Option (Grid 11) := box17503_13_gram116_run0Rows.map Grid.ofRows
private theorem box17503_13_gram116_run0_eq : (box17503_13_gram112_right.bind (run row17503Orientation.signs 5 0xa25151a8518353a8a381)) = box17503_13_gram116_run0 := by decide +kernel

private theorem box17503_13_gram116_run : box17503_13_gram112_right.bind (run row17503Orientation.signs 5 0xa25151a8518353a8a381) = box17503_13_gram116_run0 :=
  box17503_13_gram116_run0_eq

private def box17503_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram116_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram116_left : Option (Grid 11) := box17503_13_gram116_leftRows.map Grid.ofRows
private theorem box17503_13_gram116_left_eq : splitChild? row17503Orientation.signs box17503_13_gram116_run0 0 0 1 8 (128102879811978) false = box17503_13_gram116_left := by decide +kernel

private def box17503_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram116_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram116_right : Option (Grid 11) := box17503_13_gram116_rightRows.map Grid.ofRows
private theorem box17503_13_gram116_right_eq : splitChild? row17503Orientation.signs box17503_13_gram116_run0 0 0 1 8 (128102879811978) true = box17503_13_gram116_right := by decide +kernel

private def box17503_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram116_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_13_gram117_run0 : Option (Grid 11) := box17503_13_gram117_run0Rows.map Grid.ofRows
private theorem box17503_13_gram117_run0_eq : (box17503_13_gram116_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_13_gram117_run0 := by decide +kernel

private theorem box17503_13_gram117_run : box17503_13_gram116_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_13_gram117_run0 :=
  box17503_13_gram117_run0_eq

def box17503_13_gram117 : Tree 11 := .close 2 0x87a18731
private theorem box17503_13_gram117_checked : box17503_13_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram117_run (by decide +kernel)

private def box17503_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram116_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a1438175a8a28587a3518384a182a1a3818031))).map Grid.toRows)
private def box17503_13_gram118_run0 : Option (Grid 11) := box17503_13_gram118_run0Rows.map Grid.ofRows
private theorem box17503_13_gram118_run0_eq : (box17503_13_gram116_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a1438175a8a28587a3518384a182a1a3818031)) = box17503_13_gram118_run0 := by decide +kernel

private def box17503_13_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram118_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a14381))).map Grid.toRows)
private def box17503_13_gram118_run8 : Option (Grid 11) := box17503_13_gram118_run8Rows.map Grid.ofRows
private theorem box17503_13_gram118_run8_eq : (box17503_13_gram118_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a14381)) = box17503_13_gram118_run8 := by decide +kernel

private def box17503_13_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram118_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a251873121a0a9805187a087a2859184))).map Grid.toRows)
private def box17503_13_gram118_run16 : Option (Grid 11) := box17503_13_gram118_run16Rows.map Grid.ofRows
private theorem box17503_13_gram118_run16_eq : (box17503_13_gram118_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a251873121a0a9805187a087a2859184)) = box17503_13_gram118_run16 := by decide +kernel

private def box17503_13_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram118_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781))).map Grid.toRows)
private def box17503_13_gram118_run24 : Option (Grid 11) := box17503_13_gram118_run24Rows.map Grid.ofRows
private theorem box17503_13_gram118_run24_eq : (box17503_13_gram118_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781)) = box17503_13_gram118_run24 := by decide +kernel

private theorem box17503_13_gram118_run : box17503_13_gram116_right.bind (run row17503Orientation.signs 29 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a1438175a8a28587a3518384a182a1a3818031) = box17503_13_gram118_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a1438175a8a28587a3518384a182a1a3818031 box17503_13_gram118_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a14381 box17503_13_gram118_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276976292a172a19781a251873121a0a9805187a087a2859184 box17503_13_gram118_run16_eq (box17503_13_gram118_run24_eq)))

def box17503_13_gram118 : Tree 11 := .close 29 0x9276976292a172a19781a251873121a0a9805187a087a2859184718370838173904387a175a182a1438175a8a28587a3518384a182a1a3818031
private theorem box17503_13_gram118_checked : box17503_13_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram118_run (by decide +kernel)

def box17503_13_gram116 : Tree 11 := .split 5 0xa25151a8518353a8a381 1 8 (128102879811978) box17503_13_gram117 box17503_13_gram118
private theorem box17503_13_gram116_checked : box17503_13_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram112_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram116_run box17503_13_gram116_left_eq box17503_13_gram116_right_eq box17503_13_gram117_checked box17503_13_gram118_checked

def box17503_13_gram112 : Tree 11 := .split 1 0xa041 8 10 (-125969007956764) box17503_13_gram113 box17503_13_gram116
private theorem box17503_13_gram112_checked : box17503_13_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram112_run box17503_13_gram112_left_eq box17503_13_gram112_right_eq box17503_13_gram113_checked box17503_13_gram116_checked

def box17503_13_gram108 : Tree 11 := .split 3 0x408184a18031 1 10 (26946558760064) box17503_13_gram109 box17503_13_gram112
theorem box17503_13_gram108_checked : box17503_13_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram107_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram108_run box17503_13_gram108_left_eq box17503_13_gram108_right_eq box17503_13_gram109_checked box17503_13_gram112_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
