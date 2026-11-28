module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram269_run : box17503_5_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1_right

private def box17503_5_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1_right 0 0 1 8 (97887140219935) false).map Grid.toRows)
private def box17503_5_gram269_left : Option (Grid 11) := box17503_5_gram269_leftRows.map Grid.ofRows
private theorem box17503_5_gram269_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1_right 0 0 1 8 (97887140219935) false = box17503_5_gram269_left := by decide +kernel

private def box17503_5_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1_right 0 0 1 8 (97887140219935) true).map Grid.toRows)
private def box17503_5_gram269_right : Option (Grid 11) := box17503_5_gram269_rightRows.map Grid.ofRows
private theorem box17503_5_gram269_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1_right 0 0 1 8 (97887140219935) true = box17503_5_gram269_right := by decide +kernel

private def box17503_5_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram269_left.bind (run row17503Orientation.signs 3 0xa387a87187a1))).map Grid.toRows)
private def box17503_5_gram270_run0 : Option (Grid 11) := box17503_5_gram270_run0Rows.map Grid.ofRows
private theorem box17503_5_gram270_run0_eq : (box17503_5_gram269_left.bind (run row17503Orientation.signs 3 0xa387a87187a1)) = box17503_5_gram270_run0 := by decide +kernel

private theorem box17503_5_gram270_run : box17503_5_gram269_left.bind (run row17503Orientation.signs 3 0xa387a87187a1) = box17503_5_gram270_run0 :=
  box17503_5_gram270_run0_eq

private def box17503_5_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram270_run0 0 0 1 10 (43582074770383) false).map Grid.toRows)
private def box17503_5_gram270_left : Option (Grid 11) := box17503_5_gram270_leftRows.map Grid.ofRows
private theorem box17503_5_gram270_left_eq : splitChild? row17503Orientation.signs box17503_5_gram270_run0 0 0 1 10 (43582074770383) false = box17503_5_gram270_left := by decide +kernel

private def box17503_5_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram270_run0 0 0 1 10 (43582074770383) true).map Grid.toRows)
private def box17503_5_gram270_right : Option (Grid 11) := box17503_5_gram270_rightRows.map Grid.ofRows
private theorem box17503_5_gram270_right_eq : splitChild? row17503Orientation.signs box17503_5_gram270_run0 0 0 1 10 (43582074770383) true = box17503_5_gram270_right := by decide +kernel

private def box17503_5_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram270_left.bind (run row17503Orientation.signs 3 0xa87387a1a371))).map Grid.toRows)
private def box17503_5_gram271_run0 : Option (Grid 11) := box17503_5_gram271_run0Rows.map Grid.ofRows
private theorem box17503_5_gram271_run0_eq : (box17503_5_gram270_left.bind (run row17503Orientation.signs 3 0xa87387a1a371)) = box17503_5_gram271_run0 := by decide +kernel

private theorem box17503_5_gram271_run : box17503_5_gram270_left.bind (run row17503Orientation.signs 3 0xa87387a1a371) = box17503_5_gram271_run0 :=
  box17503_5_gram271_run0_eq

def box17503_5_gram271 : Tree 11 := .close 3 0xa87387a1a371
private theorem box17503_5_gram271_checked : box17503_5_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram270_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram271_run (by decide +kernel)

private def box17503_5_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram270_right.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a787a3a871a38787a3a871a38787a3a871a38787a387a1a871))).map Grid.toRows)
private def box17503_5_gram272_run0 : Option (Grid 11) := box17503_5_gram272_run0Rows.map Grid.ofRows
private theorem box17503_5_gram272_run0_eq : (box17503_5_gram270_right.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a787a3a871a38787a3a871a38787a3a871a38787a387a1a871)) = box17503_5_gram272_run0 := by decide +kernel

private def box17503_5_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram272_run0.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a787a3a871a38787a3))).map Grid.toRows)
private def box17503_5_gram272_run8 : Option (Grid 11) := box17503_5_gram272_run8Rows.map Grid.ofRows
private theorem box17503_5_gram272_run8_eq : (box17503_5_gram272_run0.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a787a3a871a38787a3)) = box17503_5_gram272_run8 := by decide +kernel

private def box17503_5_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram272_run8.bind (run row17503Orientation.signs 1 0xa052))).map Grid.toRows)
private def box17503_5_gram272_run16 : Option (Grid 11) := box17503_5_gram272_run16Rows.map Grid.ofRows
private theorem box17503_5_gram272_run16_eq : (box17503_5_gram272_run8.bind (run row17503Orientation.signs 1 0xa052)) = box17503_5_gram272_run16 := by decide +kernel

private theorem box17503_5_gram272_run : box17503_5_gram270_right.bind (run row17503Orientation.signs 17 0xa052a281a081a87181a787a3a871a38787a3a871a38787a3a871a38787a387a1a871) = box17503_5_gram272_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa052a281a081a87181a787a3a871a38787a3a871a38787a3a871a38787a387a1a871 box17503_5_gram272_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa052a281a081a87181a787a3a871a38787a3 box17503_5_gram272_run8_eq (box17503_5_gram272_run16_eq))

def box17503_5_gram272 : Tree 11 := .close 17 0xa052a281a081a87181a787a3a871a38787a3a871a38787a3a871a38787a387a1a871
private theorem box17503_5_gram272_checked : box17503_5_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram270_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram272_run (by decide +kernel)

def box17503_5_gram270 : Tree 11 := .split 3 0xa387a87187a1 1 10 (43582074770383) box17503_5_gram271 box17503_5_gram272
private theorem box17503_5_gram270_checked : box17503_5_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram269_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram270_run box17503_5_gram270_left_eq box17503_5_gram270_right_eq box17503_5_gram271_checked box17503_5_gram272_checked

private theorem box17503_5_gram273_run : box17503_5_gram269_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram269_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram269_right

private def box17503_5_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram269_right 0 0 1 10 (43582074770383) false).map Grid.toRows)
private def box17503_5_gram273_left : Option (Grid 11) := box17503_5_gram273_leftRows.map Grid.ofRows
private theorem box17503_5_gram273_left_eq : splitChild? row17503Orientation.signs box17503_5_gram269_right 0 0 1 10 (43582074770383) false = box17503_5_gram273_left := by decide +kernel

private def box17503_5_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram269_right 0 0 1 10 (43582074770383) true).map Grid.toRows)
private def box17503_5_gram273_right : Option (Grid 11) := box17503_5_gram273_rightRows.map Grid.ofRows
private theorem box17503_5_gram273_right_eq : splitChild? row17503Orientation.signs box17503_5_gram269_right 0 0 1 10 (43582074770383) true = box17503_5_gram273_right := by decide +kernel

private def box17503_5_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram273_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_5_gram274_run0 : Option (Grid 11) := box17503_5_gram274_run0Rows.map Grid.ofRows
private theorem box17503_5_gram274_run0_eq : (box17503_5_gram273_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_5_gram274_run0 := by decide +kernel

private theorem box17503_5_gram274_run : box17503_5_gram273_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_5_gram274_run0 :=
  box17503_5_gram274_run0_eq

private def box17503_5_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram274_run0 0 0 8 10 (-43582074770383) false).map Grid.toRows)
private def box17503_5_gram274_left : Option (Grid 11) := box17503_5_gram274_leftRows.map Grid.ofRows
private theorem box17503_5_gram274_left_eq : splitChild? row17503Orientation.signs box17503_5_gram274_run0 0 0 8 10 (-43582074770383) false = box17503_5_gram274_left := by decide +kernel

private def box17503_5_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram274_run0 0 0 8 10 (-43582074770383) true).map Grid.toRows)
private def box17503_5_gram274_right : Option (Grid 11) := box17503_5_gram274_rightRows.map Grid.ofRows
private theorem box17503_5_gram274_right_eq : splitChild? row17503Orientation.signs box17503_5_gram274_run0 0 0 8 10 (-43582074770383) true = box17503_5_gram274_right := by decide +kernel

private theorem box17503_5_gram275_run : box17503_5_gram274_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram274_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram274_left

private def box17503_5_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram274_left 0 0 1 8 (147342032273129) false).map Grid.toRows)
private def box17503_5_gram275_left : Option (Grid 11) := box17503_5_gram275_leftRows.map Grid.ofRows
private theorem box17503_5_gram275_left_eq : splitChild? row17503Orientation.signs box17503_5_gram274_left 0 0 1 8 (147342032273129) false = box17503_5_gram275_left := by decide +kernel

private def box17503_5_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram274_left 0 0 1 8 (147342032273129) true).map Grid.toRows)
private def box17503_5_gram275_right : Option (Grid 11) := box17503_5_gram275_rightRows.map Grid.ofRows
private theorem box17503_5_gram275_right_eq : splitChild? row17503Orientation.signs box17503_5_gram274_left 0 0 1 8 (147342032273129) true = box17503_5_gram275_right := by decide +kernel

private def box17503_5_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram275_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram276_run0 : Option (Grid 11) := box17503_5_gram276_run0Rows.map Grid.ofRows
private theorem box17503_5_gram276_run0_eq : (box17503_5_gram275_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram276_run0 := by decide +kernel

private theorem box17503_5_gram276_run : box17503_5_gram275_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram276_run0 :=
  box17503_5_gram276_run0_eq

def box17503_5_gram276 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram276_checked : box17503_5_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram275_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram276_run (by decide +kernel)

private theorem box17503_5_gram277_run : box17503_5_gram275_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram275_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram275_right

private def box17503_5_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram275_right 0 0 1 10 (18046266511059) false).map Grid.toRows)
private def box17503_5_gram277_left : Option (Grid 11) := box17503_5_gram277_leftRows.map Grid.ofRows
private theorem box17503_5_gram277_left_eq : splitChild? row17503Orientation.signs box17503_5_gram275_right 0 0 1 10 (18046266511059) false = box17503_5_gram277_left := by decide +kernel

private def box17503_5_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram275_right 0 0 1 10 (18046266511059) true).map Grid.toRows)
private def box17503_5_gram277_right : Option (Grid 11) := box17503_5_gram277_rightRows.map Grid.ofRows
private theorem box17503_5_gram277_right_eq : splitChild? row17503Orientation.signs box17503_5_gram275_right 0 0 1 10 (18046266511059) true = box17503_5_gram277_right := by decide +kernel

private def box17503_5_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram277_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram278_run0 : Option (Grid 11) := box17503_5_gram278_run0Rows.map Grid.ofRows
private theorem box17503_5_gram278_run0_eq : (box17503_5_gram277_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram278_run0 := by decide +kernel

private theorem box17503_5_gram278_run : box17503_5_gram277_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram278_run0 :=
  box17503_5_gram278_run0_eq

def box17503_5_gram278 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram278_checked : box17503_5_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram277_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram278_run (by decide +kernel)

private theorem box17503_5_gram279_run : box17503_5_gram277_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram277_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram277_right

private def box17503_5_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram277_right 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram279_left : Option (Grid 11) := box17503_5_gram279_leftRows.map Grid.ofRows
private theorem box17503_5_gram279_left_eq : splitChild? row17503Orientation.signs box17503_5_gram277_right 0 0 8 10 (-69117883029707) false = box17503_5_gram279_left := by decide +kernel

private def box17503_5_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram277_right 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram279_right : Option (Grid 11) := box17503_5_gram279_rightRows.map Grid.ofRows
private theorem box17503_5_gram279_right_eq : splitChild? row17503Orientation.signs box17503_5_gram277_right 0 0 8 10 (-69117883029707) true = box17503_5_gram279_right := by decide +kernel

private def box17503_5_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram279_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a75187508787a575a151a8518353a8a381))).map Grid.toRows)
private def box17503_5_gram280_run0 : Option (Grid 11) := box17503_5_gram280_run0Rows.map Grid.ofRows
private theorem box17503_5_gram280_run0_eq : (box17503_5_gram279_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a75187508787a575a151a8518353a8a381)) = box17503_5_gram280_run0 := by decide +kernel

private def box17503_5_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram280_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a7))).map Grid.toRows)
private def box17503_5_gram280_run8 : Option (Grid 11) := box17503_5_gram280_run8Rows.map Grid.ofRows
private theorem box17503_5_gram280_run8_eq : (box17503_5_gram280_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a7)) = box17503_5_gram280_run8 := by decide +kernel

private def box17503_5_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram280_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a0879183a083a052))).map Grid.toRows)
private def box17503_5_gram280_run16 : Option (Grid 11) := box17503_5_gram280_run16Rows.map Grid.ofRows
private theorem box17503_5_gram280_run16_eq : (box17503_5_gram280_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a0879183a083a052)) = box17503_5_gram280_run16 := by decide +kernel

private def box17503_5_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram280_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781))).map Grid.toRows)
private def box17503_5_gram280_run24 : Option (Grid 11) := box17503_5_gram280_run24Rows.map Grid.ofRows
private theorem box17503_5_gram280_run24_eq : (box17503_5_gram280_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781)) = box17503_5_gram280_run24 := by decide +kernel

private theorem box17503_5_gram280_run : box17503_5_gram279_left.bind (run row17503Orientation.signs 29 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a75187508787a575a151a8518353a8a381) = box17503_5_gram280_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a75187508787a575a151a8518353a8a381 box17503_5_gram280_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a7 box17503_5_gram280_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276976292a172a19781a25121a0a9805187a0879183a083a052 box17503_5_gram280_run16_eq (box17503_5_gram280_run24_eq)))

def box17503_5_gram280 : Tree 11 := .close 29 0x9276976292a172a19781a25121a0a9805187a0879183a083a05287a1a871a371a251873171a851a881a75187508787a575a151a8518353a8a381
private theorem box17503_5_gram280_checked : box17503_5_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram279_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram280_run (by decide +kernel)

private def box17503_5_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram279_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram281_run0 : Option (Grid 11) := box17503_5_gram281_run0Rows.map Grid.ofRows
private theorem box17503_5_gram281_run0_eq : (box17503_5_gram279_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram281_run0 := by decide +kernel

private theorem box17503_5_gram281_run : box17503_5_gram279_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram281_run0 :=
  box17503_5_gram281_run0_eq

def box17503_5_gram281 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram281_checked : box17503_5_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram279_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram281_run (by decide +kernel)

def box17503_5_gram279 : Tree 11 := .split 0 0x0 8 10 (-69117883029707) box17503_5_gram280 box17503_5_gram281
private theorem box17503_5_gram279_checked : box17503_5_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram277_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram279_run box17503_5_gram279_left_eq box17503_5_gram279_right_eq box17503_5_gram280_checked box17503_5_gram281_checked

def box17503_5_gram277 : Tree 11 := .split 0 0x0 1 10 (18046266511059) box17503_5_gram278 box17503_5_gram279
private theorem box17503_5_gram277_checked : box17503_5_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram277_run box17503_5_gram277_left_eq box17503_5_gram277_right_eq box17503_5_gram278_checked box17503_5_gram279_checked

def box17503_5_gram275 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram276 box17503_5_gram277
private theorem box17503_5_gram275_checked : box17503_5_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram274_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram275_run box17503_5_gram275_left_eq box17503_5_gram275_right_eq box17503_5_gram276_checked box17503_5_gram277_checked

private def box17503_5_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram274_right.bind (run row17503Orientation.signs 7 0x31a881a7a38787a3a87387a1a381))).map Grid.toRows)
private def box17503_5_gram282_run0 : Option (Grid 11) := box17503_5_gram282_run0Rows.map Grid.ofRows
private theorem box17503_5_gram282_run0_eq : (box17503_5_gram274_right.bind (run row17503Orientation.signs 7 0x31a881a7a38787a3a87387a1a381)) = box17503_5_gram282_run0 := by decide +kernel

private theorem box17503_5_gram282_run : box17503_5_gram274_right.bind (run row17503Orientation.signs 7 0x31a881a7a38787a3a87387a1a381) = box17503_5_gram282_run0 :=
  box17503_5_gram282_run0_eq

def box17503_5_gram282 : Tree 11 := .close 7 0x31a881a7a38787a3a87387a1a381
private theorem box17503_5_gram282_checked : box17503_5_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram274_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram282_run (by decide +kernel)

def box17503_5_gram274 : Tree 11 := .split 1 0xa371 8 10 (-43582074770383) box17503_5_gram275 box17503_5_gram282
private theorem box17503_5_gram274_checked : box17503_5_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram273_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram274_run box17503_5_gram274_left_eq box17503_5_gram274_right_eq box17503_5_gram275_checked box17503_5_gram282_checked

private theorem box17503_5_gram283_run : box17503_5_gram273_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram273_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram273_right

private def box17503_5_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram273_right 0 0 8 10 (-43582074770383) false).map Grid.toRows)
private def box17503_5_gram283_left : Option (Grid 11) := box17503_5_gram283_leftRows.map Grid.ofRows
private theorem box17503_5_gram283_left_eq : splitChild? row17503Orientation.signs box17503_5_gram273_right 0 0 8 10 (-43582074770383) false = box17503_5_gram283_left := by decide +kernel

private def box17503_5_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram273_right 0 0 8 10 (-43582074770383) true).map Grid.toRows)
private def box17503_5_gram283_right : Option (Grid 11) := box17503_5_gram283_rightRows.map Grid.ofRows
private theorem box17503_5_gram283_right_eq : splitChild? row17503Orientation.signs box17503_5_gram273_right 0 0 8 10 (-43582074770383) true = box17503_5_gram283_right := by decide +kernel

private theorem box17503_5_gram284_run : box17503_5_gram283_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram283_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram283_left

private def box17503_5_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram283_left 0 0 1 8 (147342032273129) false).map Grid.toRows)
private def box17503_5_gram284_left : Option (Grid 11) := box17503_5_gram284_leftRows.map Grid.ofRows
private theorem box17503_5_gram284_left_eq : splitChild? row17503Orientation.signs box17503_5_gram283_left 0 0 1 8 (147342032273129) false = box17503_5_gram284_left := by decide +kernel

private def box17503_5_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram283_left 0 0 1 8 (147342032273129) true).map Grid.toRows)
private def box17503_5_gram284_right : Option (Grid 11) := box17503_5_gram284_rightRows.map Grid.ofRows
private theorem box17503_5_gram284_right_eq : splitChild? row17503Orientation.signs box17503_5_gram283_left 0 0 1 8 (147342032273129) true = box17503_5_gram284_right := by decide +kernel

private theorem box17503_5_gram285_run : box17503_5_gram284_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram284_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram284_left

private def box17503_5_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram284_left 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram285_left : Option (Grid 11) := box17503_5_gram285_leftRows.map Grid.ofRows
private theorem box17503_5_gram285_left_eq : splitChild? row17503Orientation.signs box17503_5_gram284_left 0 0 1 10 (69117883029706) false = box17503_5_gram285_left := by decide +kernel

private def box17503_5_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram284_left 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram285_right : Option (Grid 11) := box17503_5_gram285_rightRows.map Grid.ofRows
private theorem box17503_5_gram285_right_eq : splitChild? row17503Orientation.signs box17503_5_gram284_left 0 0 1 10 (69117883029706) true = box17503_5_gram285_right := by decide +kernel

private theorem box17503_5_gram286_run : box17503_5_gram285_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram285_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram285_left

private def box17503_5_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram285_left 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram286_left : Option (Grid 11) := box17503_5_gram286_leftRows.map Grid.ofRows
private theorem box17503_5_gram286_left_eq : splitChild? row17503Orientation.signs box17503_5_gram285_left 0 0 8 10 (-69117883029707) false = box17503_5_gram286_left := by decide +kernel

private def box17503_5_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram285_left 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram286_right : Option (Grid 11) := box17503_5_gram286_rightRows.map Grid.ofRows
private theorem box17503_5_gram286_right_eq : splitChild? row17503Orientation.signs box17503_5_gram285_left 0 0 8 10 (-69117883029707) true = box17503_5_gram286_right := by decide +kernel

private def box17503_5_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram286_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_5_gram287_run0 : Option (Grid 11) := box17503_5_gram287_run0Rows.map Grid.ofRows
private theorem box17503_5_gram287_run0_eq : (box17503_5_gram286_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_5_gram287_run0 := by decide +kernel

private theorem box17503_5_gram287_run : box17503_5_gram286_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_5_gram287_run0 :=
  box17503_5_gram287_run0_eq

def box17503_5_gram287 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_5_gram287_checked : box17503_5_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram286_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram287_run (by decide +kernel)

private def box17503_5_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram286_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram288_run0 : Option (Grid 11) := box17503_5_gram288_run0Rows.map Grid.ofRows
private theorem box17503_5_gram288_run0_eq : (box17503_5_gram286_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram288_run0 := by decide +kernel

private theorem box17503_5_gram288_run : box17503_5_gram286_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram288_run0 :=
  box17503_5_gram288_run0_eq

def box17503_5_gram288 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram288_checked : box17503_5_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram286_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram288_run (by decide +kernel)

def box17503_5_gram286 : Tree 11 := .split 0 0x0 8 10 (-69117883029707) box17503_5_gram287 box17503_5_gram288
private theorem box17503_5_gram286_checked : box17503_5_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram285_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram286_run box17503_5_gram286_left_eq box17503_5_gram286_right_eq box17503_5_gram287_checked box17503_5_gram288_checked

private def box17503_5_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram285_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_5_gram289_run0 : Option (Grid 11) := box17503_5_gram289_run0Rows.map Grid.ofRows
private theorem box17503_5_gram289_run0_eq : (box17503_5_gram285_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_5_gram289_run0 := by decide +kernel

private theorem box17503_5_gram289_run : box17503_5_gram285_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_5_gram289_run0 :=
  box17503_5_gram289_run0_eq

private def box17503_5_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram289_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram289_left : Option (Grid 11) := box17503_5_gram289_leftRows.map Grid.ofRows
private theorem box17503_5_gram289_left_eq : splitChild? row17503Orientation.signs box17503_5_gram289_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram289_left := by decide +kernel

private def box17503_5_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram289_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram289_right : Option (Grid 11) := box17503_5_gram289_rightRows.map Grid.ofRows
private theorem box17503_5_gram289_right_eq : splitChild? row17503Orientation.signs box17503_5_gram289_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram289_right := by decide +kernel

private def box17503_5_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram289_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_5_gram290_run0 : Option (Grid 11) := box17503_5_gram290_run0Rows.map Grid.ofRows
private theorem box17503_5_gram290_run0_eq : (box17503_5_gram289_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a25151a8518353a8a083a381)) = box17503_5_gram290_run0 := by decide +kernel

private def box17503_5_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram290_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1))).map Grid.toRows)
private def box17503_5_gram290_run8 : Option (Grid 11) := box17503_5_gram290_run8Rows.map Grid.ofRows
private theorem box17503_5_gram290_run8_eq : (box17503_5_gram290_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1)) = box17503_5_gram290_run8 := by decide +kernel

private theorem box17503_5_gram290_run : box17503_5_gram289_left.bind (run row17503Orientation.signs 16 0xa28582a1a28582a1a28582a1a28582a1a28582a1a25151a8518353a8a083a381) = box17503_5_gram290_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a25151a8518353a8a083a381 box17503_5_gram290_run0_eq (box17503_5_gram290_run8_eq)

private def box17503_5_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram290_run8 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram290_left : Option (Grid 11) := box17503_5_gram290_leftRows.map Grid.ofRows
private theorem box17503_5_gram290_left_eq : splitChild? row17503Orientation.signs box17503_5_gram290_run8 0 0 1 8 (122614586246532) false = box17503_5_gram290_left := by decide +kernel

private def box17503_5_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram290_run8 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram290_right : Option (Grid 11) := box17503_5_gram290_rightRows.map Grid.ofRows
private theorem box17503_5_gram290_right_eq : splitChild? row17503Orientation.signs box17503_5_gram290_run8 0 0 1 8 (122614586246532) true = box17503_5_gram290_right := by decide +kernel

private def box17503_5_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram290_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_5_gram291_run0 : Option (Grid 11) := box17503_5_gram291_run0Rows.map Grid.ofRows
private theorem box17503_5_gram291_run0_eq : (box17503_5_gram290_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_5_gram291_run0 := by decide +kernel

private theorem box17503_5_gram291_run : box17503_5_gram290_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_5_gram291_run0 :=
  box17503_5_gram291_run0_eq

def box17503_5_gram291 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_5_gram291_checked : box17503_5_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram290_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram291_run (by decide +kernel)

private def box17503_5_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram290_right.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a285918487a3908384a182a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram292_run0 : Option (Grid 11) := box17503_5_gram292_run0Rows.map Grid.ofRows
private theorem box17503_5_gram292_run0_eq : (box17503_5_gram290_right.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a285918487a3908384a182a1a3819381a0818031)) = box17503_5_gram292_run0 := by decide +kernel

private def box17503_5_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram292_run0.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a2859184))).map Grid.toRows)
private def box17503_5_gram292_run8 : Option (Grid 11) := box17503_5_gram292_run8Rows.map Grid.ofRows
private theorem box17503_5_gram292_run8_eq : (box17503_5_gram292_run0.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a2859184)) = box17503_5_gram292_run8 := by decide +kernel

private def box17503_5_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram292_run8.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a28571838173))).map Grid.toRows)
private def box17503_5_gram292_run16 : Option (Grid 11) := box17503_5_gram292_run16Rows.map Grid.ofRows
private theorem box17503_5_gram292_run16_eq : (box17503_5_gram292_run8.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a28571838173)) = box17503_5_gram292_run16 := by decide +kernel

private def box17503_5_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram292_run16.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a2517251))).map Grid.toRows)
private def box17503_5_gram292_run24 : Option (Grid 11) := box17503_5_gram292_run24Rows.map Grid.ofRows
private theorem box17503_5_gram292_run24_eq : (box17503_5_gram292_run16.bind (run row17503Orientation.signs 8 0x927692859574976275a174a154a192a197817481a2517251)) = box17503_5_gram292_run24 := by decide +kernel

private def box17503_5_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram292_run24.bind (run row17503Orientation.signs 4 0x9276928595749762))).map Grid.toRows)
private def box17503_5_gram292_run32 : Option (Grid 11) := box17503_5_gram292_run32Rows.map Grid.ofRows
private theorem box17503_5_gram292_run32_eq : (box17503_5_gram292_run24.bind (run row17503Orientation.signs 4 0x9276928595749762)) = box17503_5_gram292_run32 := by decide +kernel

private theorem box17503_5_gram292_run : box17503_5_gram290_right.bind (run row17503Orientation.signs 36 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a285918487a3908384a182a1a3819381a0818031) = box17503_5_gram292_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a285918487a3908384a182a1a3819381a0818031 box17503_5_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a2859184 box17503_5_gram292_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a28571838173 box17503_5_gram292_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x927692859574976275a174a154a192a197817481a2517251 box17503_5_gram292_run24_eq (box17503_5_gram292_run32_eq))))

def box17503_5_gram292 : Tree 11 := .close 36 0x927692859574976275a174a154a192a197817481a251725182a021a0a9805187a087a2857183817387a175a182a075a871a851a8a285918487a3908384a182a1a3819381a0818031
private theorem box17503_5_gram292_checked : box17503_5_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram290_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram292_run (by decide +kernel)

def box17503_5_gram290 : Tree 11 := .split 16 0xa28582a1a28582a1a28582a1a28582a1a28582a1a25151a8518353a8a083a381 1 8 (122614586246532) box17503_5_gram291 box17503_5_gram292
private theorem box17503_5_gram290_checked : box17503_5_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram289_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram290_run box17503_5_gram290_left_eq box17503_5_gram290_right_eq box17503_5_gram291_checked box17503_5_gram292_checked

private def box17503_5_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram289_right.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_5_gram293_run0 : Option (Grid 11) := box17503_5_gram293_run0Rows.map Grid.ofRows
private theorem box17503_5_gram293_run0_eq : (box17503_5_gram289_right.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_5_gram293_run0 := by decide +kernel

private theorem box17503_5_gram293_run : box17503_5_gram289_right.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_5_gram293_run0 :=
  box17503_5_gram293_run0_eq

private def box17503_5_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram293_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram293_left : Option (Grid 11) := box17503_5_gram293_leftRows.map Grid.ofRows
private theorem box17503_5_gram293_left_eq : splitChild? row17503Orientation.signs box17503_5_gram293_run0 0 0 1 8 (122614586246532) false = box17503_5_gram293_left := by decide +kernel

private def box17503_5_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram293_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram293_right : Option (Grid 11) := box17503_5_gram293_rightRows.map Grid.ofRows
private theorem box17503_5_gram293_right_eq : splitChild? row17503Orientation.signs box17503_5_gram293_run0 0 0 1 8 (122614586246532) true = box17503_5_gram293_right := by decide +kernel

private def box17503_5_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram293_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_5_gram294_run0 : Option (Grid 11) := box17503_5_gram294_run0Rows.map Grid.ofRows
private theorem box17503_5_gram294_run0_eq : (box17503_5_gram293_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_5_gram294_run0 := by decide +kernel

private theorem box17503_5_gram294_run : box17503_5_gram293_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_5_gram294_run0 :=
  box17503_5_gram294_run0_eq

def box17503_5_gram294 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_5_gram294_checked : box17503_5_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram293_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram294_run (by decide +kernel)

private def box17503_5_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram293_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_5_gram295_run0 : Option (Grid 11) := box17503_5_gram295_run0Rows.map Grid.ofRows
private theorem box17503_5_gram295_run0_eq : (box17503_5_gram293_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_5_gram295_run0 := by decide +kernel

private theorem box17503_5_gram295_run : box17503_5_gram293_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_5_gram295_run0 :=
  box17503_5_gram295_run0_eq

def box17503_5_gram295 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_5_gram295_checked : box17503_5_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram293_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram295_run (by decide +kernel)

def box17503_5_gram293 : Tree 11 := .split 2 0x87a3a381 1 8 (122614586246532) box17503_5_gram294 box17503_5_gram295
private theorem box17503_5_gram293_checked : box17503_5_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram289_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram293_run box17503_5_gram293_left_eq box17503_5_gram293_right_eq box17503_5_gram294_checked box17503_5_gram295_checked

def box17503_5_gram289 : Tree 11 := .split 2 0xa371a041 8 10 (-69117883029707) box17503_5_gram290 box17503_5_gram293
private theorem box17503_5_gram289_checked : box17503_5_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram285_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram289_run box17503_5_gram289_left_eq box17503_5_gram289_right_eq box17503_5_gram290_checked box17503_5_gram293_checked

def box17503_5_gram285 : Tree 11 := .split 0 0x0 1 10 (69117883029706) box17503_5_gram286 box17503_5_gram289
private theorem box17503_5_gram285_checked : box17503_5_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram284_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram285_run box17503_5_gram285_left_eq box17503_5_gram285_right_eq box17503_5_gram286_checked box17503_5_gram289_checked

private def box17503_5_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram284_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram296_run0 : Option (Grid 11) := box17503_5_gram296_run0Rows.map Grid.ofRows
private theorem box17503_5_gram296_run0_eq : (box17503_5_gram284_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram296_run0 := by decide +kernel

private theorem box17503_5_gram296_run : box17503_5_gram284_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram296_run0 :=
  box17503_5_gram296_run0_eq

private def box17503_5_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram296_run0 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram296_left : Option (Grid 11) := box17503_5_gram296_leftRows.map Grid.ofRows
private theorem box17503_5_gram296_left_eq : splitChild? row17503Orientation.signs box17503_5_gram296_run0 0 0 1 10 (69117883029706) false = box17503_5_gram296_left := by decide +kernel

private def box17503_5_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram296_run0 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram296_right : Option (Grid 11) := box17503_5_gram296_rightRows.map Grid.ofRows
private theorem box17503_5_gram296_right_eq : splitChild? row17503Orientation.signs box17503_5_gram296_run0 0 0 1 10 (69117883029706) true = box17503_5_gram296_right := by decide +kernel

private theorem box17503_5_gram297_run : box17503_5_gram296_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram296_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram296_left

private def box17503_5_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram296_left 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram297_left : Option (Grid 11) := box17503_5_gram297_leftRows.map Grid.ofRows
private theorem box17503_5_gram297_left_eq : splitChild? row17503Orientation.signs box17503_5_gram296_left 0 0 8 10 (-69117883029707) false = box17503_5_gram297_left := by decide +kernel

private def box17503_5_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram296_left 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram297_right : Option (Grid 11) := box17503_5_gram297_rightRows.map Grid.ofRows
private theorem box17503_5_gram297_right_eq : splitChild? row17503Orientation.signs box17503_5_gram296_left 0 0 8 10 (-69117883029707) true = box17503_5_gram297_right := by decide +kernel

private def box17503_5_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram297_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_5_gram298_run0 : Option (Grid 11) := box17503_5_gram298_run0Rows.map Grid.ofRows
private theorem box17503_5_gram298_run0_eq : (box17503_5_gram297_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_5_gram298_run0 := by decide +kernel

private theorem box17503_5_gram298_run : box17503_5_gram297_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_5_gram298_run0 :=
  box17503_5_gram298_run0_eq

private def box17503_5_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram298_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram298_left : Option (Grid 11) := box17503_5_gram298_leftRows.map Grid.ofRows
private theorem box17503_5_gram298_left_eq : splitChild? row17503Orientation.signs box17503_5_gram298_run0 0 0 1 8 (172069478299726) false = box17503_5_gram298_left := by decide +kernel

private def box17503_5_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram298_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram298_right : Option (Grid 11) := box17503_5_gram298_rightRows.map Grid.ofRows
private theorem box17503_5_gram298_right_eq : splitChild? row17503Orientation.signs box17503_5_gram298_run0 0 0 1 8 (172069478299726) true = box17503_5_gram298_right := by decide +kernel

private def box17503_5_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram298_left.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a251873171a851a887a39183518384a1a3818031))).map Grid.toRows)
private def box17503_5_gram299_run0 : Option (Grid 11) := box17503_5_gram299_run0Rows.map Grid.ofRows
private theorem box17503_5_gram299_run0_eq : (box17503_5_gram298_left.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a251873171a851a887a39183518384a1a3818031)) = box17503_5_gram299_run0 := by decide +kernel

private def box17503_5_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram299_run0.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a2518731))).map Grid.toRows)
private def box17503_5_gram299_run8 : Option (Grid 11) := box17503_5_gram299_run8Rows.map Grid.ofRows
private theorem box17503_5_gram299_run8_eq : (box17503_5_gram299_run0.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a2518731)) = box17503_5_gram299_run8 := by decide +kernel

private def box17503_5_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram299_run8.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a1))).map Grid.toRows)
private def box17503_5_gram299_run16 : Option (Grid 11) := box17503_5_gram299_run16Rows.map Grid.ofRows
private theorem box17503_5_gram299_run16_eq : (box17503_5_gram299_run8.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a1)) = box17503_5_gram299_run16 := by decide +kernel

private def box17503_5_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram299_run16.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a187))).map Grid.toRows)
private def box17503_5_gram299_run24 : Option (Grid 11) := box17503_5_gram299_run24Rows.map Grid.ofRows
private theorem box17503_5_gram299_run24_eq : (box17503_5_gram299_run16.bind (run row17503Orientation.signs 8 0x9276976292a19781a251725121a071a8a187)) = box17503_5_gram299_run24 := by decide +kernel

private def box17503_5_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram299_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_5_gram299_run32 : Option (Grid 11) := box17503_5_gram299_run32Rows.map Grid.ofRows
private theorem box17503_5_gram299_run32_eq : (box17503_5_gram299_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_5_gram299_run32 := by decide +kernel

private theorem box17503_5_gram299_run : box17503_5_gram298_left.bind (run row17503Orientation.signs 33 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a251873171a851a887a39183518384a1a3818031) = box17503_5_gram299_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a251873171a851a887a39183518384a1a3818031 box17503_5_gram299_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a2518731 box17503_5_gram299_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a1 box17503_5_gram299_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976292a19781a251725121a071a8a187 box17503_5_gram299_run24_eq (box17503_5_gram299_run32_eq))))

def box17503_5_gram299 : Tree 11 := .close 33 0x9276976292a19781a251725121a071a8a1875187a08792767285a9749183708387a175a174a182a1978174819381a251873171a851a887a39183518384a1a3818031
private theorem box17503_5_gram299_checked : box17503_5_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram298_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram299_run (by decide +kernel)

private def box17503_5_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram298_right.bind (run row17503Orientation.signs 8 0x75a1518375a853a851a887a3a083a38184318031))).map Grid.toRows)
private def box17503_5_gram300_run0 : Option (Grid 11) := box17503_5_gram300_run0Rows.map Grid.ofRows
private theorem box17503_5_gram300_run0_eq : (box17503_5_gram298_right.bind (run row17503Orientation.signs 8 0x75a1518375a853a851a887a3a083a38184318031)) = box17503_5_gram300_run0 := by decide +kernel

private def box17503_5_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram300_run0.bind (run row17503Orientation.signs 2 0x75a15183))).map Grid.toRows)
private def box17503_5_gram300_run8 : Option (Grid 11) := box17503_5_gram300_run8Rows.map Grid.ofRows
private theorem box17503_5_gram300_run8_eq : (box17503_5_gram300_run0.bind (run row17503Orientation.signs 2 0x75a15183)) = box17503_5_gram300_run8 := by decide +kernel

private theorem box17503_5_gram300_run : box17503_5_gram298_right.bind (run row17503Orientation.signs 10 0x75a1518375a853a851a887a3a083a38184318031) = box17503_5_gram300_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x75a1518375a853a851a887a3a083a38184318031 box17503_5_gram300_run0_eq (box17503_5_gram300_run8_eq)

private def box17503_5_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram300_run8 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram300_left : Option (Grid 11) := box17503_5_gram300_leftRows.map Grid.ofRows
private theorem box17503_5_gram300_left_eq : splitChild? row17503Orientation.signs box17503_5_gram300_run8 0 0 1 10 (56349978900044) false = box17503_5_gram300_left := by decide +kernel

private def box17503_5_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram300_run8 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram300_right : Option (Grid 11) := box17503_5_gram300_rightRows.map Grid.ofRows
private theorem box17503_5_gram300_right_eq : splitChild? row17503Orientation.signs box17503_5_gram300_run8 0 0 1 10 (56349978900044) true = box17503_5_gram300_right := by decide +kernel

private def box17503_5_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram300_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a17481a25171a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram301_run0 : Option (Grid 11) := box17503_5_gram301_run0Rows.map Grid.ofRows
private theorem box17503_5_gram301_run0_eq : (box17503_5_gram300_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a17481a25171a851a887a384a1a381a081)) = box17503_5_gram301_run0 := by decide +kernel

private def box17503_5_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram301_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a1))).map Grid.toRows)
private def box17503_5_gram301_run8 : Option (Grid 11) := box17503_5_gram301_run8Rows.map Grid.ofRows
private theorem box17503_5_gram301_run8_eq : (box17503_5_gram301_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a1)) = box17503_5_gram301_run8 := by decide +kernel

private def box17503_5_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram301_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a974a251))).map Grid.toRows)
private def box17503_5_gram301_run16 : Option (Grid 11) := box17503_5_gram301_run16Rows.map Grid.ofRows
private theorem box17503_5_gram301_run16_eq : (box17503_5_gram301_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a974a251)) = box17503_5_gram301_run16 := by decide +kernel

private theorem box17503_5_gram301_run : box17503_5_gram300_left.bind (run row17503Orientation.signs 21 0xa21021a99276a974a251725121a05187a08797a487a175a174a17481a25171a851a887a384a1a381a081) = box17503_5_gram301_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a974a251725121a05187a08797a487a175a174a17481a25171a851a887a384a1a381a081 box17503_5_gram301_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a974a251725121a05187a08797a487a175a174a1 box17503_5_gram301_run8_eq (box17503_5_gram301_run16_eq))

def box17503_5_gram301 : Tree 11 := .close 21 0xa21021a99276a974a251725121a05187a08797a487a175a174a17481a25171a851a887a384a1a381a081
private theorem box17503_5_gram301_checked : box17503_5_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram300_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram301_run (by decide +kernel)

private def box17503_5_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram300_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087938487a1438187a384a1a381a081a371))).map Grid.toRows)
private def box17503_5_gram302_run0 : Option (Grid 11) := box17503_5_gram302_run0Rows.map Grid.ofRows
private theorem box17503_5_gram302_run0_eq : (box17503_5_gram300_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087938487a1438187a384a1a381a081a371)) = box17503_5_gram302_run0 := by decide +kernel

private def box17503_5_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram302_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087))).map Grid.toRows)
private def box17503_5_gram302_run8 : Option (Grid 11) := box17503_5_gram302_run8Rows.map Grid.ofRows
private theorem box17503_5_gram302_run8_eq : (box17503_5_gram302_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087)) = box17503_5_gram302_run8 := by decide +kernel

private def box17503_5_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram302_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4))).map Grid.toRows)
private def box17503_5_gram302_run16 : Option (Grid 11) := box17503_5_gram302_run16Rows.map Grid.ofRows
private theorem box17503_5_gram302_run16_eq : (box17503_5_gram302_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4)) = box17503_5_gram302_run16 := by decide +kernel

private def box17503_5_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram302_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a974))).map Grid.toRows)
private def box17503_5_gram302_run24 : Option (Grid 11) := box17503_5_gram302_run24Rows.map Grid.ofRows
private theorem box17503_5_gram302_run24_eq : (box17503_5_gram302_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a9927697a4a974)) = box17503_5_gram302_run24 := by decide +kernel

private def box17503_5_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram302_run24.bind (run row17503Orientation.signs 3 0x976297a192a1))).map Grid.toRows)
private def box17503_5_gram302_run32 : Option (Grid 11) := box17503_5_gram302_run32Rows.map Grid.ofRows
private theorem box17503_5_gram302_run32_eq : (box17503_5_gram302_run24.bind (run row17503Orientation.signs 3 0x976297a192a1)) = box17503_5_gram302_run32 := by decide +kernel

private theorem box17503_5_gram302_run : box17503_5_gram300_right.bind (run row17503Orientation.signs 35 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087938487a1438187a384a1a381a081a371) = box17503_5_gram302_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087938487a1438187a384a1a381a081a371 box17503_5_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087 box17503_5_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4 box17503_5_gram302_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x976297a192a1a2517251a92121a021a9927697a4a974 box17503_5_gram302_run24_eq (box17503_5_gram302_run32_eq))))

def box17503_5_gram302 : Tree 11 := .close 35 0x976297a192a1a2517251a92121a021a9927697a4a97475a174a1a251725121a0518797a471a4918375a174a17481a25151a85187a087938487a1438187a384a1a381a081a371
private theorem box17503_5_gram302_checked : box17503_5_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram300_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram302_run (by decide +kernel)

def box17503_5_gram300 : Tree 11 := .split 10 0x75a1518375a853a851a887a3a083a38184318031 1 10 (56349978900044) box17503_5_gram301 box17503_5_gram302
private theorem box17503_5_gram300_checked : box17503_5_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram298_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram300_run box17503_5_gram300_left_eq box17503_5_gram300_right_eq box17503_5_gram301_checked box17503_5_gram302_checked

def box17503_5_gram298 : Tree 11 := .split 2 0x53a8a381 1 8 (172069478299726) box17503_5_gram299 box17503_5_gram300
private theorem box17503_5_gram298_checked : box17503_5_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram297_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram298_run box17503_5_gram298_left_eq box17503_5_gram298_right_eq box17503_5_gram299_checked box17503_5_gram300_checked

private theorem box17503_5_gram303_run : box17503_5_gram297_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram297_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram297_right

private def box17503_5_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram297_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram303_left : Option (Grid 11) := box17503_5_gram303_leftRows.map Grid.ofRows
private theorem box17503_5_gram303_left_eq : splitChild? row17503Orientation.signs box17503_5_gram297_right 0 0 1 8 (172069478299726) false = box17503_5_gram303_left := by decide +kernel

private def box17503_5_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram297_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram303_right : Option (Grid 11) := box17503_5_gram303_rightRows.map Grid.ofRows
private theorem box17503_5_gram303_right_eq : splitChild? row17503Orientation.signs box17503_5_gram297_right 0 0 1 8 (172069478299726) true = box17503_5_gram303_right := by decide +kernel

private def box17503_5_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram303_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram304_run0 : Option (Grid 11) := box17503_5_gram304_run0Rows.map Grid.ofRows
private theorem box17503_5_gram304_run0_eq : (box17503_5_gram303_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram304_run0 := by decide +kernel

private theorem box17503_5_gram304_run : box17503_5_gram303_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram304_run0 :=
  box17503_5_gram304_run0_eq

def box17503_5_gram304 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram304_checked : box17503_5_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram303_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram304_run (by decide +kernel)

private def box17503_5_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram303_right.bind (run row17503Orientation.signs 8 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a174819381873175a871a887a39183a3818431))).map Grid.toRows)
private def box17503_5_gram305_run0 : Option (Grid 11) := box17503_5_gram305_run0Rows.map Grid.ofRows
private theorem box17503_5_gram305_run0_eq : (box17503_5_gram303_right.bind (run row17503Orientation.signs 8 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a174819381873175a871a887a39183a3818431)) = box17503_5_gram305_run0 := by decide +kernel

private def box17503_5_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram305_run0.bind (run row17503Orientation.signs 8 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a17481))).map Grid.toRows)
private def box17503_5_gram305_run8 : Option (Grid 11) := box17503_5_gram305_run8Rows.map Grid.ofRows
private theorem box17503_5_gram305_run8_eq : (box17503_5_gram305_run0.bind (run row17503Orientation.signs 8 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a17481)) = box17503_5_gram305_run8 := by decide +kernel

private def box17503_5_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram305_run8.bind (run row17503Orientation.signs 8 0x512021a991a85187508792769184a97475a184a174a19781a251725175a8))).map Grid.toRows)
private def box17503_5_gram305_run16 : Option (Grid 11) := box17503_5_gram305_run16Rows.map Grid.ofRows
private theorem box17503_5_gram305_run16_eq : (box17503_5_gram305_run8.bind (run row17503Orientation.signs 8 0x512021a991a85187508792769184a97475a184a174a19781a251725175a8)) = box17503_5_gram305_run16 := by decide +kernel

private def box17503_5_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram305_run16.bind (run row17503Orientation.signs 7 0x512021a991a85187508792769184))).map Grid.toRows)
private def box17503_5_gram305_run24 : Option (Grid 11) := box17503_5_gram305_run24Rows.map Grid.ofRows
private theorem box17503_5_gram305_run24_eq : (box17503_5_gram305_run16.bind (run row17503Orientation.signs 7 0x512021a991a85187508792769184)) = box17503_5_gram305_run24 := by decide +kernel

private theorem box17503_5_gram305_run : box17503_5_gram303_right.bind (run row17503Orientation.signs 31 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a174819381873175a871a887a39183a3818431) = box17503_5_gram305_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a174819381873175a871a887a39183a3818431 box17503_5_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a17481 box17503_5_gram305_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a991a85187508792769184a97475a184a174a19781a251725175a8 box17503_5_gram305_run16_eq (box17503_5_gram305_run24_eq)))

def box17503_5_gram305 : Tree 11 := .close 31 0x512021a991a85187508792769184a97475a184a174a19781a251725175a871a851a881a7a1875187918387a174819381873175a871a887a39183a3818431
private theorem box17503_5_gram305_checked : box17503_5_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram303_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram305_run (by decide +kernel)

def box17503_5_gram303 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram304 box17503_5_gram305
private theorem box17503_5_gram303_checked : box17503_5_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram297_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram303_run box17503_5_gram303_left_eq box17503_5_gram303_right_eq box17503_5_gram304_checked box17503_5_gram305_checked

def box17503_5_gram297 : Tree 11 := .split 0 0x0 8 10 (-69117883029707) box17503_5_gram298 box17503_5_gram303
private theorem box17503_5_gram297_checked : box17503_5_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram296_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram297_run box17503_5_gram297_left_eq box17503_5_gram297_right_eq box17503_5_gram298_checked box17503_5_gram303_checked

private def box17503_5_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram296_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_5_gram306_run0 : Option (Grid 11) := box17503_5_gram306_run0Rows.map Grid.ofRows
private theorem box17503_5_gram306_run0_eq : (box17503_5_gram296_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_5_gram306_run0 := by decide +kernel

private theorem box17503_5_gram306_run : box17503_5_gram296_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_5_gram306_run0 :=
  box17503_5_gram306_run0_eq

private def box17503_5_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram306_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram306_left : Option (Grid 11) := box17503_5_gram306_leftRows.map Grid.ofRows
private theorem box17503_5_gram306_left_eq : splitChild? row17503Orientation.signs box17503_5_gram306_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram306_left := by decide +kernel

private def box17503_5_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram306_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram306_right : Option (Grid 11) := box17503_5_gram306_rightRows.map Grid.ofRows
private theorem box17503_5_gram306_right_eq : splitChild? row17503Orientation.signs box17503_5_gram306_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram306_right := by decide +kernel

private theorem box17503_5_gram307_run : box17503_5_gram306_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram306_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram306_left

private def box17503_5_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram306_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram307_left : Option (Grid 11) := box17503_5_gram307_leftRows.map Grid.ofRows
private theorem box17503_5_gram307_left_eq : splitChild? row17503Orientation.signs box17503_5_gram306_left 0 0 1 8 (172069478299726) false = box17503_5_gram307_left := by decide +kernel

private def box17503_5_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram306_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram307_right : Option (Grid 11) := box17503_5_gram307_rightRows.map Grid.ofRows
private theorem box17503_5_gram307_right_eq : splitChild? row17503Orientation.signs box17503_5_gram306_left 0 0 1 8 (172069478299726) true = box17503_5_gram307_right := by decide +kernel

private def box17503_5_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram307_left.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031))).map Grid.toRows)
private def box17503_5_gram308_run0 : Option (Grid 11) := box17503_5_gram308_run0Rows.map Grid.ofRows
private theorem box17503_5_gram308_run0_eq : (box17503_5_gram307_left.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031)) = box17503_5_gram308_run0 := by decide +kernel

private def box17503_5_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram308_run0.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a8))).map Grid.toRows)
private def box17503_5_gram308_run8 : Option (Grid 11) := box17503_5_gram308_run8Rows.map Grid.ofRows
private theorem box17503_5_gram308_run8_eq : (box17503_5_gram308_run0.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a8)) = box17503_5_gram308_run8 := by decide +kernel

private def box17503_5_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram308_run8.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381))).map Grid.toRows)
private def box17503_5_gram308_run16 : Option (Grid 11) := box17503_5_gram308_run16Rows.map Grid.ofRows
private theorem box17503_5_gram308_run16_eq : (box17503_5_gram308_run8.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381)) = box17503_5_gram308_run16 := by decide +kernel

private def box17503_5_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram308_run16.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187))).map Grid.toRows)
private def box17503_5_gram308_run24 : Option (Grid 11) := box17503_5_gram308_run24Rows.map Grid.ofRows
private theorem box17503_5_gram308_run24_eq : (box17503_5_gram308_run16.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187)) = box17503_5_gram308_run24 := by decide +kernel

private def box17503_5_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram308_run24.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276))).map Grid.toRows)
private def box17503_5_gram308_run32 : Option (Grid 11) := box17503_5_gram308_run32Rows.map Grid.ofRows
private theorem box17503_5_gram308_run32_eq : (box17503_5_gram308_run24.bind (run row17503Orientation.signs 8 0xa09490a2905292a19041a92121a09276)) = box17503_5_gram308_run32 := by decide +kernel

private theorem box17503_5_gram308_run : box17503_5_gram307_left.bind (run row17503Orientation.signs 40 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031) = box17503_5_gram308_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031 box17503_5_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a8 box17503_5_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381 box17503_5_gram308_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187 box17503_5_gram308_run24_eq (box17503_5_gram308_run32_eq))))

def box17503_5_gram308 : Tree 11 := .close 40 0xa09490a2905292a19041a92121a09276a2857285a97475a140a1978182a05187a0875087a28571a4918387a174a19381745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031
private theorem box17503_5_gram308_checked : box17503_5_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram307_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram308_run (by decide +kernel)

private def box17503_5_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram307_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_5_gram309_run0 : Option (Grid 11) := box17503_5_gram309_run0Rows.map Grid.ofRows
private theorem box17503_5_gram309_run0_eq : (box17503_5_gram307_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_5_gram309_run0 := by decide +kernel

private theorem box17503_5_gram309_run : box17503_5_gram307_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_5_gram309_run0 :=
  box17503_5_gram309_run0_eq

private def box17503_5_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram309_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram309_left : Option (Grid 11) := box17503_5_gram309_leftRows.map Grid.ofRows
private theorem box17503_5_gram309_left_eq : splitChild? row17503Orientation.signs box17503_5_gram309_run0 0 0 1 10 (81885787159368) false = box17503_5_gram309_left := by decide +kernel

private def box17503_5_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram309_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram309_right : Option (Grid 11) := box17503_5_gram309_rightRows.map Grid.ofRows
private theorem box17503_5_gram309_right_eq : splitChild? row17503Orientation.signs box17503_5_gram309_run0 0 0 1 10 (81885787159368) true = box17503_5_gram309_right := by decide +kernel

private def box17503_5_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram309_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381))).map Grid.toRows)
private def box17503_5_gram310_run0 : Option (Grid 11) := box17503_5_gram310_run0Rows.map Grid.ofRows
private theorem box17503_5_gram310_run0_eq : (box17503_5_gram309_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381)) = box17503_5_gram310_run0 := by decide +kernel

private theorem box17503_5_gram310_run : box17503_5_gram309_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381) = box17503_5_gram310_run0 :=
  box17503_5_gram310_run0_eq

private def box17503_5_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram310_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram310_left : Option (Grid 11) := box17503_5_gram310_leftRows.map Grid.ofRows
private theorem box17503_5_gram310_left_eq : splitChild? row17503Orientation.signs box17503_5_gram310_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram310_left := by decide +kernel

private def box17503_5_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram310_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram310_right : Option (Grid 11) := box17503_5_gram310_rightRows.map Grid.ofRows
private theorem box17503_5_gram310_right_eq : splitChild? row17503Orientation.signs box17503_5_gram310_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram310_right := by decide +kernel

private def box17503_5_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram310_left.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8518375a1438175a853a8918484a1a081))).map Grid.toRows)
private def box17503_5_gram311_run0 : Option (Grid 11) := box17503_5_gram311_run0Rows.map Grid.ofRows
private theorem box17503_5_gram311_run0_eq : (box17503_5_gram310_left.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8518375a1438175a853a8918484a1a081)) = box17503_5_gram311_run0 := by decide +kernel

private def box17503_5_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram311_run0.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8))).map Grid.toRows)
private def box17503_5_gram311_run8 : Option (Grid 11) := box17503_5_gram311_run8Rows.map Grid.ofRows
private theorem box17503_5_gram311_run8_eq : (box17503_5_gram311_run0.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8)) = box17503_5_gram311_run8 := by decide +kernel

private def box17503_5_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram311_run8.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a1))).map Grid.toRows)
private def box17503_5_gram311_run16 : Option (Grid 11) := box17503_5_gram311_run16Rows.map Grid.ofRows
private theorem box17503_5_gram311_run16_eq : (box17503_5_gram311_run8.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a1)) = box17503_5_gram311_run16 := by decide +kernel

private def box17503_5_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram311_run16.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0))).map Grid.toRows)
private def box17503_5_gram311_run24 : Option (Grid 11) := box17503_5_gram311_run24Rows.map Grid.ofRows
private theorem box17503_5_gram311_run24_eq : (box17503_5_gram311_run16.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0)) = box17503_5_gram311_run24 := by decide +kernel

private def box17503_5_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram311_run24.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251))).map Grid.toRows)
private def box17503_5_gram311_run32 : Option (Grid 11) := box17503_5_gram311_run32Rows.map Grid.ofRows
private theorem box17503_5_gram311_run32_eq : (box17503_5_gram311_run24.bind (run row17503Orientation.signs 8 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251)) = box17503_5_gram311_run32 := by decide +kernel

private def box17503_5_gram311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram311_run32.bind (run row17503Orientation.signs 7 0x84934392934292a142a19381a941))).map Grid.toRows)
private def box17503_5_gram311_run40 : Option (Grid 11) := box17503_5_gram311_run40Rows.map Grid.ofRows
private theorem box17503_5_gram311_run40_eq : (box17503_5_gram311_run32.bind (run row17503Orientation.signs 7 0x84934392934292a142a19381a941)) = box17503_5_gram311_run40 := by decide +kernel

private theorem box17503_5_gram311_run : box17503_5_gram310_left.bind (run row17503Orientation.signs 47 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8518375a1438175a853a8918484a1a081) = box17503_5_gram311_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8518375a1438175a853a8918484a1a081 box17503_5_gram311_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8 box17503_5_gram311_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a1 box17503_5_gram311_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0 box17503_5_gram311_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251 box17503_5_gram311_run32_eq (box17503_5_gram311_run40_eq)))))

def box17503_5_gram311 : Tree 11 := .close 47 0x84934392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a285725182a021a0a285a97454a182a05187a08797a487a174a187a571a475a174a17451a25151a8518375a1438175a853a8918484a1a081
private theorem box17503_5_gram311_checked : box17503_5_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram310_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram311_run (by decide +kernel)

private def box17503_5_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram310_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram312_run0 : Option (Grid 11) := box17503_5_gram312_run0Rows.map Grid.ofRows
private theorem box17503_5_gram312_run0_eq : (box17503_5_gram310_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081)) = box17503_5_gram312_run0 := by decide +kernel

private def box17503_5_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram312_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451))).map Grid.toRows)
private def box17503_5_gram312_run8 : Option (Grid 11) := box17503_5_gram312_run8Rows.map Grid.ofRows
private theorem box17503_5_gram312_run8_eq : (box17503_5_gram312_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451)) = box17503_5_gram312_run8 := by decide +kernel

private def box17503_5_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram312_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a8))).map Grid.toRows)
private def box17503_5_gram312_run16 : Option (Grid 11) := box17503_5_gram312_run16Rows.map Grid.ofRows
private theorem box17503_5_gram312_run16_eq : (box17503_5_gram312_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a8)) = box17503_5_gram312_run16 := by decide +kernel

private def box17503_5_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram312_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276))).map Grid.toRows)
private def box17503_5_gram312_run24 : Option (Grid 11) := box17503_5_gram312_run24Rows.map Grid.ofRows
private theorem box17503_5_gram312_run24_eq : (box17503_5_gram312_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05120a21021a99276)) = box17503_5_gram312_run24 := by decide +kernel

private def box17503_5_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram312_run24.bind (run row17503Orientation.signs 3 0xa94292a142a1))).map Grid.toRows)
private def box17503_5_gram312_run32 : Option (Grid 11) := box17503_5_gram312_run32Rows.map Grid.ofRows
private theorem box17503_5_gram312_run32_eq : (box17503_5_gram312_run24.bind (run row17503Orientation.signs 3 0xa94292a142a1)) = box17503_5_gram312_run32 := by decide +kernel

private theorem box17503_5_gram312_run : box17503_5_gram310_right.bind (run row17503Orientation.signs 35 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081) = box17503_5_gram312_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081 box17503_5_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451 box17503_5_gram312_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a8 box17503_5_gram312_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a142a1a2514251a92121a05120a21021a99276 box17503_5_gram312_run24_eq (box17503_5_gram312_run32_eq))))

def box17503_5_gram312 : Tree 11 := .close 35 0xa94292a142a1a2514251a92121a05120a21021a99276a28597a4a97474a1725182a021a050a85187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081
private theorem box17503_5_gram312_checked : box17503_5_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram310_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram312_run (by decide +kernel)

def box17503_5_gram310 : Tree 11 := .split 4 0x54a151a8a083a381 8 10 (-81885787159369) box17503_5_gram311 box17503_5_gram312
private theorem box17503_5_gram310_checked : box17503_5_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram309_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram310_run box17503_5_gram310_left_eq box17503_5_gram310_right_eq box17503_5_gram311_checked box17503_5_gram312_checked

private def box17503_5_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram309_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_5_gram313_run0 : Option (Grid 11) := box17503_5_gram313_run0Rows.map Grid.ofRows
private theorem box17503_5_gram313_run0_eq : (box17503_5_gram309_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_5_gram313_run0 := by decide +kernel

private theorem box17503_5_gram313_run : box17503_5_gram309_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_5_gram313_run0 :=
  box17503_5_gram313_run0_eq

private def box17503_5_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram313_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram313_left : Option (Grid 11) := box17503_5_gram313_leftRows.map Grid.ofRows
private theorem box17503_5_gram313_left_eq : splitChild? row17503Orientation.signs box17503_5_gram313_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram313_left := by decide +kernel

private def box17503_5_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram313_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram313_right : Option (Grid 11) := box17503_5_gram313_rightRows.map Grid.ofRows
private theorem box17503_5_gram313_right_eq : splitChild? row17503Orientation.signs box17503_5_gram313_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram313_right := by decide +kernel

private def box17503_5_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram313_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381))).map Grid.toRows)
private def box17503_5_gram314_run0 : Option (Grid 11) := box17503_5_gram314_run0Rows.map Grid.ofRows
private theorem box17503_5_gram314_run0_eq : (box17503_5_gram313_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381)) = box17503_5_gram314_run0 := by decide +kernel

private theorem box17503_5_gram314_run : box17503_5_gram313_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381) = box17503_5_gram314_run0 :=
  box17503_5_gram314_run0_eq

private def box17503_5_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram314_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram314_left : Option (Grid 11) := box17503_5_gram314_leftRows.map Grid.ofRows
private theorem box17503_5_gram314_left_eq : splitChild? row17503Orientation.signs box17503_5_gram314_run0 0 0 1 8 (184433201313025) false = box17503_5_gram314_left := by decide +kernel

private def box17503_5_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram314_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram314_right : Option (Grid 11) := box17503_5_gram314_rightRows.map Grid.ofRows
private theorem box17503_5_gram314_right_eq : splitChild? row17503Orientation.signs box17503_5_gram314_run0 0 0 1 8 (184433201313025) true = box17503_5_gram314_right := by decide +kernel

private def box17503_5_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram314_left.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram315_run0 : Option (Grid 11) := box17503_5_gram315_run0Rows.map Grid.ofRows
private theorem box17503_5_gram315_run0_eq : (box17503_5_gram314_left.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a89384918487a384a1a3814381a0818031)) = box17503_5_gram315_run0 := by decide +kernel

private def box17503_5_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram315_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a8))).map Grid.toRows)
private def box17503_5_gram315_run8 : Option (Grid 11) := box17503_5_gram315_run8Rows.map Grid.ofRows
private theorem box17503_5_gram315_run8_eq : (box17503_5_gram315_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a8)) = box17503_5_gram315_run8 := by decide +kernel

private def box17503_5_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram315_run8.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a192a1a981))).map Grid.toRows)
private def box17503_5_gram315_run16 : Option (Grid 11) := box17503_5_gram315_run16Rows.map Grid.ofRows
private theorem box17503_5_gram315_run16_eq : (box17503_5_gram315_run8.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a192a1a981)) = box17503_5_gram315_run16 := by decide +kernel

private def box17503_5_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram315_run16.bind (run row17503Orientation.signs 3 0x512021a99276))).map Grid.toRows)
private def box17503_5_gram315_run24 : Option (Grid 11) := box17503_5_gram315_run24Rows.map Grid.ofRows
private theorem box17503_5_gram315_run24_eq : (box17503_5_gram315_run16.bind (run row17503Orientation.signs 3 0x512021a99276)) = box17503_5_gram315_run24 := by decide +kernel

private theorem box17503_5_gram315_run : box17503_5_gram314_left.bind (run row17503Orientation.signs 27 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a89384918487a384a1a3814381a0818031) = box17503_5_gram315_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a89384918487a384a1a3814381a0818031 box17503_5_gram315_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a8 box17503_5_gram315_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a99276a9859785954387a175a154a192a1a981 box17503_5_gram315_run16_eq (box17503_5_gram315_run24_eq)))

def box17503_5_gram315 : Tree 11 := .close 27 0x512021a99276a9859785954387a175a154a192a1a9814381a2517251215075a853a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_5_gram315_checked : box17503_5_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram314_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram315_run (by decide +kernel)

private def box17503_5_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram314_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram316_run0 : Option (Grid 11) := box17503_5_gram316_run0Rows.map Grid.ofRows
private theorem box17503_5_gram316_run0_eq : (box17503_5_gram314_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a850a89384918484a1a3814381a0818031)) = box17503_5_gram316_run0 := by decide +kernel

private def box17503_5_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram316_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a8))).map Grid.toRows)
private def box17503_5_gram316_run8 : Option (Grid 11) := box17503_5_gram316_run8Rows.map Grid.ofRows
private theorem box17503_5_gram316_run8_eq : (box17503_5_gram316_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a8)) = box17503_5_gram316_run8 := by decide +kernel

private def box17503_5_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram316_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a0a985954375a1))).map Grid.toRows)
private def box17503_5_gram316_run16 : Option (Grid 11) := box17503_5_gram316_run16Rows.map Grid.ofRows
private theorem box17503_5_gram316_run16_eq : (box17503_5_gram316_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a0a985954375a1)) = box17503_5_gram316_run16 := by decide +kernel

private def box17503_5_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram316_run16.bind (run row17503Orientation.signs 3 0x927697a474a1))).map Grid.toRows)
private def box17503_5_gram316_run24 : Option (Grid 11) := box17503_5_gram316_run24Rows.map Grid.ofRows
private theorem box17503_5_gram316_run24_eq : (box17503_5_gram316_run16.bind (run row17503Orientation.signs 3 0x927697a474a1)) = box17503_5_gram316_run24 := by decide +kernel

private theorem box17503_5_gram316_run : box17503_5_gram314_right.bind (run row17503Orientation.signs 27 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a850a89384918484a1a3814381a0818031) = box17503_5_gram316_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a850a89384918484a1a3814381a0818031 box17503_5_gram316_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a8 box17503_5_gram316_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a474a192a1a2517251a94121a0a985954375a1 box17503_5_gram316_run16_eq (box17503_5_gram316_run24_eq)))

def box17503_5_gram316 : Tree 11 := .close 27 0x927697a474a192a1a2517251a94121a0a985954375a154a17451a251215075a853a891a851a850a89384918484a1a3814381a0818031
private theorem box17503_5_gram316_checked : box17503_5_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram314_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram316_run (by decide +kernel)

def box17503_5_gram314 : Tree 11 := .split 5 0x54a151a8a08384a1a381 1 8 (184433201313025) box17503_5_gram315 box17503_5_gram316
private theorem box17503_5_gram314_checked : box17503_5_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram313_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram314_run box17503_5_gram314_left_eq box17503_5_gram314_right_eq box17503_5_gram315_checked box17503_5_gram316_checked

private def box17503_5_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram313_right.bind (run row17503Orientation.signs 8 0x64a7a087927697a4708387a174a17451725187a575a154a1a25151a884a1))).map Grid.toRows)
private def box17503_5_gram317_run0 : Option (Grid 11) := box17503_5_gram317_run0Rows.map Grid.ofRows
private theorem box17503_5_gram317_run0_eq : (box17503_5_gram313_right.bind (run row17503Orientation.signs 8 0x64a7a087927697a4708387a174a17451725187a575a154a1a25151a884a1)) = box17503_5_gram317_run0 := by decide +kernel

private def box17503_5_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram317_run0.bind (run row17503Orientation.signs 7 0x64a7a087927697a4708387a174a1))).map Grid.toRows)
private def box17503_5_gram317_run8 : Option (Grid 11) := box17503_5_gram317_run8Rows.map Grid.ofRows
private theorem box17503_5_gram317_run8_eq : (box17503_5_gram317_run0.bind (run row17503Orientation.signs 7 0x64a7a087927697a4708387a174a1)) = box17503_5_gram317_run8 := by decide +kernel

private theorem box17503_5_gram317_run : box17503_5_gram313_right.bind (run row17503Orientation.signs 15 0x64a7a087927697a4708387a174a17451725187a575a154a1a25151a884a1) = box17503_5_gram317_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x64a7a087927697a4708387a174a17451725187a575a154a1a25151a884a1 box17503_5_gram317_run0_eq (box17503_5_gram317_run8_eq)

private def box17503_5_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram317_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram317_left : Option (Grid 11) := box17503_5_gram317_leftRows.map Grid.ofRows
private theorem box17503_5_gram317_left_eq : splitChild? row17503Orientation.signs box17503_5_gram317_run8 0 0 1 8 (184433201313025) false = box17503_5_gram317_left := by decide +kernel

private def box17503_5_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram317_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram317_right : Option (Grid 11) := box17503_5_gram317_rightRows.map Grid.ofRows
private theorem box17503_5_gram317_right_eq : splitChild? row17503Orientation.signs box17503_5_gram317_run8 0 0 1 8 (184433201313025) true = box17503_5_gram317_right := by decide +kernel

private def box17503_5_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram317_left.bind (run row17503Orientation.signs 8 0x80949062605240816571903151a850a8a087619493849184918387a184a14381a0818031))).map Grid.toRows)
private def box17503_5_gram318_run0 : Option (Grid 11) := box17503_5_gram318_run0Rows.map Grid.ofRows
private theorem box17503_5_gram318_run0_eq : (box17503_5_gram317_left.bind (run row17503Orientation.signs 8 0x80949062605240816571903151a850a8a087619493849184918387a184a14381a0818031)) = box17503_5_gram318_run0 := by decide +kernel

private def box17503_5_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram318_run0.bind (run row17503Orientation.signs 8 0x80949062605240816571903151a850a8a0876194))).map Grid.toRows)
private def box17503_5_gram318_run8 : Option (Grid 11) := box17503_5_gram318_run8Rows.map Grid.ofRows
private theorem box17503_5_gram318_run8_eq : (box17503_5_gram318_run0.bind (run row17503Orientation.signs 8 0x80949062605240816571903151a850a8a0876194)) = box17503_5_gram318_run8 := by decide +kernel

private def box17503_5_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram318_run8.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_5_gram318_run16 : Option (Grid 11) := box17503_5_gram318_run16Rows.map Grid.ofRows
private theorem box17503_5_gram318_run16_eq : (box17503_5_gram318_run8.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_5_gram318_run16 := by decide +kernel

private theorem box17503_5_gram318_run : box17503_5_gram317_left.bind (run row17503Orientation.signs 18 0x80949062605240816571903151a850a8a087619493849184918387a184a14381a0818031) = box17503_5_gram318_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x80949062605240816571903151a850a8a087619493849184918387a184a14381a0818031 box17503_5_gram318_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x80949062605240816571903151a850a8a0876194 box17503_5_gram318_run8_eq (box17503_5_gram318_run16_eq))

def box17503_5_gram318 : Tree 11 := .close 18 0x80949062605240816571903151a850a8a087619493849184918387a184a14381a0818031
private theorem box17503_5_gram318_checked : box17503_5_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram317_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram318_run (by decide +kernel)

private def box17503_5_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram317_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a891a851a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_5_gram319_run0 : Option (Grid 11) := box17503_5_gram319_run0Rows.map Grid.ofRows
private theorem box17503_5_gram319_run0_eq : (box17503_5_gram317_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a891a851a89384918484a14381a0818031)) = box17503_5_gram319_run0 := by decide +kernel

private def box17503_5_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram319_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a8))).map Grid.toRows)
private def box17503_5_gram319_run8 : Option (Grid 11) := box17503_5_gram319_run8Rows.map Grid.ofRows
private theorem box17503_5_gram319_run8_eq : (box17503_5_gram319_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a8)) = box17503_5_gram319_run8 := by decide +kernel

private def box17503_5_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram319_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a1))).map Grid.toRows)
private def box17503_5_gram319_run16 : Option (Grid 11) := box17503_5_gram319_run16Rows.map Grid.ofRows
private theorem box17503_5_gram319_run16_eq : (box17503_5_gram319_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a1)) = box17503_5_gram319_run16 := by decide +kernel

private def box17503_5_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram319_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_5_gram319_run24 : Option (Grid 11) := box17503_5_gram319_run24Rows.map Grid.ofRows
private theorem box17503_5_gram319_run24_eq : (box17503_5_gram319_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_5_gram319_run24 := by decide +kernel

private theorem box17503_5_gram319_run : box17503_5_gram317_right.bind (run row17503Orientation.signs 26 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a891a851a89384918484a14381a0818031) = box17503_5_gram319_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a891a851a89384918484a14381a0818031 box17503_5_gram319_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a8 box17503_5_gram319_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28592859543976297a154a1 box17503_5_gram319_run16_eq (box17503_5_gram319_run24_eq)))

def box17503_5_gram319 : Tree 11 := .close 26 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a053a891a851a89384918484a14381a0818031
private theorem box17503_5_gram319_checked : box17503_5_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram317_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram319_run (by decide +kernel)

def box17503_5_gram317 : Tree 11 := .split 15 0x64a7a087927697a4708387a174a17451725187a575a154a1a25151a884a1 1 8 (184433201313025) box17503_5_gram318 box17503_5_gram319
private theorem box17503_5_gram317_checked : box17503_5_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram313_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram317_run box17503_5_gram317_left_eq box17503_5_gram317_right_eq box17503_5_gram318_checked box17503_5_gram319_checked

def box17503_5_gram313 : Tree 11 := .split 1 0x51a4 8 10 (-81885787159369) box17503_5_gram314 box17503_5_gram317
private theorem box17503_5_gram313_checked : box17503_5_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram309_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram313_run box17503_5_gram313_left_eq box17503_5_gram313_right_eq box17503_5_gram314_checked box17503_5_gram317_checked

def box17503_5_gram309 : Tree 11 := .split 2 0x84318031 1 10 (81885787159368) box17503_5_gram310 box17503_5_gram313
private theorem box17503_5_gram309_checked : box17503_5_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram307_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram309_run box17503_5_gram309_left_eq box17503_5_gram309_right_eq box17503_5_gram310_checked box17503_5_gram313_checked

def box17503_5_gram307 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram308 box17503_5_gram309
private theorem box17503_5_gram307_checked : box17503_5_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram306_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram307_run box17503_5_gram307_left_eq box17503_5_gram307_right_eq box17503_5_gram308_checked box17503_5_gram309_checked

private theorem box17503_5_gram320_run : box17503_5_gram306_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram306_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram306_right

private def box17503_5_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram306_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram320_left : Option (Grid 11) := box17503_5_gram320_leftRows.map Grid.ofRows
private theorem box17503_5_gram320_left_eq : splitChild? row17503Orientation.signs box17503_5_gram306_right 0 0 1 8 (172069478299726) false = box17503_5_gram320_left := by decide +kernel

private def box17503_5_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram306_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram320_right : Option (Grid 11) := box17503_5_gram320_rightRows.map Grid.ofRows
private theorem box17503_5_gram320_right_eq : splitChild? row17503Orientation.signs box17503_5_gram306_right 0 0 1 8 (172069478299726) true = box17503_5_gram320_right := by decide +kernel

private def box17503_5_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram320_left.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a8918487a39183a08384a1a381938143818031))).map Grid.toRows)
private def box17503_5_gram321_run0 : Option (Grid 11) := box17503_5_gram321_run0Rows.map Grid.ofRows
private theorem box17503_5_gram321_run0_eq : (box17503_5_gram320_left.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a8918487a39183a08384a1a381938143818031)) = box17503_5_gram321_run0 := by decide +kernel

private def box17503_5_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram321_run0.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a89184))).map Grid.toRows)
private def box17503_5_gram321_run8 : Option (Grid 11) := box17503_5_gram321_run8Rows.map Grid.ofRows
private theorem box17503_5_gram321_run8_eq : (box17503_5_gram321_run0.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a89184)) = box17503_5_gram321_run8 := by decide +kernel

private def box17503_5_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram321_run8.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187))).map Grid.toRows)
private def box17503_5_gram321_run16 : Option (Grid 11) := box17503_5_gram321_run16Rows.map Grid.ofRows
private theorem box17503_5_gram321_run16_eq : (box17503_5_gram321_run8.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187)) = box17503_5_gram321_run16 := by decide +kernel

private def box17503_5_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram321_run16.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481))).map Grid.toRows)
private def box17503_5_gram321_run24 : Option (Grid 11) := box17503_5_gram321_run24Rows.map Grid.ofRows
private theorem box17503_5_gram321_run24_eq : (box17503_5_gram321_run16.bind (run row17503Orientation.signs 8 0x312021a992769184a97474a197817481)) = box17503_5_gram321_run24 := by decide +kernel

private theorem box17503_5_gram321_run : box17503_5_gram320_left.bind (run row17503Orientation.signs 32 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a8918487a39183a08384a1a381938143818031) = box17503_5_gram321_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a8918487a39183a08384a1a381938143818031 box17503_5_gram321_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a89184 box17503_5_gram321_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187 box17503_5_gram321_run16_eq (box17503_5_gram321_run24_eq)))

def box17503_5_gram321 : Tree 11 := .close 32 0x312021a992769184a97474a197817481a251725184a075a871a851a8a1875187a08787a1a0814081403175a871a8918487a39183a08384a1a381938143818031
private theorem box17503_5_gram321_checked : box17503_5_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram320_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram321_run (by decide +kernel)

private def box17503_5_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram320_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_5_gram322_run0 : Option (Grid 11) := box17503_5_gram322_run0Rows.map Grid.ofRows
private theorem box17503_5_gram322_run0_eq : (box17503_5_gram320_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_5_gram322_run0 := by decide +kernel

private theorem box17503_5_gram322_run : box17503_5_gram320_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_5_gram322_run0 :=
  box17503_5_gram322_run0_eq

private def box17503_5_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram322_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram322_left : Option (Grid 11) := box17503_5_gram322_leftRows.map Grid.ofRows
private theorem box17503_5_gram322_left_eq : splitChild? row17503Orientation.signs box17503_5_gram322_run0 0 0 1 10 (81885787159368) false = box17503_5_gram322_left := by decide +kernel

private def box17503_5_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram322_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram322_right : Option (Grid 11) := box17503_5_gram322_rightRows.map Grid.ofRows
private theorem box17503_5_gram322_right_eq : splitChild? row17503Orientation.signs box17503_5_gram322_run0 0 0 1 10 (81885787159368) true = box17503_5_gram322_right := by decide +kernel

private def box17503_5_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram322_left.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1938175a8918487a3918384a1a381a081))).map Grid.toRows)
private def box17503_5_gram323_run0 : Option (Grid 11) := box17503_5_gram323_run0Rows.map Grid.ofRows
private theorem box17503_5_gram323_run0_eq : (box17503_5_gram322_left.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1938175a8918487a3918384a1a381a081)) = box17503_5_gram323_run0 := by decide +kernel

private def box17503_5_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram323_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1))).map Grid.toRows)
private def box17503_5_gram323_run8 : Option (Grid 11) := box17503_5_gram323_run8Rows.map Grid.ofRows
private theorem box17503_5_gram323_run8_eq : (box17503_5_gram323_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1)) = box17503_5_gram323_run8 := by decide +kernel

private def box17503_5_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram323_run8.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a19781))).map Grid.toRows)
private def box17503_5_gram323_run16 : Option (Grid 11) := box17503_5_gram323_run16Rows.map Grid.ofRows
private theorem box17503_5_gram323_run16_eq : (box17503_5_gram323_run8.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a19781)) = box17503_5_gram323_run16 := by decide +kernel

private def box17503_5_gram323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram323_run16.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a251))).map Grid.toRows)
private def box17503_5_gram323_run24 : Option (Grid 11) := box17503_5_gram323_run24Rows.map Grid.ofRows
private theorem box17503_5_gram323_run24_eq : (box17503_5_gram323_run16.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97497a175a1a251)) = box17503_5_gram323_run24 := by decide +kernel

private def box17503_5_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram323_run24.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_5_gram323_run32 : Option (Grid 11) := box17503_5_gram323_run32Rows.map Grid.ofRows
private theorem box17503_5_gram323_run32_eq : (box17503_5_gram323_run24.bind (run row17503Orientation.signs 1 0xa210)) = box17503_5_gram323_run32 := by decide +kernel

private theorem box17503_5_gram323_run : box17503_5_gram322_left.bind (run row17503Orientation.signs 33 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1938175a8918487a3918384a1a381a081) = box17503_5_gram323_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1938175a8918487a3918384a1a381a081 box17503_5_gram323_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1 box17503_5_gram323_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a19781 box17503_5_gram323_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927672859184a97497a175a1a251 box17503_5_gram323_run24_eq (box17503_5_gram323_run32_eq))))

def box17503_5_gram323 : Tree 11 := .close 33 0xa21021a9927672859184a97497a175a1a25182a021a084a75187a97475a174a197817481a25171a851a85187a087918387a1938175a8918487a3918384a1a381a081
private theorem box17503_5_gram323_checked : box17503_5_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram322_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram323_run (by decide +kernel)

private def box17503_5_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram322_right.bind (run row17503Orientation.signs 5 0x918354a151a851a4a371))).map Grid.toRows)
private def box17503_5_gram324_run0 : Option (Grid 11) := box17503_5_gram324_run0Rows.map Grid.ofRows
private theorem box17503_5_gram324_run0_eq : (box17503_5_gram322_right.bind (run row17503Orientation.signs 5 0x918354a151a851a4a371)) = box17503_5_gram324_run0 := by decide +kernel

private theorem box17503_5_gram324_run : box17503_5_gram322_right.bind (run row17503Orientation.signs 5 0x918354a151a851a4a371) = box17503_5_gram324_run0 :=
  box17503_5_gram324_run0_eq

private def box17503_5_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram324_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram324_left : Option (Grid 11) := box17503_5_gram324_leftRows.map Grid.ofRows
private theorem box17503_5_gram324_left_eq : splitChild? row17503Orientation.signs box17503_5_gram324_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram324_left := by decide +kernel

private def box17503_5_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram324_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram324_right : Option (Grid 11) := box17503_5_gram324_rightRows.map Grid.ofRows
private theorem box17503_5_gram324_right_eq : splitChild? row17503Orientation.signs box17503_5_gram324_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram324_right := by decide +kernel

private def box17503_5_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram324_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram325_run0 : Option (Grid 11) := box17503_5_gram325_run0Rows.map Grid.ofRows
private theorem box17503_5_gram325_run0_eq : (box17503_5_gram324_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081)) = box17503_5_gram325_run0 := by decide +kernel

private def box17503_5_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram325_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451))).map Grid.toRows)
private def box17503_5_gram325_run8 : Option (Grid 11) := box17503_5_gram325_run8Rows.map Grid.ofRows
private theorem box17503_5_gram325_run8_eq : (box17503_5_gram325_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451)) = box17503_5_gram325_run8 := by decide +kernel

private def box17503_5_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram325_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a0))).map Grid.toRows)
private def box17503_5_gram325_run16 : Option (Grid 11) := box17503_5_gram325_run16Rows.map Grid.ofRows
private theorem box17503_5_gram325_run16_eq : (box17503_5_gram325_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a0)) = box17503_5_gram325_run16 := by decide +kernel

private def box17503_5_gram325_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram325_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a0))).map Grid.toRows)
private def box17503_5_gram325_run24 : Option (Grid 11) := box17503_5_gram325_run24Rows.map Grid.ofRows
private theorem box17503_5_gram325_run24_eq : (box17503_5_gram325_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a0)) = box17503_5_gram325_run24 := by decide +kernel

private def box17503_5_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram325_run24.bind (run row17503Orientation.signs 6 0x976297a192a17251a941a921))).map Grid.toRows)
private def box17503_5_gram325_run32 : Option (Grid 11) := box17503_5_gram325_run32Rows.map Grid.ofRows
private theorem box17503_5_gram325_run32_eq : (box17503_5_gram325_run24.bind (run row17503Orientation.signs 6 0x976297a192a17251a941a921)) = box17503_5_gram325_run32 := by decide +kernel

private theorem box17503_5_gram325_run : box17503_5_gram324_left.bind (run row17503Orientation.signs 38 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081) = box17503_5_gram325_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081 box17503_5_gram325_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451 box17503_5_gram325_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a0 box17503_5_gram325_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a0 box17503_5_gram325_run24_eq (box17503_5_gram325_run32_eq))))

def box17503_5_gram325 : Tree 11 := .close 38 0x976297a192a17251a941a92121a021a99276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081
private theorem box17503_5_gram325_checked : box17503_5_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram324_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram325_run (by decide +kernel)

private def box17503_5_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram324_right.bind (run row17503Orientation.signs 8 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram326_run0 : Option (Grid 11) := box17503_5_gram326_run0Rows.map Grid.ofRows
private theorem box17503_5_gram326_run0_eq : (box17503_5_gram324_right.bind (run row17503Orientation.signs 8 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451a25175a851a8918487a384a1a381a081)) = box17503_5_gram326_run0 := by decide +kernel

private def box17503_5_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram326_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451))).map Grid.toRows)
private def box17503_5_gram326_run8 : Option (Grid 11) := box17503_5_gram326_run8Rows.map Grid.ofRows
private theorem box17503_5_gram326_run8_eq : (box17503_5_gram326_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451)) = box17503_5_gram326_run8 := by decide +kernel

private def box17503_5_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram326_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28572859184a97474a1978182a071a8))).map Grid.toRows)
private def box17503_5_gram326_run16 : Option (Grid 11) := box17503_5_gram326_run16Rows.map Grid.ofRows
private theorem box17503_5_gram326_run16_eq : (box17503_5_gram326_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28572859184a97474a1978182a071a8)) = box17503_5_gram326_run16 := by decide +kernel

private def box17503_5_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram326_run16.bind (run row17503Orientation.signs 3 0x512021a99276))).map Grid.toRows)
private def box17503_5_gram326_run24 : Option (Grid 11) := box17503_5_gram326_run24Rows.map Grid.ofRows
private theorem box17503_5_gram326_run24_eq : (box17503_5_gram326_run16.bind (run row17503Orientation.signs 3 0x512021a99276)) = box17503_5_gram326_run24 := by decide +kernel

private theorem box17503_5_gram326_run : box17503_5_gram324_right.bind (run row17503Orientation.signs 27 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451a25175a851a8918487a384a1a381a081) = box17503_5_gram326_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451a25175a851a8918487a384a1a381a081 box17503_5_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451 box17503_5_gram326_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a99276a28572859184a97474a1978182a071a8 box17503_5_gram326_run16_eq (box17503_5_gram326_run24_eq)))

def box17503_5_gram326 : Tree 11 := .close 27 0x512021a99276a28572859184a97474a1978182a071a850a884a7a087918387a175a193817451a25175a851a8918487a384a1a381a081
private theorem box17503_5_gram326_checked : box17503_5_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram324_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram326_run (by decide +kernel)

def box17503_5_gram324 : Tree 11 := .split 5 0x918354a151a851a4a371 8 10 (-56349978900045) box17503_5_gram325 box17503_5_gram326
private theorem box17503_5_gram324_checked : box17503_5_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram322_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram324_run box17503_5_gram324_left_eq box17503_5_gram324_right_eq box17503_5_gram325_checked box17503_5_gram326_checked

def box17503_5_gram322 : Tree 11 := .split 4 0xa083a38184318031 1 10 (81885787159368) box17503_5_gram323 box17503_5_gram324
private theorem box17503_5_gram322_checked : box17503_5_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram320_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram322_run box17503_5_gram322_left_eq box17503_5_gram322_right_eq box17503_5_gram323_checked box17503_5_gram324_checked

def box17503_5_gram320 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram321 box17503_5_gram322
private theorem box17503_5_gram320_checked : box17503_5_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram306_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram320_run box17503_5_gram320_left_eq box17503_5_gram320_right_eq box17503_5_gram321_checked box17503_5_gram322_checked

def box17503_5_gram306 : Tree 11 := .split 2 0x51a4a371 8 10 (-69117883029707) box17503_5_gram307 box17503_5_gram320
private theorem box17503_5_gram306_checked : box17503_5_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram296_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram306_run box17503_5_gram306_left_eq box17503_5_gram306_right_eq box17503_5_gram307_checked box17503_5_gram320_checked

def box17503_5_gram296 : Tree 11 := .split 1 0x8431 1 10 (69117883029706) box17503_5_gram297 box17503_5_gram306
private theorem box17503_5_gram296_checked : box17503_5_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram284_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram296_run box17503_5_gram296_left_eq box17503_5_gram296_right_eq box17503_5_gram297_checked box17503_5_gram306_checked

def box17503_5_gram284 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram285 box17503_5_gram296
private theorem box17503_5_gram284_checked : box17503_5_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram283_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram284_run box17503_5_gram284_left_eq box17503_5_gram284_right_eq box17503_5_gram285_checked box17503_5_gram296_checked

private theorem box17503_5_gram327_run : box17503_5_gram283_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram283_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram283_right

private def box17503_5_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram283_right 0 0 1 8 (147342032273129) false).map Grid.toRows)
private def box17503_5_gram327_left : Option (Grid 11) := box17503_5_gram327_leftRows.map Grid.ofRows
private theorem box17503_5_gram327_left_eq : splitChild? row17503Orientation.signs box17503_5_gram283_right 0 0 1 8 (147342032273129) false = box17503_5_gram327_left := by decide +kernel

private def box17503_5_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram283_right 0 0 1 8 (147342032273129) true).map Grid.toRows)
private def box17503_5_gram327_right : Option (Grid 11) := box17503_5_gram327_rightRows.map Grid.ofRows
private theorem box17503_5_gram327_right_eq : splitChild? row17503Orientation.signs box17503_5_gram283_right 0 0 1 8 (147342032273129) true = box17503_5_gram327_right := by decide +kernel

private def box17503_5_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram327_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram328_run0 : Option (Grid 11) := box17503_5_gram328_run0Rows.map Grid.ofRows
private theorem box17503_5_gram328_run0_eq : (box17503_5_gram327_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram328_run0 := by decide +kernel

private theorem box17503_5_gram328_run : box17503_5_gram327_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram328_run0 :=
  box17503_5_gram328_run0_eq

def box17503_5_gram328 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram328_checked : box17503_5_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram327_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram328_run (by decide +kernel)

private theorem box17503_5_gram329_run : box17503_5_gram327_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram327_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram327_right

private def box17503_5_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram327_right 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram329_left : Option (Grid 11) := box17503_5_gram329_leftRows.map Grid.ofRows
private theorem box17503_5_gram329_left_eq : splitChild? row17503Orientation.signs box17503_5_gram327_right 0 0 1 10 (69117883029706) false = box17503_5_gram329_left := by decide +kernel

private def box17503_5_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram327_right 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram329_right : Option (Grid 11) := box17503_5_gram329_rightRows.map Grid.ofRows
private theorem box17503_5_gram329_right_eq : splitChild? row17503Orientation.signs box17503_5_gram327_right 0 0 1 10 (69117883029706) true = box17503_5_gram329_right := by decide +kernel

private def box17503_5_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram329_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram330_run0 : Option (Grid 11) := box17503_5_gram330_run0Rows.map Grid.ofRows
private theorem box17503_5_gram330_run0_eq : (box17503_5_gram329_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram330_run0 := by decide +kernel

private theorem box17503_5_gram330_run : box17503_5_gram329_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram330_run0 :=
  box17503_5_gram330_run0_eq

def box17503_5_gram330 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram330_checked : box17503_5_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram329_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram330_run (by decide +kernel)

private theorem box17503_5_gram331_run : box17503_5_gram329_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram329_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram329_right

private def box17503_5_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram329_right 0 0 8 10 (-18046266511060) false).map Grid.toRows)
private def box17503_5_gram331_left : Option (Grid 11) := box17503_5_gram331_leftRows.map Grid.ofRows
private theorem box17503_5_gram331_left_eq : splitChild? row17503Orientation.signs box17503_5_gram329_right 0 0 8 10 (-18046266511060) false = box17503_5_gram331_left := by decide +kernel

private def box17503_5_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram329_right 0 0 8 10 (-18046266511060) true).map Grid.toRows)
private def box17503_5_gram331_right : Option (Grid 11) := box17503_5_gram331_rightRows.map Grid.ofRows
private theorem box17503_5_gram331_right_eq : splitChild? row17503Orientation.signs box17503_5_gram329_right 0 0 8 10 (-18046266511060) true = box17503_5_gram331_right := by decide +kernel

private theorem box17503_5_gram332_run : box17503_5_gram331_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram331_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram331_left

private def box17503_5_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram331_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram332_left : Option (Grid 11) := box17503_5_gram332_leftRows.map Grid.ofRows
private theorem box17503_5_gram332_left_eq : splitChild? row17503Orientation.signs box17503_5_gram331_left 0 0 1 8 (172069478299726) false = box17503_5_gram332_left := by decide +kernel

private def box17503_5_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram331_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram332_right : Option (Grid 11) := box17503_5_gram332_rightRows.map Grid.ofRows
private theorem box17503_5_gram332_right_eq : splitChild? row17503Orientation.signs box17503_5_gram331_left 0 0 1 8 (172069478299726) true = box17503_5_gram332_right := by decide +kernel

private def box17503_5_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram332_left.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031))).map Grid.toRows)
private def box17503_5_gram333_run0 : Option (Grid 11) := box17503_5_gram333_run0Rows.map Grid.ofRows
private theorem box17503_5_gram333_run0_eq : (box17503_5_gram332_left.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031)) = box17503_5_gram333_run0 := by decide +kernel

private theorem box17503_5_gram333_run : box17503_5_gram332_left.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031) = box17503_5_gram333_run0 :=
  box17503_5_gram333_run0_eq

def box17503_5_gram333 : Tree 11 := .close 5 0x807387a187a3a3818031
private theorem box17503_5_gram333_checked : box17503_5_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram332_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram333_run (by decide +kernel)

private def box17503_5_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram332_right.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a871a851a8a387918487a384a1a3818431))).map Grid.toRows)
private def box17503_5_gram334_run0 : Option (Grid 11) := box17503_5_gram334_run0Rows.map Grid.ofRows
private theorem box17503_5_gram334_run0_eq : (box17503_5_gram332_right.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a871a851a8a387918487a384a1a3818431)) = box17503_5_gram334_run0 := by decide +kernel

private def box17503_5_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram334_run0.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a8))).map Grid.toRows)
private def box17503_5_gram334_run8 : Option (Grid 11) := box17503_5_gram334_run8Rows.map Grid.ofRows
private theorem box17503_5_gram334_run8_eq : (box17503_5_gram334_run0.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a8)) = box17503_5_gram334_run8 := by decide +kernel

private def box17503_5_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram334_run8.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a08791837083))).map Grid.toRows)
private def box17503_5_gram334_run16 : Option (Grid 11) := box17503_5_gram334_run16Rows.map Grid.ofRows
private theorem box17503_5_gram334_run16_eq : (box17503_5_gram334_run8.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a08791837083)) = box17503_5_gram334_run16 := by decide +kernel

private def box17503_5_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram334_run16.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371))).map Grid.toRows)
private def box17503_5_gram334_run24 : Option (Grid 11) := box17503_5_gram334_run24Rows.map Grid.ofRows
private theorem box17503_5_gram334_run24_eq : (box17503_5_gram334_run16.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371)) = box17503_5_gram334_run24 := by decide +kernel

private def box17503_5_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram334_run24.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a8))).map Grid.toRows)
private def box17503_5_gram334_run32 : Option (Grid 11) := box17503_5_gram334_run32Rows.map Grid.ofRows
private theorem box17503_5_gram334_run32_eq : (box17503_5_gram334_run24.bind (run row17503Orientation.signs 8 0xa21021a99276728575a1a25182a021a097a8)) = box17503_5_gram334_run32 := by decide +kernel

private def box17503_5_gram334_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram334_run32.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_5_gram334_run40 : Option (Grid 11) := box17503_5_gram334_run40Rows.map Grid.ofRows
private theorem box17503_5_gram334_run40_eq : (box17503_5_gram334_run32.bind (run row17503Orientation.signs 1 0xa210)) = box17503_5_gram334_run40 := by decide +kernel

private theorem box17503_5_gram334_run : box17503_5_gram332_right.bind (run row17503Orientation.signs 41 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a871a851a8a387918487a384a1a3818431) = box17503_5_gram334_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a871a851a8a387918487a384a1a3818431 box17503_5_gram334_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a8 box17503_5_gram334_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a08791837083 box17503_5_gram334_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371 box17503_5_gram334_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276728575a1a25182a021a097a8 box17503_5_gram334_run32_eq (box17503_5_gram334_run40_eq)))))

def box17503_5_gram334 : Tree 11 := .close 41 0xa21021a99276728575a1a25182a021a097a85187a974a08375a174a197817481a371a25171a851a8a1875187a0879183708387a175a1938187a39183518375a853a871a851a8a387918487a384a1a3818431
private theorem box17503_5_gram334_checked : box17503_5_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram332_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram334_run (by decide +kernel)

def box17503_5_gram332 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram333 box17503_5_gram334
private theorem box17503_5_gram332_checked : box17503_5_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram331_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram332_run box17503_5_gram332_left_eq box17503_5_gram332_right_eq box17503_5_gram333_checked box17503_5_gram334_checked

private def box17503_5_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram331_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram335_run0 : Option (Grid 11) := box17503_5_gram335_run0Rows.map Grid.ofRows
private theorem box17503_5_gram335_run0_eq : (box17503_5_gram331_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram335_run0 := by decide +kernel

private theorem box17503_5_gram335_run : box17503_5_gram331_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram335_run0 :=
  box17503_5_gram335_run0_eq

def box17503_5_gram335 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram335_checked : box17503_5_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram331_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram335_run (by decide +kernel)

def box17503_5_gram331 : Tree 11 := .split 0 0x0 8 10 (-18046266511060) box17503_5_gram332 box17503_5_gram335
private theorem box17503_5_gram331_checked : box17503_5_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram329_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram331_run box17503_5_gram331_left_eq box17503_5_gram331_right_eq box17503_5_gram332_checked box17503_5_gram335_checked

def box17503_5_gram329 : Tree 11 := .split 0 0x0 1 10 (69117883029706) box17503_5_gram330 box17503_5_gram331
private theorem box17503_5_gram329_checked : box17503_5_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram327_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram329_run box17503_5_gram329_left_eq box17503_5_gram329_right_eq box17503_5_gram330_checked box17503_5_gram331_checked

def box17503_5_gram327 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram328 box17503_5_gram329
private theorem box17503_5_gram327_checked : box17503_5_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram283_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram327_run box17503_5_gram327_left_eq box17503_5_gram327_right_eq box17503_5_gram328_checked box17503_5_gram329_checked

def box17503_5_gram283 : Tree 11 := .split 0 0x0 8 10 (-43582074770383) box17503_5_gram284 box17503_5_gram327
private theorem box17503_5_gram283_checked : box17503_5_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram273_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram283_run box17503_5_gram283_left_eq box17503_5_gram283_right_eq box17503_5_gram284_checked box17503_5_gram327_checked

def box17503_5_gram273 : Tree 11 := .split 0 0x0 1 10 (43582074770383) box17503_5_gram274 box17503_5_gram283
private theorem box17503_5_gram273_checked : box17503_5_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram269_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram273_run box17503_5_gram273_left_eq box17503_5_gram273_right_eq box17503_5_gram274_checked box17503_5_gram283_checked

def box17503_5_gram269 : Tree 11 := .split 0 0x0 1 8 (97887140219935) box17503_5_gram270 box17503_5_gram273
theorem box17503_5_gram269_checked : box17503_5_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram269_run box17503_5_gram269_left_eq box17503_5_gram269_right_eq box17503_5_gram270_checked box17503_5_gram273_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
