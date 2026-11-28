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
private def box17503_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram91_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_6_gram135_run0 : Option (Grid 11) := box17503_6_gram135_run0Rows.map Grid.ofRows
private theorem box17503_6_gram135_run0_eq : (box17503_6_gram91_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram135_run0 := by decide +kernel

private theorem box17503_6_gram135_run : box17503_6_gram91_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram135_run0 :=
  box17503_6_gram135_run0_eq

private def box17503_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram135_run0 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram135_left : Option (Grid 11) := box17503_6_gram135_leftRows.map Grid.ofRows
private theorem box17503_6_gram135_left_eq : splitChild? row17503Orientation.signs box17503_6_gram135_run0 0 0 1 10 (70029626330934) false = box17503_6_gram135_left := by decide +kernel

private def box17503_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram135_run0 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram135_right : Option (Grid 11) := box17503_6_gram135_rightRows.map Grid.ofRows
private theorem box17503_6_gram135_right_eq : splitChild? row17503Orientation.signs box17503_6_gram135_run0 0 0 1 10 (70029626330934) true = box17503_6_gram135_right := by decide +kernel

private def box17503_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram135_left.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_6_gram136_run0 : Option (Grid 11) := box17503_6_gram136_run0Rows.map Grid.ofRows
private theorem box17503_6_gram136_run0_eq : (box17503_6_gram135_left.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_6_gram136_run0 := by decide +kernel

private theorem box17503_6_gram136_run : box17503_6_gram135_left.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_6_gram136_run0 :=
  box17503_6_gram136_run0_eq

private def box17503_6_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram136_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram136_left : Option (Grid 11) := box17503_6_gram136_leftRows.map Grid.ofRows
private theorem box17503_6_gram136_left_eq : splitChild? row17503Orientation.signs box17503_6_gram136_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram136_left := by decide +kernel

private def box17503_6_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram136_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram136_right : Option (Grid 11) := box17503_6_gram136_rightRows.map Grid.ofRows
private theorem box17503_6_gram136_right_eq : splitChild? row17503Orientation.signs box17503_6_gram136_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram136_right := by decide +kernel

private def box17503_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram136_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_6_gram137_run0 : Option (Grid 11) := box17503_6_gram137_run0Rows.map Grid.ofRows
private theorem box17503_6_gram137_run0_eq : (box17503_6_gram136_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_6_gram137_run0 := by decide +kernel

private theorem box17503_6_gram137_run : box17503_6_gram136_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_6_gram137_run0 :=
  box17503_6_gram137_run0_eq

private def box17503_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram137_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram137_left : Option (Grid 11) := box17503_6_gram137_leftRows.map Grid.ofRows
private theorem box17503_6_gram137_left_eq : splitChild? row17503Orientation.signs box17503_6_gram137_run0 0 0 1 8 (172583114980650) false = box17503_6_gram137_left := by decide +kernel

private def box17503_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram137_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram137_right : Option (Grid 11) := box17503_6_gram137_rightRows.map Grid.ofRows
private theorem box17503_6_gram137_right_eq : splitChild? row17503Orientation.signs box17503_6_gram137_run0 0 0 1 8 (172583114980650) true = box17503_6_gram137_right := by decide +kernel

private def box17503_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram137_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a98090a14381a041403184a14381a0818031))).map Grid.toRows)
private def box17503_6_gram138_run0 : Option (Grid 11) := box17503_6_gram138_run0Rows.map Grid.ofRows
private theorem box17503_6_gram138_run0_eq : (box17503_6_gram137_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a98090a14381a041403184a14381a0818031)) = box17503_6_gram138_run0 := by decide +kernel

private def box17503_6_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram138_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a980))).map Grid.toRows)
private def box17503_6_gram138_run8 : Option (Grid 11) := box17503_6_gram138_run8Rows.map Grid.ofRows
private theorem box17503_6_gram138_run8_eq : (box17503_6_gram138_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a980)) = box17503_6_gram138_run8 := by decide +kernel

private def box17503_6_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram138_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1))).map Grid.toRows)
private def box17503_6_gram138_run16 : Option (Grid 11) := box17503_6_gram138_run16Rows.map Grid.ofRows
private theorem box17503_6_gram138_run16_eq : (box17503_6_gram138_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1)) = box17503_6_gram138_run16 := by decide +kernel

private def box17503_6_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram138_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285))).map Grid.toRows)
private def box17503_6_gram138_run24 : Option (Grid 11) := box17503_6_gram138_run24Rows.map Grid.ofRows
private theorem box17503_6_gram138_run24_eq : (box17503_6_gram138_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a285)) = box17503_6_gram138_run24 := by decide +kernel

private theorem box17503_6_gram138_run : box17503_6_gram137_left.bind (run row17503Orientation.signs 32 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a98090a14381a041403184a14381a0818031) = box17503_6_gram138_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a98090a14381a041403184a14381a0818031 box17503_6_gram138_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a980 box17503_6_gram138_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1 box17503_6_gram138_run16_eq (box17503_6_gram138_run24_eq)))

def box17503_6_gram138 : Tree 11 := .close 32 0x21a77296a28592a18231218082a5a285a271729682a592a1a271729697a192a1a9803210908121a090a1a0414031a98090a14381a041403184a14381a0818031
private theorem box17503_6_gram138_checked : box17503_6_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram137_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram138_run (by decide +kernel)

private def box17503_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram137_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_6_gram139_run0 : Option (Grid 11) := box17503_6_gram139_run0Rows.map Grid.ofRows
private theorem box17503_6_gram139_run0_eq : (box17503_6_gram137_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_6_gram139_run0 := by decide +kernel

private theorem box17503_6_gram139_run : box17503_6_gram137_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_6_gram139_run0 :=
  box17503_6_gram139_run0_eq

def box17503_6_gram139 : Tree 11 := .close 2 0xa0848431
private theorem box17503_6_gram139_checked : box17503_6_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram137_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram139_run (by decide +kernel)

def box17503_6_gram137 : Tree 11 := .split 3 0xa94191a884a1 1 8 (172583114980650) box17503_6_gram138 box17503_6_gram139
private theorem box17503_6_gram137_checked : box17503_6_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram136_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram137_run box17503_6_gram137_left_eq box17503_6_gram137_right_eq box17503_6_gram138_checked box17503_6_gram139_checked

private theorem box17503_6_gram140_run : box17503_6_gram136_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram136_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram136_right

private def box17503_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram136_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram140_left : Option (Grid 11) := box17503_6_gram140_leftRows.map Grid.ofRows
private theorem box17503_6_gram140_left_eq : splitChild? row17503Orientation.signs box17503_6_gram136_right 0 0 1 8 (172583114980650) false = box17503_6_gram140_left := by decide +kernel

private def box17503_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram136_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram140_right : Option (Grid 11) := box17503_6_gram140_rightRows.map Grid.ofRows
private theorem box17503_6_gram140_right_eq : splitChild? row17503Orientation.signs box17503_6_gram136_right 0 0 1 8 (172583114980650) true = box17503_6_gram140_right := by decide +kernel

private def box17503_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram140_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram141_run0 : Option (Grid 11) := box17503_6_gram141_run0Rows.map Grid.ofRows
private theorem box17503_6_gram141_run0_eq : (box17503_6_gram140_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram141_run0 := by decide +kernel

private theorem box17503_6_gram141_run : box17503_6_gram140_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram141_run0 :=
  box17503_6_gram141_run0_eq

private def box17503_6_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram141_run0 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram141_left : Option (Grid 11) := box17503_6_gram141_leftRows.map Grid.ofRows
private theorem box17503_6_gram141_left_eq : splitChild? row17503Orientation.signs box17503_6_gram141_run0 0 0 1 10 (57309910024795) false = box17503_6_gram141_left := by decide +kernel

private def box17503_6_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram141_run0 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram141_right : Option (Grid 11) := box17503_6_gram141_rightRows.map Grid.ofRows
private theorem box17503_6_gram141_right_eq : splitChild? row17503Orientation.signs box17503_6_gram141_run0 0 0 1 10 (57309910024795) true = box17503_6_gram141_right := by decide +kernel

private def box17503_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram141_left.bind (run row17503Orientation.signs 7 0xa0414031908393814381918484a1))).map Grid.toRows)
private def box17503_6_gram142_run0 : Option (Grid 11) := box17503_6_gram142_run0Rows.map Grid.ofRows
private theorem box17503_6_gram142_run0_eq : (box17503_6_gram141_left.bind (run row17503Orientation.signs 7 0xa0414031908393814381918484a1)) = box17503_6_gram142_run0 := by decide +kernel

private theorem box17503_6_gram142_run : box17503_6_gram141_left.bind (run row17503Orientation.signs 7 0xa0414031908393814381918484a1) = box17503_6_gram142_run0 :=
  box17503_6_gram142_run0_eq

private def box17503_6_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram142_run0 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram142_left : Option (Grid 11) := box17503_6_gram142_leftRows.map Grid.ofRows
private theorem box17503_6_gram142_left_eq : splitChild? row17503Orientation.signs box17503_6_gram142_run0 0 0 8 10 (-159067640473905) false = box17503_6_gram142_left := by decide +kernel

private def box17503_6_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram142_run0 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram142_right : Option (Grid 11) := box17503_6_gram142_rightRows.map Grid.ofRows
private theorem box17503_6_gram142_right_eq : splitChild? row17503Orientation.signs box17503_6_gram142_run0 0 0 8 10 (-159067640473905) true = box17503_6_gram142_right := by decide +kernel

private def box17503_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram142_left.bind (run row17503Orientation.signs 8 0x90a1a98072a190a121a0a980512050a890a1a0414031a98090a14381918484a1a981a081))).map Grid.toRows)
private def box17503_6_gram143_run0 : Option (Grid 11) := box17503_6_gram143_run0Rows.map Grid.ofRows
private theorem box17503_6_gram143_run0_eq : (box17503_6_gram142_left.bind (run row17503Orientation.signs 8 0x90a1a98072a190a121a0a980512050a890a1a0414031a98090a14381918484a1a981a081)) = box17503_6_gram143_run0 := by decide +kernel

private def box17503_6_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram143_run0.bind (run row17503Orientation.signs 8 0x90a1a98072a190a121a0a980512050a890a1a041))).map Grid.toRows)
private def box17503_6_gram143_run8 : Option (Grid 11) := box17503_6_gram143_run8Rows.map Grid.ofRows
private theorem box17503_6_gram143_run8_eq : (box17503_6_gram143_run0.bind (run row17503Orientation.signs 8 0x90a1a98072a190a121a0a980512050a890a1a041)) = box17503_6_gram143_run8 := by decide +kernel

private def box17503_6_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram143_run8.bind (run row17503Orientation.signs 2 0x90a1a980))).map Grid.toRows)
private def box17503_6_gram143_run16 : Option (Grid 11) := box17503_6_gram143_run16Rows.map Grid.ofRows
private theorem box17503_6_gram143_run16_eq : (box17503_6_gram143_run8.bind (run row17503Orientation.signs 2 0x90a1a980)) = box17503_6_gram143_run16 := by decide +kernel

private theorem box17503_6_gram143_run : box17503_6_gram142_left.bind (run row17503Orientation.signs 18 0x90a1a98072a190a121a0a980512050a890a1a0414031a98090a14381918484a1a981a081) = box17503_6_gram143_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a1a98072a190a121a0a980512050a890a1a0414031a98090a14381918484a1a981a081 box17503_6_gram143_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a1a98072a190a121a0a980512050a890a1a041 box17503_6_gram143_run8_eq (box17503_6_gram143_run16_eq))

private def box17503_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram143_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram143_left : Option (Grid 11) := box17503_6_gram143_leftRows.map Grid.ofRows
private theorem box17503_6_gram143_left_eq : splitChild? row17503Orientation.signs box17503_6_gram143_run16 0 0 1 8 (160261277774816) false = box17503_6_gram143_left := by decide +kernel

private def box17503_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram143_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram143_right : Option (Grid 11) := box17503_6_gram143_rightRows.map Grid.ofRows
private theorem box17503_6_gram143_right_eq : splitChild? row17503Orientation.signs box17503_6_gram143_run16 0 0 1 8 (160261277774816) true = box17503_6_gram143_right := by decide +kernel

private def box17503_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram143_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a872969276918497a184a192a1a08190818031a980))).map Grid.toRows)
private def box17503_6_gram144_run0 : Option (Grid 11) := box17503_6_gram144_run0Rows.map Grid.ofRows
private theorem box17503_6_gram144_run0_eq : (box17503_6_gram143_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a872969276918497a184a192a1a08190818031a980)) = box17503_6_gram144_run0 := by decide +kernel

private def box17503_6_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram144_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a872969276))).map Grid.toRows)
private def box17503_6_gram144_run8 : Option (Grid 11) := box17503_6_gram144_run8Rows.map Grid.ofRows
private theorem box17503_6_gram144_run8_eq : (box17503_6_gram144_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a872969276)) = box17503_6_gram144_run8 := by decide +kernel

private def box17503_6_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram144_run8.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_6_gram144_run16 : Option (Grid 11) := box17503_6_gram144_run16Rows.map Grid.ofRows
private theorem box17503_6_gram144_run16_eq : (box17503_6_gram144_run8.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_6_gram144_run16 := by decide +kernel

private theorem box17503_6_gram144_run : box17503_6_gram143_left.bind (run row17503Orientation.signs 18 0x976297a192a172a1a25121a0a98051a872969276918497a184a192a1a08190818031a980) = box17503_6_gram144_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x976297a192a172a1a25121a0a98051a872969276918497a184a192a1a08190818031a980 box17503_6_gram144_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a172a1a25121a0a98051a872969276 box17503_6_gram144_run8_eq (box17503_6_gram144_run16_eq))

def box17503_6_gram144 : Tree 11 := .close 18 0x976297a192a172a1a25121a0a98051a872969276918497a184a192a1a08190818031a980
private theorem box17503_6_gram144_checked : box17503_6_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram143_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram144_run (by decide +kernel)

private def box17503_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram143_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a0818031))).map Grid.toRows)
private def box17503_6_gram145_run0 : Option (Grid 11) := box17503_6_gram145_run0Rows.map Grid.ofRows
private theorem box17503_6_gram145_run0_eq : (box17503_6_gram143_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a0818031)) = box17503_6_gram145_run0 := by decide +kernel

private def box17503_6_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram145_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_6_gram145_run8 : Option (Grid 11) := box17503_6_gram145_run8Rows.map Grid.ofRows
private theorem box17503_6_gram145_run8_eq : (box17503_6_gram145_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_6_gram145_run8 := by decide +kernel

private theorem box17503_6_gram145_run : box17503_6_gram143_right.bind (run row17503Orientation.signs 11 0x927697a192a172a1a25121a0512051a850a8a0818031) = box17503_6_gram145_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0512051a850a8a0818031 box17503_6_gram145_run0_eq (box17503_6_gram145_run8_eq)

def box17503_6_gram145 : Tree 11 := .close 11 0x927697a192a172a1a25121a0512051a850a8a0818031
private theorem box17503_6_gram145_checked : box17503_6_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram143_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram145_run (by decide +kernel)

def box17503_6_gram143 : Tree 11 := .split 18 0x90a1a98072a190a121a0a980512050a890a1a0414031a98090a14381918484a1a981a081 1 8 (160261277774816) box17503_6_gram144 box17503_6_gram145
private theorem box17503_6_gram143_checked : box17503_6_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram142_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram143_run box17503_6_gram143_left_eq box17503_6_gram143_right_eq box17503_6_gram144_checked box17503_6_gram145_checked

private def box17503_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram142_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a0321021a9927672a1a25151a897a1a941512050a8a081))).map Grid.toRows)
private def box17503_6_gram146_run0 : Option (Grid 11) := box17503_6_gram146_run0Rows.map Grid.ofRows
private theorem box17503_6_gram146_run0_eq : (box17503_6_gram142_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a0321021a9927672a1a25151a897a1a941512050a8a081)) = box17503_6_gram146_run0 := by decide +kernel

private def box17503_6_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram146_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a0321021a99276))).map Grid.toRows)
private def box17503_6_gram146_run8 : Option (Grid 11) := box17503_6_gram146_run8Rows.map Grid.ofRows
private theorem box17503_6_gram146_run8_eq : (box17503_6_gram146_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a0321021a99276)) = box17503_6_gram146_run8 := by decide +kernel

private def box17503_6_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram146_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_6_gram146_run16 : Option (Grid 11) := box17503_6_gram146_run16Rows.map Grid.ofRows
private theorem box17503_6_gram146_run16_eq : (box17503_6_gram146_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_6_gram146_run16 := by decide +kernel

private theorem box17503_6_gram146_run : box17503_6_gram142_right.bind (run row17503Orientation.signs 18 0x21a77296a28592a1a251823121a0321021a9927672a1a25151a897a1a941512050a8a081) = box17503_6_gram146_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a1a251823121a0321021a9927672a1a25151a897a1a941512050a8a081 box17503_6_gram146_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a1a251823121a0321021a99276 box17503_6_gram146_run8_eq (box17503_6_gram146_run16_eq))

def box17503_6_gram146 : Tree 11 := .close 18 0x21a77296a28592a1a251823121a0321021a9927672a1a25151a897a1a941512050a8a081
private theorem box17503_6_gram146_checked : box17503_6_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram142_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram146_run (by decide +kernel)

def box17503_6_gram142 : Tree 11 := .split 7 0xa0414031908393814381918484a1 8 10 (-159067640473905) box17503_6_gram143 box17503_6_gram146
private theorem box17503_6_gram142_checked : box17503_6_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram141_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram142_run box17503_6_gram142_left_eq box17503_6_gram142_right_eq box17503_6_gram143_checked box17503_6_gram146_checked

private def box17503_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram141_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_6_gram147_run0 : Option (Grid 11) := box17503_6_gram147_run0Rows.map Grid.ofRows
private theorem box17503_6_gram147_run0_eq : (box17503_6_gram141_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_6_gram147_run0 := by decide +kernel

private theorem box17503_6_gram147_run : box17503_6_gram141_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_6_gram147_run0 :=
  box17503_6_gram147_run0_eq

private def box17503_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram147_run0 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram147_left : Option (Grid 11) := box17503_6_gram147_leftRows.map Grid.ofRows
private theorem box17503_6_gram147_left_eq : splitChild? row17503Orientation.signs box17503_6_gram147_run0 0 0 8 10 (-159067640473905) false = box17503_6_gram147_left := by decide +kernel

private def box17503_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram147_run0 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram147_right : Option (Grid 11) := box17503_6_gram147_rightRows.map Grid.ofRows
private theorem box17503_6_gram147_right_eq : splitChild? row17503Orientation.signs box17503_6_gram147_run0 0 0 8 10 (-159067640473905) true = box17503_6_gram147_right := by decide +kernel

private def box17503_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram147_left.bind (run row17503Orientation.signs 7 0x90a1a04140314381a94191a884a1))).map Grid.toRows)
private def box17503_6_gram148_run0 : Option (Grid 11) := box17503_6_gram148_run0Rows.map Grid.ofRows
private theorem box17503_6_gram148_run0_eq : (box17503_6_gram147_left.bind (run row17503Orientation.signs 7 0x90a1a04140314381a94191a884a1)) = box17503_6_gram148_run0 := by decide +kernel

private theorem box17503_6_gram148_run : box17503_6_gram147_left.bind (run row17503Orientation.signs 7 0x90a1a04140314381a94191a884a1) = box17503_6_gram148_run0 :=
  box17503_6_gram148_run0_eq

private def box17503_6_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram148_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram148_left : Option (Grid 11) := box17503_6_gram148_leftRows.map Grid.ofRows
private theorem box17503_6_gram148_left_eq : splitChild? row17503Orientation.signs box17503_6_gram148_run0 0 0 1 8 (160261277774816) false = box17503_6_gram148_left := by decide +kernel

private def box17503_6_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram148_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram148_right : Option (Grid 11) := box17503_6_gram148_rightRows.map Grid.ofRows
private theorem box17503_6_gram148_right_eq : splitChild? row17503Orientation.signs box17503_6_gram148_run0 0 0 1 8 (160261277774816) true = box17503_6_gram148_right := by decide +kernel

private def box17503_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram148_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_6_gram149_run0 : Option (Grid 11) := box17503_6_gram149_run0Rows.map Grid.ofRows
private theorem box17503_6_gram149_run0_eq : (box17503_6_gram148_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a8a08190818031)) = box17503_6_gram149_run0 := by decide +kernel

private def box17503_6_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram149_run0.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a251))).map Grid.toRows)
private def box17503_6_gram149_run8 : Option (Grid 11) := box17503_6_gram149_run8Rows.map Grid.ofRows
private theorem box17503_6_gram149_run8_eq : (box17503_6_gram149_run0.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a251)) = box17503_6_gram149_run8 := by decide +kernel

private theorem box17503_6_gram149_run : box17503_6_gram148_left.bind (run row17503Orientation.signs 13 0x21a7729697a192a1a25121a0a980512051a850a8a08190818031) = box17503_6_gram149_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a7729697a192a1a25121a0a980512051a850a8a08190818031 box17503_6_gram149_run0_eq (box17503_6_gram149_run8_eq)

def box17503_6_gram149 : Tree 11 := .close 13 0x21a7729697a192a1a25121a0a980512051a850a8a08190818031
private theorem box17503_6_gram149_checked : box17503_6_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram148_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram149_run (by decide +kernel)

private def box17503_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram148_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_6_gram150_run0 : Option (Grid 11) := box17503_6_gram150_run0Rows.map Grid.ofRows
private theorem box17503_6_gram150_run0_eq : (box17503_6_gram148_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8a08190818031)) = box17503_6_gram150_run0 := by decide +kernel

private def box17503_6_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram150_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_6_gram150_run8 : Option (Grid 11) := box17503_6_gram150_run8Rows.map Grid.ofRows
private theorem box17503_6_gram150_run8_eq : (box17503_6_gram150_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_6_gram150_run8 := by decide +kernel

private theorem box17503_6_gram150_run : box17503_6_gram148_right.bind (run row17503Orientation.signs 13 0x927697a192a172a1a25121a0a980512051a850a8a08190818031) = box17503_6_gram150_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a25121a0a980512051a850a8a08190818031 box17503_6_gram150_run0_eq (box17503_6_gram150_run8_eq)

def box17503_6_gram150 : Tree 11 := .close 13 0x927697a192a172a1a25121a0a980512051a850a8a08190818031
private theorem box17503_6_gram150_checked : box17503_6_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram148_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram150_run (by decide +kernel)

def box17503_6_gram148 : Tree 11 := .split 7 0x90a1a04140314381a94191a884a1 1 8 (160261277774816) box17503_6_gram149 box17503_6_gram150
private theorem box17503_6_gram148_checked : box17503_6_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram147_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram148_run box17503_6_gram148_left_eq box17503_6_gram148_right_eq box17503_6_gram149_checked box17503_6_gram150_checked

private def box17503_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram147_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031908393814381918484a1))).map Grid.toRows)
private def box17503_6_gram151_run0 : Option (Grid 11) := box17503_6_gram151_run0Rows.map Grid.ofRows
private theorem box17503_6_gram151_run0_eq : (box17503_6_gram147_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031908393814381918484a1)) = box17503_6_gram151_run0 := by decide +kernel

private def box17503_6_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram151_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_6_gram151_run8 : Option (Grid 11) := box17503_6_gram151_run8Rows.map Grid.ofRows
private theorem box17503_6_gram151_run8_eq : (box17503_6_gram151_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_6_gram151_run8 := by decide +kernel

private theorem box17503_6_gram151_run : box17503_6_gram147_right.bind (run row17503Orientation.signs 9 0x512050a8a0414031908393814381918484a1) = box17503_6_gram151_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512050a8a0414031908393814381918484a1 box17503_6_gram151_run0_eq (box17503_6_gram151_run8_eq)

private def box17503_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram151_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram151_left : Option (Grid 11) := box17503_6_gram151_leftRows.map Grid.ofRows
private theorem box17503_6_gram151_left_eq : splitChild? row17503Orientation.signs box17503_6_gram151_run8 0 0 1 8 (160261277774816) false = box17503_6_gram151_left := by decide +kernel

private def box17503_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram151_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram151_right : Option (Grid 11) := box17503_6_gram151_rightRows.map Grid.ofRows
private theorem box17503_6_gram151_right_eq : splitChild? row17503Orientation.signs box17503_6_gram151_run8 0 0 1 8 (160261277774816) true = box17503_6_gram151_right := by decide +kernel

private def box17503_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram151_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram152_run0 : Option (Grid 11) := box17503_6_gram152_run0Rows.map Grid.ofRows
private theorem box17503_6_gram152_run0_eq : (box17503_6_gram151_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a981a0818031)) = box17503_6_gram152_run0 := by decide +kernel

private def box17503_6_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram152_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_6_gram152_run8 : Option (Grid 11) := box17503_6_gram152_run8Rows.map Grid.ofRows
private theorem box17503_6_gram152_run8_eq : (box17503_6_gram152_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_6_gram152_run8 := by decide +kernel

private theorem box17503_6_gram152_run : box17503_6_gram151_left.bind (run row17503Orientation.signs 12 0x927697a192a172a1a25121a0a98051a890a1a981a0818031) = box17503_6_gram152_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a25121a0a98051a890a1a981a0818031 box17503_6_gram152_run0_eq (box17503_6_gram152_run8_eq)

def box17503_6_gram152 : Tree 11 := .close 12 0x927697a192a172a1a25121a0a98051a890a1a981a0818031
private theorem box17503_6_gram152_checked : box17503_6_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram151_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram152_run (by decide +kernel)

private def box17503_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram151_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8908484a190a140a1a981a08184318031))).map Grid.toRows)
private def box17503_6_gram153_run0 : Option (Grid 11) := box17503_6_gram153_run0Rows.map Grid.ofRows
private theorem box17503_6_gram153_run0_eq : (box17503_6_gram151_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8908484a190a140a1a981a08184318031)) = box17503_6_gram153_run0 := by decide +kernel

private def box17503_6_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram153_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8))).map Grid.toRows)
private def box17503_6_gram153_run8 : Option (Grid 11) := box17503_6_gram153_run8Rows.map Grid.ofRows
private theorem box17503_6_gram153_run8_eq : (box17503_6_gram153_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8)) = box17503_6_gram153_run8 := by decide +kernel

private def box17503_6_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram153_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28597a192a1))).map Grid.toRows)
private def box17503_6_gram153_run16 : Option (Grid 11) := box17503_6_gram153_run16Rows.map Grid.ofRows
private theorem box17503_6_gram153_run16_eq : (box17503_6_gram153_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28597a192a1)) = box17503_6_gram153_run16 := by decide +kernel

private theorem box17503_6_gram153_run : box17503_6_gram151_right.bind (run row17503Orientation.signs 23 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8908484a190a140a1a981a08184318031) = box17503_6_gram153_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8908484a190a140a1a981a08184318031 box17503_6_gram153_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8 box17503_6_gram153_run8_eq (box17503_6_gram153_run16_eq))

def box17503_6_gram153 : Tree 11 := .close 23 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8908484a190a140a1a981a08184318031
private theorem box17503_6_gram153_checked : box17503_6_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram151_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram153_run (by decide +kernel)

def box17503_6_gram151 : Tree 11 := .split 9 0x512050a8a0414031908393814381918484a1 1 8 (160261277774816) box17503_6_gram152 box17503_6_gram153
private theorem box17503_6_gram151_checked : box17503_6_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram147_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram151_run box17503_6_gram151_left_eq box17503_6_gram151_right_eq box17503_6_gram152_checked box17503_6_gram153_checked

def box17503_6_gram147 : Tree 11 := .split 1 0xa081 8 10 (-159067640473905) box17503_6_gram148 box17503_6_gram151
private theorem box17503_6_gram147_checked : box17503_6_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram141_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram147_run box17503_6_gram147_left_eq box17503_6_gram147_right_eq box17503_6_gram148_checked box17503_6_gram151_checked

def box17503_6_gram141 : Tree 11 := .split 1 0x8031 1 10 (57309910024795) box17503_6_gram142 box17503_6_gram147
private theorem box17503_6_gram141_checked : box17503_6_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram140_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram141_run box17503_6_gram141_left_eq box17503_6_gram141_right_eq box17503_6_gram142_checked box17503_6_gram147_checked

private def box17503_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram140_right.bind (run row17503Orientation.signs 8 0x321021a0a0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_6_gram154_run0 : Option (Grid 11) := box17503_6_gram154_run0Rows.map Grid.ofRows
private theorem box17503_6_gram154_run0_eq : (box17503_6_gram140_right.bind (run row17503Orientation.signs 8 0x321021a0a0414031438191a884a1a08184318031)) = box17503_6_gram154_run0 := by decide +kernel

private def box17503_6_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram154_run0.bind (run row17503Orientation.signs 2 0x321021a0))).map Grid.toRows)
private def box17503_6_gram154_run8 : Option (Grid 11) := box17503_6_gram154_run8Rows.map Grid.ofRows
private theorem box17503_6_gram154_run8_eq : (box17503_6_gram154_run0.bind (run row17503Orientation.signs 2 0x321021a0)) = box17503_6_gram154_run8 := by decide +kernel

private theorem box17503_6_gram154_run : box17503_6_gram140_right.bind (run row17503Orientation.signs 10 0x321021a0a0414031438191a884a1a08184318031) = box17503_6_gram154_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x321021a0a0414031438191a884a1a08184318031 box17503_6_gram154_run0_eq (box17503_6_gram154_run8_eq)

private def box17503_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram154_run8 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram154_left : Option (Grid 11) := box17503_6_gram154_leftRows.map Grid.ofRows
private theorem box17503_6_gram154_left_eq : splitChild? row17503Orientation.signs box17503_6_gram154_run8 0 0 1 10 (57309910024795) false = box17503_6_gram154_left := by decide +kernel

private def box17503_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram154_run8 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram154_right : Option (Grid 11) := box17503_6_gram154_rightRows.map Grid.ofRows
private theorem box17503_6_gram154_right_eq : splitChild? row17503Orientation.signs box17503_6_gram154_run8 0 0 1 10 (57309910024795) true = box17503_6_gram154_right := by decide +kernel

private def box17503_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram154_left.bind (run row17503Orientation.signs 8 0xa241428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0))).map Grid.toRows)
private def box17503_6_gram155_run0 : Option (Grid 11) := box17503_6_gram155_run0Rows.map Grid.ofRows
private theorem box17503_6_gram155_run0_eq : (box17503_6_gram154_left.bind (run row17503Orientation.signs 8 0xa241428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0)) = box17503_6_gram155_run0 := by decide +kernel

private def box17503_6_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram155_run0.bind (run row17503Orientation.signs 8 0xa241428082404298927682a597a172a1a27142a021a0a98072969084))).map Grid.toRows)
private def box17503_6_gram155_run8 : Option (Grid 11) := box17503_6_gram155_run8Rows.map Grid.ofRows
private theorem box17503_6_gram155_run8_eq : (box17503_6_gram155_run0.bind (run row17503Orientation.signs 8 0xa241428082404298927682a597a172a1a27142a021a0a98072969084)) = box17503_6_gram155_run8 := by decide +kernel

private def box17503_6_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram155_run8.bind (run row17503Orientation.signs 6 0xa241428082404298927682a5))).map Grid.toRows)
private def box17503_6_gram155_run16 : Option (Grid 11) := box17503_6_gram155_run16Rows.map Grid.ofRows
private theorem box17503_6_gram155_run16_eq : (box17503_6_gram155_run8.bind (run row17503Orientation.signs 6 0xa241428082404298927682a5)) = box17503_6_gram155_run16 := by decide +kernel

private theorem box17503_6_gram155_run : box17503_6_gram154_left.bind (run row17503Orientation.signs 22 0xa241428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0) = box17503_6_gram155_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa241428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0 box17503_6_gram155_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa241428082404298927682a597a172a1a27142a021a0a98072969084 box17503_6_gram155_run8_eq (box17503_6_gram155_run16_eq))

def box17503_6_gram155 : Tree 11 := .close 22 0xa241428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0
private theorem box17503_6_gram155_checked : box17503_6_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram154_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram155_run (by decide +kernel)

private def box17503_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram154_right.bind (run row17503Orientation.signs 8 0xa271a25121a0512021a972969276a28597a192a172a1a941823121a091a851a850a8a081))).map Grid.toRows)
private def box17503_6_gram156_run0 : Option (Grid 11) := box17503_6_gram156_run0Rows.map Grid.ofRows
private theorem box17503_6_gram156_run0_eq : (box17503_6_gram154_right.bind (run row17503Orientation.signs 8 0xa271a25121a0512021a972969276a28597a192a172a1a941823121a091a851a850a8a081)) = box17503_6_gram156_run0 := by decide +kernel

private def box17503_6_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram156_run0.bind (run row17503Orientation.signs 8 0xa271a25121a0512021a972969276a28597a192a1))).map Grid.toRows)
private def box17503_6_gram156_run8 : Option (Grid 11) := box17503_6_gram156_run8Rows.map Grid.ofRows
private theorem box17503_6_gram156_run8_eq : (box17503_6_gram156_run0.bind (run row17503Orientation.signs 8 0xa271a25121a0512021a972969276a28597a192a1)) = box17503_6_gram156_run8 := by decide +kernel

private def box17503_6_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram156_run8.bind (run row17503Orientation.signs 2 0xa271a251))).map Grid.toRows)
private def box17503_6_gram156_run16 : Option (Grid 11) := box17503_6_gram156_run16Rows.map Grid.ofRows
private theorem box17503_6_gram156_run16_eq : (box17503_6_gram156_run8.bind (run row17503Orientation.signs 2 0xa271a251)) = box17503_6_gram156_run16 := by decide +kernel

private theorem box17503_6_gram156_run : box17503_6_gram154_right.bind (run row17503Orientation.signs 18 0xa271a25121a0512021a972969276a28597a192a172a1a941823121a091a851a850a8a081) = box17503_6_gram156_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa271a25121a0512021a972969276a28597a192a172a1a941823121a091a851a850a8a081 box17503_6_gram156_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa271a25121a0512021a972969276a28597a192a1 box17503_6_gram156_run8_eq (box17503_6_gram156_run16_eq))

def box17503_6_gram156 : Tree 11 := .close 18 0xa271a25121a0512021a972969276a28597a192a172a1a941823121a091a851a850a8a081
private theorem box17503_6_gram156_checked : box17503_6_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram154_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram156_run (by decide +kernel)

def box17503_6_gram154 : Tree 11 := .split 10 0x321021a0a0414031438191a884a1a08184318031 1 10 (57309910024795) box17503_6_gram155 box17503_6_gram156
private theorem box17503_6_gram154_checked : box17503_6_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram140_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram154_run box17503_6_gram154_left_eq box17503_6_gram154_right_eq box17503_6_gram155_checked box17503_6_gram156_checked

def box17503_6_gram140 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram141 box17503_6_gram154
private theorem box17503_6_gram140_checked : box17503_6_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram136_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram140_run box17503_6_gram140_left_eq box17503_6_gram140_right_eq box17503_6_gram141_checked box17503_6_gram154_checked

def box17503_6_gram136 : Tree 11 := .split 3 0x904140314381 8 10 (-171787356780043) box17503_6_gram137 box17503_6_gram140
private theorem box17503_6_gram136_checked : box17503_6_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram135_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram136_run box17503_6_gram136_left_eq box17503_6_gram136_right_eq box17503_6_gram137_checked box17503_6_gram140_checked

private theorem box17503_6_gram157_run : box17503_6_gram135_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram135_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram135_right

private def box17503_6_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram135_right 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram157_left : Option (Grid 11) := box17503_6_gram157_leftRows.map Grid.ofRows
private theorem box17503_6_gram157_left_eq : splitChild? row17503Orientation.signs box17503_6_gram135_right 0 0 8 10 (-171787356780043) false = box17503_6_gram157_left := by decide +kernel

private def box17503_6_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram135_right 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram157_right : Option (Grid 11) := box17503_6_gram157_rightRows.map Grid.ofRows
private theorem box17503_6_gram157_right_eq : splitChild? row17503Orientation.signs box17503_6_gram135_right 0 0 8 10 (-171787356780043) true = box17503_6_gram157_right := by decide +kernel

private def box17503_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram157_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_6_gram158_run0 : Option (Grid 11) := box17503_6_gram158_run0Rows.map Grid.ofRows
private theorem box17503_6_gram158_run0_eq : (box17503_6_gram157_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_6_gram158_run0 := by decide +kernel

private theorem box17503_6_gram158_run : box17503_6_gram157_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_6_gram158_run0 :=
  box17503_6_gram158_run0_eq

private def box17503_6_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram158_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram158_left : Option (Grid 11) := box17503_6_gram158_leftRows.map Grid.ofRows
private theorem box17503_6_gram158_left_eq : splitChild? row17503Orientation.signs box17503_6_gram158_run0 0 0 1 8 (172583114980650) false = box17503_6_gram158_left := by decide +kernel

private def box17503_6_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram158_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram158_right : Option (Grid 11) := box17503_6_gram158_rightRows.map Grid.ofRows
private theorem box17503_6_gram158_right_eq : splitChild? row17503Orientation.signs box17503_6_gram158_run0 0 0 1 8 (172583114980650) true = box17503_6_gram158_right := by decide +kernel

private def box17503_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram158_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381a0414031718387a184a14381a0818031))).map Grid.toRows)
private def box17503_6_gram159_run0 : Option (Grid 11) := box17503_6_gram159_run0Rows.map Grid.ofRows
private theorem box17503_6_gram159_run0_eq : (box17503_6_gram158_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381a0414031718387a184a14381a0818031)) = box17503_6_gram159_run0 := by decide +kernel

private def box17503_6_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram159_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381))).map Grid.toRows)
private def box17503_6_gram159_run8 : Option (Grid 11) := box17503_6_gram159_run8Rows.map Grid.ofRows
private theorem box17503_6_gram159_run8_eq : (box17503_6_gram159_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381)) = box17503_6_gram159_run8 := by decide +kernel

private def box17503_6_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram159_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271))).map Grid.toRows)
private def box17503_6_gram159_run16 : Option (Grid 11) := box17503_6_gram159_run16Rows.map Grid.ofRows
private theorem box17503_6_gram159_run16_eq : (box17503_6_gram159_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271)) = box17503_6_gram159_run16 := by decide +kernel

private def box17503_6_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram159_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_6_gram159_run24 : Option (Grid 11) := box17503_6_gram159_run24Rows.map Grid.ofRows
private theorem box17503_6_gram159_run24_eq : (box17503_6_gram159_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_6_gram159_run24 := by decide +kernel

private theorem box17503_6_gram159_run : box17503_6_gram158_left.bind (run row17503Orientation.signs 25 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381a0414031718387a184a14381a0818031) = box17503_6_gram159_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381a0414031718387a184a14381a0818031 box17503_6_gram159_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381 box17503_6_gram159_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182312180321082a5a271 box17503_6_gram159_run16_eq (box17503_6_gram159_run24_eq)))

def box17503_6_gram159 : Tree 11 := .close 25 0x21a77296a28592a182312180321082a5a27121a0729692a1a041403121a097a14381a0414031718387a184a14381a0818031
private theorem box17503_6_gram159_checked : box17503_6_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram158_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram159_run (by decide +kernel)

private def box17503_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram158_right.bind (run row17503Orientation.signs 2 0x84a18431))).map Grid.toRows)
private def box17503_6_gram160_run0 : Option (Grid 11) := box17503_6_gram160_run0Rows.map Grid.ofRows
private theorem box17503_6_gram160_run0_eq : (box17503_6_gram158_right.bind (run row17503Orientation.signs 2 0x84a18431)) = box17503_6_gram160_run0 := by decide +kernel

private theorem box17503_6_gram160_run : box17503_6_gram158_right.bind (run row17503Orientation.signs 2 0x84a18431) = box17503_6_gram160_run0 :=
  box17503_6_gram160_run0_eq

def box17503_6_gram160 : Tree 11 := .close 2 0x84a18431
private theorem box17503_6_gram160_checked : box17503_6_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram158_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram160_run (by decide +kernel)

def box17503_6_gram158 : Tree 11 := .split 3 0xa94191a884a1 1 8 (172583114980650) box17503_6_gram159 box17503_6_gram160
private theorem box17503_6_gram158_checked : box17503_6_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram157_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram158_run box17503_6_gram158_left_eq box17503_6_gram158_right_eq box17503_6_gram159_checked box17503_6_gram160_checked

private def box17503_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram157_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_6_gram161_run0 : Option (Grid 11) := box17503_6_gram161_run0Rows.map Grid.ofRows
private theorem box17503_6_gram161_run0_eq : (box17503_6_gram157_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_6_gram161_run0 := by decide +kernel

private theorem box17503_6_gram161_run : box17503_6_gram157_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_6_gram161_run0 :=
  box17503_6_gram161_run0_eq

private def box17503_6_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram161_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram161_left : Option (Grid 11) := box17503_6_gram161_leftRows.map Grid.ofRows
private theorem box17503_6_gram161_left_eq : splitChild? row17503Orientation.signs box17503_6_gram161_run0 0 0 1 8 (172583114980650) false = box17503_6_gram161_left := by decide +kernel

private def box17503_6_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram161_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram161_right : Option (Grid 11) := box17503_6_gram161_rightRows.map Grid.ofRows
private theorem box17503_6_gram161_right_eq : splitChild? row17503Orientation.signs box17503_6_gram161_run0 0 0 1 8 (172583114980650) true = box17503_6_gram161_right := by decide +kernel

private def box17503_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram161_left.bind (run row17503Orientation.signs 3 0x908393818031))).map Grid.toRows)
private def box17503_6_gram162_run0 : Option (Grid 11) := box17503_6_gram162_run0Rows.map Grid.ofRows
private theorem box17503_6_gram162_run0_eq : (box17503_6_gram161_left.bind (run row17503Orientation.signs 3 0x908393818031)) = box17503_6_gram162_run0 := by decide +kernel

private theorem box17503_6_gram162_run : box17503_6_gram161_left.bind (run row17503Orientation.signs 3 0x908393818031) = box17503_6_gram162_run0 :=
  box17503_6_gram162_run0_eq

private def box17503_6_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram162_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram162_left : Option (Grid 11) := box17503_6_gram162_leftRows.map Grid.ofRows
private theorem box17503_6_gram162_left_eq : splitChild? row17503Orientation.signs box17503_6_gram162_run0 0 0 1 10 (82749342637072) false = box17503_6_gram162_left := by decide +kernel

private def box17503_6_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram162_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram162_right : Option (Grid 11) := box17503_6_gram162_rightRows.map Grid.ofRows
private theorem box17503_6_gram162_right_eq : splitChild? row17503Orientation.signs box17503_6_gram162_run0 0 0 1 10 (82749342637072) true = box17503_6_gram162_right := by decide +kernel

private def box17503_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram162_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_6_gram163_run0 : Option (Grid 11) := box17503_6_gram163_run0Rows.map Grid.ofRows
private theorem box17503_6_gram163_run0_eq : (box17503_6_gram162_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_6_gram163_run0 := by decide +kernel

private theorem box17503_6_gram163_run : box17503_6_gram162_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_6_gram163_run0 :=
  box17503_6_gram163_run0_eq

private def box17503_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram163_run0 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram163_left : Option (Grid 11) := box17503_6_gram163_leftRows.map Grid.ofRows
private theorem box17503_6_gram163_left_eq : splitChild? row17503Orientation.signs box17503_6_gram163_run0 0 0 8 10 (-159067640473905) false = box17503_6_gram163_left := by decide +kernel

private def box17503_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram163_run0 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram163_right : Option (Grid 11) := box17503_6_gram163_rightRows.map Grid.ofRows
private theorem box17503_6_gram163_right_eq : splitChild? row17503Orientation.signs box17503_6_gram163_run0 0 0 8 10 (-159067640473905) true = box17503_6_gram163_right := by decide +kernel

private def box17503_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram163_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a184a1a081))).map Grid.toRows)
private def box17503_6_gram164_run0 : Option (Grid 11) := box17503_6_gram164_run0Rows.map Grid.ofRows
private theorem box17503_6_gram164_run0_eq : (box17503_6_gram163_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a184a1a081)) = box17503_6_gram164_run0 := by decide +kernel

private def box17503_6_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram164_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1))).map Grid.toRows)
private def box17503_6_gram164_run8 : Option (Grid 11) := box17503_6_gram164_run8Rows.map Grid.ofRows
private theorem box17503_6_gram164_run8_eq : (box17503_6_gram164_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1)) = box17503_6_gram164_run8 := by decide +kernel

private def box17503_6_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram164_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231218082a57183))).map Grid.toRows)
private def box17503_6_gram164_run16 : Option (Grid 11) := box17503_6_gram164_run16Rows.map Grid.ofRows
private theorem box17503_6_gram164_run16_eq : (box17503_6_gram164_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231218082a57183)) = box17503_6_gram164_run16 := by decide +kernel

private def box17503_6_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram164_run16.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_6_gram164_run24 : Option (Grid 11) := box17503_6_gram164_run24Rows.map Grid.ofRows
private theorem box17503_6_gram164_run24_eq : (box17503_6_gram164_run16.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_6_gram164_run24 := by decide +kernel

private theorem box17503_6_gram164_run : box17503_6_gram163_left.bind (run row17503Orientation.signs 28 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a184a1a081) = box17503_6_gram164_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a184a1a081 box17503_6_gram164_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1 box17503_6_gram164_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a772969276a28597a192a172a18231218082a57183 box17503_6_gram164_run16_eq (box17503_6_gram164_run24_eq)))

def box17503_6_gram164 : Tree 11 := .close 28 0x21a921a772969276a28597a192a172a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a184a1a081
private theorem box17503_6_gram164_checked : box17503_6_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram163_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram164_run (by decide +kernel)

private def box17503_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram163_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_6_gram165_run0 : Option (Grid 11) := box17503_6_gram165_run0Rows.map Grid.ofRows
private theorem box17503_6_gram165_run0_eq : (box17503_6_gram163_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_6_gram165_run0 := by decide +kernel

private theorem box17503_6_gram165_run : box17503_6_gram163_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_6_gram165_run0 :=
  box17503_6_gram165_run0_eq

private def box17503_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram165_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram165_left : Option (Grid 11) := box17503_6_gram165_leftRows.map Grid.ofRows
private theorem box17503_6_gram165_left_eq : splitChild? row17503Orientation.signs box17503_6_gram165_run0 0 0 1 8 (160261277774816) false = box17503_6_gram165_left := by decide +kernel

private def box17503_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram165_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram165_right : Option (Grid 11) := box17503_6_gram165_rightRows.map Grid.ofRows
private theorem box17503_6_gram165_right_eq : splitChild? row17503Orientation.signs box17503_6_gram165_run0 0 0 1 8 (160261277774816) true = box17503_6_gram165_right := by decide +kernel

private def box17503_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram165_left.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28597a192a172a1a25182a021a0a980512051a850a890a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram166_run0 : Option (Grid 11) := box17503_6_gram166_run0Rows.map Grid.ofRows
private theorem box17503_6_gram166_run0_eq : (box17503_6_gram165_left.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28597a192a172a1a25182a021a0a980512051a850a890a1a381a0818031)) = box17503_6_gram166_run0 := by decide +kernel

private def box17503_6_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram166_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28597a192a172a1a25182a021a0))).map Grid.toRows)
private def box17503_6_gram166_run8 : Option (Grid 11) := box17503_6_gram166_run8Rows.map Grid.ofRows
private theorem box17503_6_gram166_run8_eq : (box17503_6_gram166_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28597a192a172a1a25182a021a0)) = box17503_6_gram166_run8 := by decide +kernel

private def box17503_6_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram166_run8.bind (run row17503Orientation.signs 5 0x321021a932a821a77296))).map Grid.toRows)
private def box17503_6_gram166_run16 : Option (Grid 11) := box17503_6_gram166_run16Rows.map Grid.ofRows
private theorem box17503_6_gram166_run16_eq : (box17503_6_gram166_run8.bind (run row17503Orientation.signs 5 0x321021a932a821a77296)) = box17503_6_gram166_run16 := by decide +kernel

private theorem box17503_6_gram166_run : box17503_6_gram165_left.bind (run row17503Orientation.signs 21 0x321021a932a821a772969276a28597a192a172a1a25182a021a0a980512051a850a890a1a381a0818031) = box17503_6_gram166_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321021a932a821a772969276a28597a192a172a1a25182a021a0a980512051a850a890a1a381a0818031 box17503_6_gram166_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a821a772969276a28597a192a172a1a25182a021a0 box17503_6_gram166_run8_eq (box17503_6_gram166_run16_eq))

def box17503_6_gram166 : Tree 11 := .close 21 0x321021a932a821a772969276a28597a192a172a1a25182a021a0a980512051a850a890a1a381a0818031
private theorem box17503_6_gram166_checked : box17503_6_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram165_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram166_run (by decide +kernel)

private def box17503_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram165_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a851a850a8a38193814381a08184318031))).map Grid.toRows)
private def box17503_6_gram167_run0 : Option (Grid 11) := box17503_6_gram167_run0Rows.map Grid.ofRows
private theorem box17503_6_gram167_run0_eq : (box17503_6_gram165_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a851a850a8a38193814381a08184318031)) = box17503_6_gram167_run0 := by decide +kernel

private def box17503_6_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram167_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a8))).map Grid.toRows)
private def box17503_6_gram167_run8 : Option (Grid 11) := box17503_6_gram167_run8Rows.map Grid.ofRows
private theorem box17503_6_gram167_run8_eq : (box17503_6_gram167_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a8)) = box17503_6_gram167_run8 := by decide +kernel

private def box17503_6_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram167_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a1))).map Grid.toRows)
private def box17503_6_gram167_run16 : Option (Grid 11) := box17503_6_gram167_run16Rows.map Grid.ofRows
private theorem box17503_6_gram167_run16_eq : (box17503_6_gram167_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a1)) = box17503_6_gram167_run16 := by decide +kernel

private def box17503_6_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram167_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a1a271a251))).map Grid.toRows)
private def box17503_6_gram167_run24 : Option (Grid 11) := box17503_6_gram167_run24Rows.map Grid.ofRows
private theorem box17503_6_gram167_run24_eq : (box17503_6_gram167_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a1a271a251)) = box17503_6_gram167_run24 := by decide +kernel

private theorem box17503_6_gram167_run : box17503_6_gram165_right.bind (run row17503Orientation.signs 30 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a851a850a8a38193814381a08184318031) = box17503_6_gram167_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a851a850a8a38193814381a08184318031 box17503_6_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a8 box17503_6_gram167_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a1a271a251823121a0321051987296954397a154a1 box17503_6_gram167_run16_eq (box17503_6_gram167_run24_eq)))

def box17503_6_gram167 : Tree 11 := .close 30 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a941a041403121a0512053a891a851a850a8a38193814381a08184318031
private theorem box17503_6_gram167_checked : box17503_6_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram165_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram167_run (by decide +kernel)

def box17503_6_gram165 : Tree 11 := .split 1 0xa941 1 8 (160261277774816) box17503_6_gram166 box17503_6_gram167
private theorem box17503_6_gram165_checked : box17503_6_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram163_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram165_run box17503_6_gram165_left_eq box17503_6_gram165_right_eq box17503_6_gram166_checked box17503_6_gram167_checked

def box17503_6_gram163 : Tree 11 := .split 5 0xa341a0414031438184a1 8 10 (-159067640473905) box17503_6_gram164 box17503_6_gram165
private theorem box17503_6_gram163_checked : box17503_6_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram162_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram163_run box17503_6_gram163_left_eq box17503_6_gram163_right_eq box17503_6_gram164_checked box17503_6_gram165_checked

private def box17503_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram162_right.bind (run row17503Orientation.signs 8 0x71a474a1a04140317483438191a451a487a184a1a371))).map Grid.toRows)
private def box17503_6_gram168_run0 : Option (Grid 11) := box17503_6_gram168_run0Rows.map Grid.ofRows
private theorem box17503_6_gram168_run0_eq : (box17503_6_gram162_right.bind (run row17503Orientation.signs 8 0x71a474a1a04140317483438191a451a487a184a1a371)) = box17503_6_gram168_run0 := by decide +kernel

private def box17503_6_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram168_run0.bind (run row17503Orientation.signs 3 0x71a474a1a041))).map Grid.toRows)
private def box17503_6_gram168_run8 : Option (Grid 11) := box17503_6_gram168_run8Rows.map Grid.ofRows
private theorem box17503_6_gram168_run8_eq : (box17503_6_gram168_run0.bind (run row17503Orientation.signs 3 0x71a474a1a041)) = box17503_6_gram168_run8 := by decide +kernel

private theorem box17503_6_gram168_run : box17503_6_gram162_right.bind (run row17503Orientation.signs 11 0x71a474a1a04140317483438191a451a487a184a1a371) = box17503_6_gram168_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x71a474a1a04140317483438191a451a487a184a1a371 box17503_6_gram168_run0_eq (box17503_6_gram168_run8_eq)

private def box17503_6_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram168_run8 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram168_left : Option (Grid 11) := box17503_6_gram168_leftRows.map Grid.ofRows
private theorem box17503_6_gram168_left_eq : splitChild? row17503Orientation.signs box17503_6_gram168_run8 0 0 8 10 (-159067640473905) false = box17503_6_gram168_left := by decide +kernel

private def box17503_6_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram168_run8 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram168_right : Option (Grid 11) := box17503_6_gram168_rightRows.map Grid.ofRows
private theorem box17503_6_gram168_right_eq : splitChild? row17503Orientation.signs box17503_6_gram168_run8 0 0 8 10 (-159067640473905) true = box17503_6_gram168_right := by decide +kernel

private def box17503_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram168_left.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a94142a021a091a8718387a184a140a1a081))).map Grid.toRows)
private def box17503_6_gram169_run0 : Option (Grid 11) := box17503_6_gram169_run0Rows.map Grid.ofRows
private theorem box17503_6_gram169_run0_eq : (box17503_6_gram168_left.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a94142a021a091a8718387a184a140a1a081)) = box17503_6_gram169_run0 := by decide +kernel

private def box17503_6_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram169_run0.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a941))).map Grid.toRows)
private def box17503_6_gram169_run8 : Option (Grid 11) := box17503_6_gram169_run8Rows.map Grid.ofRows
private theorem box17503_6_gram169_run8_eq : (box17503_6_gram169_run0.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a941)) = box17503_6_gram169_run8 := by decide +kernel

private def box17503_6_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram169_run8.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a5a38572a1a2714031321053a8))).map Grid.toRows)
private def box17503_6_gram169_run16 : Option (Grid 11) := box17503_6_gram169_run16Rows.map Grid.ofRows
private theorem box17503_6_gram169_run16_eq : (box17503_6_gram169_run8.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a5a38572a1a2714031321053a8)) = box17503_6_gram169_run16 := by decide +kernel

private def box17503_6_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram169_run16.bind (run row17503Orientation.signs 5 0x842142802130842032a8))).map Grid.toRows)
private def box17503_6_gram169_run24 : Option (Grid 11) := box17503_6_gram169_run24Rows.map Grid.ofRows
private theorem box17503_6_gram169_run24_eq : (box17503_6_gram169_run16.bind (run row17503Orientation.signs 5 0x842142802130842032a8)) = box17503_6_gram169_run24 := by decide +kernel

private theorem box17503_6_gram169_run : box17503_6_gram168_left.bind (run row17503Orientation.signs 29 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a94142a021a091a8718387a184a140a1a081) = box17503_6_gram169_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a94142a021a091a8718387a184a140a1a081 box17503_6_gram169_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a941 box17503_6_gram169_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x842142802130842032a8427682a5a38572a1a2714031321053a8 box17503_6_gram169_run16_eq (box17503_6_gram169_run24_eq)))

def box17503_6_gram169 : Tree 11 := .close 29 0x842142802130842032a8427682a5a38572a1a2714031321053a864a7729697a174a192a14381a371a94142a021a091a8718387a184a140a1a081
private theorem box17503_6_gram169_checked : box17503_6_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram168_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram169_run (by decide +kernel)

private def box17503_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram168_right.bind (run row17503Orientation.signs 6 0x53a8a38554a1a94191a851a8))).map Grid.toRows)
private def box17503_6_gram170_run0 : Option (Grid 11) := box17503_6_gram170_run0Rows.map Grid.ofRows
private theorem box17503_6_gram170_run0_eq : (box17503_6_gram168_right.bind (run row17503Orientation.signs 6 0x53a8a38554a1a94191a851a8)) = box17503_6_gram170_run0 := by decide +kernel

private theorem box17503_6_gram170_run : box17503_6_gram168_right.bind (run row17503Orientation.signs 6 0x53a8a38554a1a94191a851a8) = box17503_6_gram170_run0 :=
  box17503_6_gram170_run0_eq

private def box17503_6_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram170_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram170_left : Option (Grid 11) := box17503_6_gram170_leftRows.map Grid.ofRows
private theorem box17503_6_gram170_left_eq : splitChild? row17503Orientation.signs box17503_6_gram170_run0 0 0 1 8 (160261277774816) false = box17503_6_gram170_left := by decide +kernel

private def box17503_6_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram170_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram170_right : Option (Grid 11) := box17503_6_gram170_rightRows.map Grid.ofRows
private theorem box17503_6_gram170_right_eq : splitChild? row17503Orientation.signs box17503_6_gram170_run0 0 0 1 8 (160261277774816) true = box17503_6_gram170_right := by decide +kernel

private def box17503_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram170_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram171_run0 : Option (Grid 11) := box17503_6_gram171_run0Rows.map Grid.ofRows
private theorem box17503_6_gram171_run0_eq : (box17503_6_gram170_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a1a38193814381a0818031)) = box17503_6_gram171_run0 := by decide +kernel

private def box17503_6_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram171_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183))).map Grid.toRows)
private def box17503_6_gram171_run8 : Option (Grid 11) := box17503_6_gram171_run8Rows.map Grid.ofRows
private theorem box17503_6_gram171_run8_eq : (box17503_6_gram171_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183)) = box17503_6_gram171_run8 := by decide +kernel

private def box17503_6_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram171_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a1))).map Grid.toRows)
private def box17503_6_gram171_run16 : Option (Grid 11) := box17503_6_gram171_run16Rows.map Grid.ofRows
private theorem box17503_6_gram171_run16_eq : (box17503_6_gram171_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a1)) = box17503_6_gram171_run16 := by decide +kernel

private def box17503_6_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram171_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a0414031))).map Grid.toRows)
private def box17503_6_gram171_run24 : Option (Grid 11) := box17503_6_gram171_run24Rows.map Grid.ofRows
private theorem box17503_6_gram171_run24_eq : (box17503_6_gram171_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a0414031)) = box17503_6_gram171_run24 := by decide +kernel

private def box17503_6_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram171_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a0))).map Grid.toRows)
private def box17503_6_gram171_run32 : Option (Grid 11) := box17503_6_gram171_run32Rows.map Grid.ofRows
private theorem box17503_6_gram171_run32_eq : (box17503_6_gram171_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a0)) = box17503_6_gram171_run32 := by decide +kernel

private def box17503_6_gram171_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram171_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243725142513210))).map Grid.toRows)
private def box17503_6_gram171_run40 : Option (Grid 11) := box17503_6_gram171_run40Rows.map Grid.ofRows
private theorem box17503_6_gram171_run40_eq : (box17503_6_gram171_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243725142513210)) = box17503_6_gram171_run40 := by decide +kernel

private theorem box17503_6_gram171_run : box17503_6_gram170_left.bind (run row17503Orientation.signs 48 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a1a38193814381a0818031) = box17503_6_gram171_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a1a38193814381a0818031 box17503_6_gram171_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183 box17503_6_gram171_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a1 box17503_6_gram171_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a0414031 box17503_6_gram171_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a0 box17503_6_gram171_run32_eq (box17503_6_gram171_run40_eq)))))

def box17503_6_gram171 : Tree 11 := .close 48 0xa21021a99276a285824372514251321051a851984276954375a154a1725121a051987296954375a154a192a1a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a1a38193814381a0818031
private theorem box17503_6_gram171_checked : box17503_6_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram170_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram171_run (by decide +kernel)

private def box17503_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram170_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a140a14381a08184318031))).map Grid.toRows)
private def box17503_6_gram172_run0 : Option (Grid 11) := box17503_6_gram172_run0Rows.map Grid.ofRows
private theorem box17503_6_gram172_run0_eq : (box17503_6_gram170_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a140a14381a08184318031)) = box17503_6_gram172_run0 := by decide +kernel

private def box17503_6_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram172_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8))).map Grid.toRows)
private def box17503_6_gram172_run8 : Option (Grid 11) := box17503_6_gram172_run8Rows.map Grid.ofRows
private theorem box17503_6_gram172_run8_eq : (box17503_6_gram172_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8)) = box17503_6_gram172_run8 := by decide +kernel

private def box17503_6_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram172_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a032107296))).map Grid.toRows)
private def box17503_6_gram172_run16 : Option (Grid 11) := box17503_6_gram172_run16Rows.map Grid.ofRows
private theorem box17503_6_gram172_run16_eq : (box17503_6_gram172_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a032107296)) = box17503_6_gram172_run16 := by decide +kernel

private def box17503_6_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram172_run16.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_6_gram172_run24 : Option (Grid 11) := box17503_6_gram172_run24Rows.map Grid.ofRows
private theorem box17503_6_gram172_run24_eq : (box17503_6_gram172_run16.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_6_gram172_run24 := by decide +kernel

private theorem box17503_6_gram172_run : box17503_6_gram170_right.bind (run row17503Orientation.signs 27 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a140a14381a08184318031) = box17503_6_gram172_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a140a14381a08184318031 box17503_6_gram172_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8 box17503_6_gram172_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a1a27142a021a032107296 box17503_6_gram172_run16_eq (box17503_6_gram172_run24_eq)))

def box17503_6_gram172 : Tree 11 := .close 27 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a140a14381a08184318031
private theorem box17503_6_gram172_checked : box17503_6_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram170_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram172_run (by decide +kernel)

def box17503_6_gram170 : Tree 11 := .split 6 0x53a8a38554a1a94191a851a8 1 8 (160261277774816) box17503_6_gram171 box17503_6_gram172
private theorem box17503_6_gram170_checked : box17503_6_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram168_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram170_run box17503_6_gram170_left_eq box17503_6_gram170_right_eq box17503_6_gram171_checked box17503_6_gram172_checked

def box17503_6_gram168 : Tree 11 := .split 11 0x71a474a1a04140317483438191a451a487a184a1a371 8 10 (-159067640473905) box17503_6_gram169 box17503_6_gram170
private theorem box17503_6_gram168_checked : box17503_6_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram162_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram168_run box17503_6_gram168_left_eq box17503_6_gram168_right_eq box17503_6_gram169_checked box17503_6_gram170_checked

def box17503_6_gram162 : Tree 11 := .split 3 0x908393818031 1 10 (82749342637072) box17503_6_gram163 box17503_6_gram168
private theorem box17503_6_gram162_checked : box17503_6_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram161_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram162_run box17503_6_gram162_left_eq box17503_6_gram162_right_eq box17503_6_gram163_checked box17503_6_gram168_checked

private def box17503_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram161_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_6_gram173_run0 : Option (Grid 11) := box17503_6_gram173_run0Rows.map Grid.ofRows
private theorem box17503_6_gram173_run0_eq : (box17503_6_gram161_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031)) = box17503_6_gram173_run0 := by decide +kernel

private theorem box17503_6_gram173_run : box17503_6_gram161_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031) = box17503_6_gram173_run0 :=
  box17503_6_gram173_run0_eq

private def box17503_6_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram173_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram173_left : Option (Grid 11) := box17503_6_gram173_leftRows.map Grid.ofRows
private theorem box17503_6_gram173_left_eq : splitChild? row17503Orientation.signs box17503_6_gram173_run0 0 0 1 10 (82749342637072) false = box17503_6_gram173_left := by decide +kernel

private def box17503_6_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram173_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram173_right : Option (Grid 11) := box17503_6_gram173_rightRows.map Grid.ofRows
private theorem box17503_6_gram173_right_eq : splitChild? row17503Orientation.signs box17503_6_gram173_run0 0 0 1 10 (82749342637072) true = box17503_6_gram173_right := by decide +kernel

private def box17503_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram173_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271823121a0a3103210729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_6_gram174_run0 : Option (Grid 11) := box17503_6_gram174_run0Rows.map Grid.ofRows
private theorem box17503_6_gram174_run0_eq : (box17503_6_gram173_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271823121a0a3103210729697a192a1a941a04121a0)) = box17503_6_gram174_run0 := by decide +kernel

private def box17503_6_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram174_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271823121a0))).map Grid.toRows)
private def box17503_6_gram174_run8 : Option (Grid 11) := box17503_6_gram174_run8Rows.map Grid.ofRows
private theorem box17503_6_gram174_run8_eq : (box17503_6_gram174_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271823121a0)) = box17503_6_gram174_run8 := by decide +kernel

private def box17503_6_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram174_run8.bind (run row17503Orientation.signs 5 0x321021a932a821a77296))).map Grid.toRows)
private def box17503_6_gram174_run16 : Option (Grid 11) := box17503_6_gram174_run16Rows.map Grid.ofRows
private theorem box17503_6_gram174_run16_eq : (box17503_6_gram174_run8.bind (run row17503Orientation.signs 5 0x321021a932a821a77296)) = box17503_6_gram174_run16 := by decide +kernel

private theorem box17503_6_gram174_run : box17503_6_gram173_left.bind (run row17503Orientation.signs 21 0x321021a932a821a77296927682a5a28592a172a1a271823121a0a3103210729697a192a1a941a04121a0) = box17503_6_gram174_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321021a932a821a77296927682a5a28592a172a1a271823121a0a3103210729697a192a1a941a04121a0 box17503_6_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a821a77296927682a5a28592a172a1a271823121a0 box17503_6_gram174_run8_eq (box17503_6_gram174_run16_eq))

def box17503_6_gram174 : Tree 11 := .close 21 0x321021a932a821a77296927682a5a28592a172a1a271823121a0a3103210729697a192a1a941a04121a0
private theorem box17503_6_gram174_checked : box17503_6_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram174_run (by decide +kernel)

private def box17503_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram173_right.bind (run row17503Orientation.signs 8 0x8230321032a882a5a285a384824342a1438142a021a0a310a2104210321084a140a1a08121a0))).map Grid.toRows)
private def box17503_6_gram175_run0 : Option (Grid 11) := box17503_6_gram175_run0Rows.map Grid.ofRows
private theorem box17503_6_gram175_run0_eq : (box17503_6_gram173_right.bind (run row17503Orientation.signs 8 0x8230321032a882a5a285a384824342a1438142a021a0a310a2104210321084a140a1a08121a0)) = box17503_6_gram175_run0 := by decide +kernel

private def box17503_6_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram175_run0.bind (run row17503Orientation.signs 8 0x8230321032a882a5a285a384824342a1438142a021a0))).map Grid.toRows)
private def box17503_6_gram175_run8 : Option (Grid 11) := box17503_6_gram175_run8Rows.map Grid.ofRows
private theorem box17503_6_gram175_run8_eq : (box17503_6_gram175_run0.bind (run row17503Orientation.signs 8 0x8230321032a882a5a285a384824342a1438142a021a0)) = box17503_6_gram175_run8 := by decide +kernel

private def box17503_6_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram175_run8.bind (run row17503Orientation.signs 3 0x8230321032a8))).map Grid.toRows)
private def box17503_6_gram175_run16 : Option (Grid 11) := box17503_6_gram175_run16Rows.map Grid.ofRows
private theorem box17503_6_gram175_run16_eq : (box17503_6_gram175_run8.bind (run row17503Orientation.signs 3 0x8230321032a8)) = box17503_6_gram175_run16 := by decide +kernel

private theorem box17503_6_gram175_run : box17503_6_gram173_right.bind (run row17503Orientation.signs 19 0x8230321032a882a5a285a384824342a1438142a021a0a310a2104210321084a140a1a08121a0) = box17503_6_gram175_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8230321032a882a5a285a384824342a1438142a021a0a310a2104210321084a140a1a08121a0 box17503_6_gram175_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8230321032a882a5a285a384824342a1438142a021a0 box17503_6_gram175_run8_eq (box17503_6_gram175_run16_eq))

def box17503_6_gram175 : Tree 11 := .close 19 0x8230321032a882a5a285a384824342a1438142a021a0a310a2104210321084a140a1a08121a0
private theorem box17503_6_gram175_checked : box17503_6_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram173_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram175_run (by decide +kernel)

def box17503_6_gram173 : Tree 11 := .split 8 0xa0414031438191a884a1a08184318031 1 10 (82749342637072) box17503_6_gram174 box17503_6_gram175
private theorem box17503_6_gram173_checked : box17503_6_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram161_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram173_run box17503_6_gram173_left_eq box17503_6_gram173_right_eq box17503_6_gram174_checked box17503_6_gram175_checked

def box17503_6_gram161 : Tree 11 := .split 1 0x91a8 1 8 (172583114980650) box17503_6_gram162 box17503_6_gram173
private theorem box17503_6_gram161_checked : box17503_6_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram157_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram161_run box17503_6_gram161_left_eq box17503_6_gram161_right_eq box17503_6_gram162_checked box17503_6_gram173_checked

def box17503_6_gram157 : Tree 11 := .split 0 0x0 8 10 (-171787356780043) box17503_6_gram158 box17503_6_gram161
private theorem box17503_6_gram157_checked : box17503_6_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram135_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram157_run box17503_6_gram157_left_eq box17503_6_gram157_right_eq box17503_6_gram158_checked box17503_6_gram161_checked

def box17503_6_gram135 : Tree 11 := .split 1 0x8431 1 10 (70029626330934) box17503_6_gram136 box17503_6_gram157
theorem box17503_6_gram135_checked : box17503_6_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram91_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram135_run box17503_6_gram135_left_eq box17503_6_gram135_right_eq box17503_6_gram136_checked box17503_6_gram157_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
