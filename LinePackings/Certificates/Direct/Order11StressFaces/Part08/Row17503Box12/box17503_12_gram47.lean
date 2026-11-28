module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram46_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_12_gram47_run0 : Option (Grid 11) := box17503_12_gram47_run0Rows.map Grid.ofRows
private theorem box17503_12_gram47_run0_eq : (box17503_12_gram46_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_12_gram47_run0 := by decide +kernel

private theorem box17503_12_gram47_run : box17503_12_gram46_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_12_gram47_run0 :=
  box17503_12_gram47_run0_eq

private def box17503_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram47_run0 0 0 1 10 (25825980293135) false).map Grid.toRows)
private def box17503_12_gram47_left : Option (Grid 11) := box17503_12_gram47_leftRows.map Grid.ofRows
private theorem box17503_12_gram47_left_eq : splitChild? row17503Orientation.signs box17503_12_gram47_run0 0 0 1 10 (25825980293135) false = box17503_12_gram47_left := by decide +kernel

private def box17503_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram47_run0 0 0 1 10 (25825980293135) true).map Grid.toRows)
private def box17503_12_gram47_right : Option (Grid 11) := box17503_12_gram47_rightRows.map Grid.ofRows
private theorem box17503_12_gram47_right_eq : splitChild? row17503Orientation.signs box17503_12_gram47_run0 0 0 1 10 (25825980293135) true = box17503_12_gram47_right := by decide +kernel

private def box17503_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram47_left.bind (run row17503Orientation.signs 4 0x97a1a98484a142a1))).map Grid.toRows)
private def box17503_12_gram48_run0 : Option (Grid 11) := box17503_12_gram48_run0Rows.map Grid.ofRows
private theorem box17503_12_gram48_run0_eq : (box17503_12_gram47_left.bind (run row17503Orientation.signs 4 0x97a1a98484a142a1)) = box17503_12_gram48_run0 := by decide +kernel

private theorem box17503_12_gram48_run : box17503_12_gram47_left.bind (run row17503Orientation.signs 4 0x97a1a98484a142a1) = box17503_12_gram48_run0 :=
  box17503_12_gram48_run0_eq

private def box17503_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram48_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram48_left : Option (Grid 11) := box17503_12_gram48_leftRows.map Grid.ofRows
private theorem box17503_12_gram48_left_eq : splitChild? row17503Orientation.signs box17503_12_gram48_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram48_left := by decide +kernel

private def box17503_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram48_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram48_right : Option (Grid 11) := box17503_12_gram48_rightRows.map Grid.ofRows
private theorem box17503_12_gram48_right_eq : splitChild? row17503Orientation.signs box17503_12_gram48_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram48_right := by decide +kernel

private def box17503_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram48_left.bind (run row17503Orientation.signs 3 0xa341438195a8))).map Grid.toRows)
private def box17503_12_gram49_run0 : Option (Grid 11) := box17503_12_gram49_run0Rows.map Grid.ofRows
private theorem box17503_12_gram49_run0_eq : (box17503_12_gram48_left.bind (run row17503Orientation.signs 3 0xa341438195a8)) = box17503_12_gram49_run0 := by decide +kernel

private theorem box17503_12_gram49_run : box17503_12_gram48_left.bind (run row17503Orientation.signs 3 0xa341438195a8) = box17503_12_gram49_run0 :=
  box17503_12_gram49_run0_eq

private def box17503_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram49_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram49_left : Option (Grid 11) := box17503_12_gram49_leftRows.map Grid.ofRows
private theorem box17503_12_gram49_left_eq : splitChild? row17503Orientation.signs box17503_12_gram49_run0 0 0 1 8 (127412003606019) false = box17503_12_gram49_left := by decide +kernel

private def box17503_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram49_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram49_right : Option (Grid 11) := box17503_12_gram49_rightRows.map Grid.ofRows
private theorem box17503_12_gram49_right_eq : splitChild? row17503Orientation.signs box17503_12_gram49_run0 0 0 1 8 (127412003606019) true = box17503_12_gram49_right := by decide +kernel

private def box17503_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram49_left.bind (run row17503Orientation.signs 8 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a1408182404210a984708387a184a1a38140818031))).map Grid.toRows)
private def box17503_12_gram50_run0 : Option (Grid 11) := box17503_12_gram50_run0Rows.map Grid.ofRows
private theorem box17503_12_gram50_run0_eq : (box17503_12_gram49_left.bind (run row17503Orientation.signs 8 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a1408182404210a984708387a184a1a38140818031)) = box17503_12_gram50_run0 := by decide +kernel

private def box17503_12_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram50_run0.bind (run row17503Orientation.signs 8 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a140818240))).map Grid.toRows)
private def box17503_12_gram50_run8 : Option (Grid 11) := box17503_12_gram50_run8Rows.map Grid.ofRows
private theorem box17503_12_gram50_run8_eq : (box17503_12_gram50_run0.bind (run row17503Orientation.signs 8 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a140818240)) = box17503_12_gram50_run8 := by decide +kernel

private def box17503_12_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram50_run8.bind (run row17503Orientation.signs 8 0x804242a1a291428142a02180824021a9))).map Grid.toRows)
private def box17503_12_gram50_run16 : Option (Grid 11) := box17503_12_gram50_run16Rows.map Grid.ofRows
private theorem box17503_12_gram50_run16_eq : (box17503_12_gram50_run8.bind (run row17503Orientation.signs 8 0x804242a1a291428142a02180824021a9)) = box17503_12_gram50_run16 := by decide +kernel

private theorem box17503_12_gram50_run : box17503_12_gram49_left.bind (run row17503Orientation.signs 24 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a1408182404210a984708387a184a1a38140818031) = box17503_12_gram50_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a1408182404210a984708387a184a1a38140818031 box17503_12_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a140818240 box17503_12_gram50_run8_eq (box17503_12_gram50_run16_eq))

def box17503_12_gram50 : Tree 11 := .close 24 0x804242a1a291428142a02180824021a9927682a5a285a07397a172a1408182404210a984708387a184a1a38140818031
private theorem box17503_12_gram50_checked : box17503_12_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram50_run (by decide +kernel)

private def box17503_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram49_right.bind (run row17503Orientation.signs 8 0x50a2a0414031438153a8a984918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram51_run0 : Option (Grid 11) := box17503_12_gram51_run0Rows.map Grid.ofRows
private theorem box17503_12_gram51_run0_eq : (box17503_12_gram49_right.bind (run row17503Orientation.signs 8 0x50a2a0414031438153a8a984918484a1a0818031)) = box17503_12_gram51_run0 := by decide +kernel

private def box17503_12_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram51_run0.bind (run row17503Orientation.signs 2 0x50a2a041))).map Grid.toRows)
private def box17503_12_gram51_run8 : Option (Grid 11) := box17503_12_gram51_run8Rows.map Grid.ofRows
private theorem box17503_12_gram51_run8_eq : (box17503_12_gram51_run0.bind (run row17503Orientation.signs 2 0x50a2a041)) = box17503_12_gram51_run8 := by decide +kernel

private theorem box17503_12_gram51_run : box17503_12_gram49_right.bind (run row17503Orientation.signs 10 0x50a2a0414031438153a8a984918484a1a0818031) = box17503_12_gram51_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x50a2a0414031438153a8a984918484a1a0818031 box17503_12_gram51_run0_eq (box17503_12_gram51_run8_eq)

private def box17503_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram51_run8 0 0 1 10 (13398837472052) false).map Grid.toRows)
private def box17503_12_gram51_left : Option (Grid 11) := box17503_12_gram51_leftRows.map Grid.ofRows
private theorem box17503_12_gram51_left_eq : splitChild? row17503Orientation.signs box17503_12_gram51_run8 0 0 1 10 (13398837472052) false = box17503_12_gram51_left := by decide +kernel

private def box17503_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram51_run8 0 0 1 10 (13398837472052) true).map Grid.toRows)
private def box17503_12_gram51_right : Option (Grid 11) := box17503_12_gram51_rightRows.map Grid.ofRows
private theorem box17503_12_gram51_right_eq : splitChild? row17503Orientation.signs box17503_12_gram51_run8 0 0 1 10 (13398837472052) true = box17503_12_gram51_right := by decide +kernel

private def box17503_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram51_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583a07397a187a184a172a170a1a381a941))).map Grid.toRows)
private def box17503_12_gram52_run0 : Option (Grid 11) := box17503_12_gram52_run0Rows.map Grid.ofRows
private theorem box17503_12_gram52_run0_eq : (box17503_12_gram51_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583a07397a187a184a172a170a1a381a941)) = box17503_12_gram52_run0 := by decide +kernel

private def box17503_12_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram52_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583))).map Grid.toRows)
private def box17503_12_gram52_run8 : Option (Grid 11) := box17503_12_gram52_run8Rows.map Grid.ofRows
private theorem box17503_12_gram52_run8_eq : (box17503_12_gram52_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583)) = box17503_12_gram52_run8 := by decide +kernel

private def box17503_12_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram52_run8.bind (run row17503Orientation.signs 7 0xa2717261a25121305120321061a9))).map Grid.toRows)
private def box17503_12_gram52_run16 : Option (Grid 11) := box17503_12_gram52_run16Rows.map Grid.ofRows
private theorem box17503_12_gram52_run16_eq : (box17503_12_gram52_run8.bind (run row17503Orientation.signs 7 0xa2717261a25121305120321061a9)) = box17503_12_gram52_run16 := by decide +kernel

private theorem box17503_12_gram52_run : box17503_12_gram51_left.bind (run row17503Orientation.signs 23 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583a07397a187a184a172a170a1a381a941) = box17503_12_gram52_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583a07397a187a184a172a170a1a381a941 box17503_12_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583 box17503_12_gram52_run8_eq (box17503_12_gram52_run16_eq))

def box17503_12_gram52 : Tree 11 := .close 23 0xa2717261a25121305120321061a921a950a8a6975187927691a4a9847583a07397a187a184a172a170a1a381a941
private theorem box17503_12_gram52_checked : box17503_12_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram52_run (by decide +kernel)

private def box17503_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram51_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a9849184a07397a184a172a170a1a381a081))).map Grid.toRows)
private def box17503_12_gram53_run0 : Option (Grid 11) := box17503_12_gram53_run0Rows.map Grid.ofRows
private theorem box17503_12_gram53_run0_eq : (box17503_12_gram51_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a9849184a07397a184a172a170a1a381a081)) = box17503_12_gram53_run0 := by decide +kernel

private def box17503_12_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram53_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a984))).map Grid.toRows)
private def box17503_12_gram53_run8 : Option (Grid 11) := box17503_12_gram53_run8Rows.map Grid.ofRows
private theorem box17503_12_gram53_run8_eq : (box17503_12_gram53_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a984)) = box17503_12_gram53_run8 := by decide +kernel

private def box17503_12_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram53_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a892769052))).map Grid.toRows)
private def box17503_12_gram53_run16 : Option (Grid 11) := box17503_12_gram53_run16Rows.map Grid.ofRows
private theorem box17503_12_gram53_run16_eq : (box17503_12_gram53_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a892769052)) = box17503_12_gram53_run16 := by decide +kernel

private def box17503_12_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram53_run16.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a992769052))).map Grid.toRows)
private def box17503_12_gram53_run24 : Option (Grid 11) := box17503_12_gram53_run24Rows.map Grid.ofRows
private theorem box17503_12_gram53_run24_eq : (box17503_12_gram53_run16.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a992769052)) = box17503_12_gram53_run24 := by decide +kernel

private def box17503_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram53_run24.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a1))).map Grid.toRows)
private def box17503_12_gram53_run32 : Option (Grid 11) := box17503_12_gram53_run32Rows.map Grid.ofRows
private theorem box17503_12_gram53_run32_eq : (box17503_12_gram53_run24.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a1)) = box17503_12_gram53_run32 := by decide +kernel

private def box17503_12_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram53_run32.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231))).map Grid.toRows)
private def box17503_12_gram53_run40 : Option (Grid 11) := box17503_12_gram53_run40Rows.map Grid.ofRows
private theorem box17503_12_gram53_run40_eq : (box17503_12_gram53_run32.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28597a192a18231)) = box17503_12_gram53_run40 := by decide +kernel

private def box17503_12_gram53_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram53_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram53_run48 : Option (Grid 11) := box17503_12_gram53_run48Rows.map Grid.ofRows
private theorem box17503_12_gram53_run48_eq : (box17503_12_gram53_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram53_run48 := by decide +kernel

private theorem box17503_12_gram53_run : box17503_12_gram51_right.bind (run row17503Orientation.signs 49 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a9849184a07397a184a172a170a1a381a081) = box17503_12_gram53_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a9849184a07397a184a172a170a1a381a081 box17503_12_gram53_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a984 box17503_12_gram53_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a892769052 box17503_12_gram53_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a992769052 box17503_12_gram53_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a1 box17503_12_gram53_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a821a7729682a5a28597a192a18231 box17503_12_gram53_run40_eq (box17503_12_gram53_run48_eq))))))

def box17503_12_gram53 : Tree 11 := .close 49 0x321032a821a7729682a5a28597a192a18231a290a9802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a0414031a98095a89276905297a190a14381a941903150a89276a9849184a07397a184a172a170a1a381a081
private theorem box17503_12_gram53_checked : box17503_12_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram53_run (by decide +kernel)

def box17503_12_gram51 : Tree 11 := .split 10 0x50a2a0414031438153a8a984918484a1a0818031 1 10 (13398837472052) box17503_12_gram52 box17503_12_gram53
private theorem box17503_12_gram51_checked : box17503_12_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram51_run box17503_12_gram51_left_eq box17503_12_gram51_right_eq box17503_12_gram52_checked box17503_12_gram53_checked

def box17503_12_gram49 : Tree 11 := .split 3 0xa341438195a8 1 8 (127412003606019) box17503_12_gram50 box17503_12_gram51
private theorem box17503_12_gram49_checked : box17503_12_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram49_run box17503_12_gram49_left_eq box17503_12_gram49_right_eq box17503_12_gram50_checked box17503_12_gram51_checked

private def box17503_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram48_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a09276a285a07382a172a1a387a285708387a182a1))).map Grid.toRows)
private def box17503_12_gram54_run0 : Option (Grid 11) := box17503_12_gram54_run0Rows.map Grid.ofRows
private theorem box17503_12_gram54_run0_eq : (box17503_12_gram48_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a09276a285a07382a172a1a387a285708387a182a1)) = box17503_12_gram54_run0 := by decide +kernel

private def box17503_12_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram54_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a09276a285))).map Grid.toRows)
private def box17503_12_gram54_run8 : Option (Grid 11) := box17503_12_gram54_run8Rows.map Grid.ofRows
private theorem box17503_12_gram54_run8_eq : (box17503_12_gram54_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a09276a285)) = box17503_12_gram54_run8 := by decide +kernel

private theorem box17503_12_gram54_run : box17503_12_gram48_right.bind (run row17503Orientation.signs 16 0x976297a192a172a1a92121a09276a285a07382a172a1a387a285708387a182a1) = box17503_12_gram54_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x976297a192a172a1a92121a09276a285a07382a172a1a387a285708387a182a1 box17503_12_gram54_run0_eq (box17503_12_gram54_run8_eq)

def box17503_12_gram54 : Tree 11 := .close 16 0x976297a192a172a1a92121a09276a285a07382a172a1a387a285708387a182a1
private theorem box17503_12_gram54_checked : box17503_12_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram54_run (by decide +kernel)

def box17503_12_gram48 : Tree 11 := .split 4 0x97a1a98484a142a1 8 10 (-174951694146126) box17503_12_gram49 box17503_12_gram54
private theorem box17503_12_gram48_checked : box17503_12_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram48_run box17503_12_gram48_left_eq box17503_12_gram48_right_eq box17503_12_gram49_checked box17503_12_gram54_checked

private def box17503_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram47_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram55_run0 : Option (Grid 11) := box17503_12_gram55_run0Rows.map Grid.ofRows
private theorem box17503_12_gram55_run0_eq : (box17503_12_gram47_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram55_run0 := by decide +kernel

private theorem box17503_12_gram55_run : box17503_12_gram47_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram55_run0 :=
  box17503_12_gram55_run0_eq

private def box17503_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram55_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram55_left : Option (Grid 11) := box17503_12_gram55_leftRows.map Grid.ofRows
private theorem box17503_12_gram55_left_eq : splitChild? row17503Orientation.signs box17503_12_gram55_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram55_left := by decide +kernel

private def box17503_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram55_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram55_right : Option (Grid 11) := box17503_12_gram55_rightRows.map Grid.ofRows
private theorem box17503_12_gram55_right_eq : splitChild? row17503Orientation.signs box17503_12_gram55_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram55_right := by decide +kernel

private theorem box17503_12_gram56_run : box17503_12_gram55_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram55_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram55_left

private def box17503_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram55_left 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram56_left : Option (Grid 11) := box17503_12_gram56_leftRows.map Grid.ofRows
private theorem box17503_12_gram56_left_eq : splitChild? row17503Orientation.signs box17503_12_gram55_left 0 0 1 8 (127412003606019) false = box17503_12_gram56_left := by decide +kernel

private def box17503_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram55_left 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram56_right : Option (Grid 11) := box17503_12_gram56_rightRows.map Grid.ofRows
private theorem box17503_12_gram56_right_eq : splitChild? row17503Orientation.signs box17503_12_gram55_left 0 0 1 8 (127412003606019) true = box17503_12_gram56_right := by decide +kernel

private def box17503_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram56_left.bind (run row17503Orientation.signs 6 0x518390414210408187318031))).map Grid.toRows)
private def box17503_12_gram57_run0 : Option (Grid 11) := box17503_12_gram57_run0Rows.map Grid.ofRows
private theorem box17503_12_gram57_run0_eq : (box17503_12_gram56_left.bind (run row17503Orientation.signs 6 0x518390414210408187318031)) = box17503_12_gram57_run0 := by decide +kernel

private theorem box17503_12_gram57_run : box17503_12_gram56_left.bind (run row17503Orientation.signs 6 0x518390414210408187318031) = box17503_12_gram57_run0 :=
  box17503_12_gram57_run0_eq

private def box17503_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram57_run0 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram57_left : Option (Grid 11) := box17503_12_gram57_leftRows.map Grid.ofRows
private theorem box17503_12_gram57_left_eq : splitChild? row17503Orientation.signs box17503_12_gram57_run0 0 0 1 10 (38253123114217) false = box17503_12_gram57_left := by decide +kernel

private def box17503_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram57_run0 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram57_right : Option (Grid 11) := box17503_12_gram57_rightRows.map Grid.ofRows
private theorem box17503_12_gram57_right_eq : splitChild? row17503Orientation.signs box17503_12_gram57_run0 0 0 1 10 (38253123114217) true = box17503_12_gram57_right := by decide +kernel

private def box17503_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram57_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a2858240a98484a142a1))).map Grid.toRows)
private def box17503_12_gram58_run0 : Option (Grid 11) := box17503_12_gram58_run0Rows.map Grid.ofRows
private theorem box17503_12_gram58_run0_eq : (box17503_12_gram57_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a2858240a98484a142a1)) = box17503_12_gram58_run0 := by decide +kernel

private def box17503_12_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram58_run0.bind (run row17503Orientation.signs 5 0x218021308210321021a9))).map Grid.toRows)
private def box17503_12_gram58_run8 : Option (Grid 11) := box17503_12_gram58_run8Rows.map Grid.ofRows
private theorem box17503_12_gram58_run8_eq : (box17503_12_gram58_run0.bind (run row17503Orientation.signs 5 0x218021308210321021a9)) = box17503_12_gram58_run8 := by decide +kernel

private theorem box17503_12_gram58_run : box17503_12_gram57_left.bind (run row17503Orientation.signs 13 0x218021308210321021a9927697a172a1a2858240a98484a142a1) = box17503_12_gram58_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x218021308210321021a9927697a172a1a2858240a98484a142a1 box17503_12_gram58_run0_eq (box17503_12_gram58_run8_eq)

def box17503_12_gram58 : Tree 11 := .close 13 0x218021308210321021a9927697a172a1a2858240a98484a142a1
private theorem box17503_12_gram58_checked : box17503_12_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram58_run (by decide +kernel)

private def box17503_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram57_right.bind (run row17503Orientation.signs 8 0x75a1518787a575a1518797a175a8a9849184718387a184a142a1))).map Grid.toRows)
private def box17503_12_gram59_run0 : Option (Grid 11) := box17503_12_gram59_run0Rows.map Grid.ofRows
private theorem box17503_12_gram59_run0_eq : (box17503_12_gram57_right.bind (run row17503Orientation.signs 8 0x75a1518787a575a1518797a175a8a9849184718387a184a142a1)) = box17503_12_gram59_run0 := by decide +kernel

private def box17503_12_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram59_run0.bind (run row17503Orientation.signs 5 0x75a1518787a575a15187))).map Grid.toRows)
private def box17503_12_gram59_run8 : Option (Grid 11) := box17503_12_gram59_run8Rows.map Grid.ofRows
private theorem box17503_12_gram59_run8_eq : (box17503_12_gram59_run0.bind (run row17503Orientation.signs 5 0x75a1518787a575a15187)) = box17503_12_gram59_run8 := by decide +kernel

private theorem box17503_12_gram59_run : box17503_12_gram57_right.bind (run row17503Orientation.signs 13 0x75a1518787a575a1518797a175a8a9849184718387a184a142a1) = box17503_12_gram59_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x75a1518787a575a1518797a175a8a9849184718387a184a142a1 box17503_12_gram59_run0_eq (box17503_12_gram59_run8_eq)

private def box17503_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram59_run8 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram59_left : Option (Grid 11) := box17503_12_gram59_leftRows.map Grid.ofRows
private theorem box17503_12_gram59_left_eq : splitChild? row17503Orientation.signs box17503_12_gram59_run8 0 0 8 10 (-187378836967209) false = box17503_12_gram59_left := by decide +kernel

private def box17503_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram59_run8 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram59_right : Option (Grid 11) := box17503_12_gram59_rightRows.map Grid.ofRows
private theorem box17503_12_gram59_right_eq : splitChild? row17503Orientation.signs box17503_12_gram59_run8 0 0 8 10 (-187378836967209) true = box17503_12_gram59_right := by decide +kernel

private def box17503_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram59_left.bind (run row17503Orientation.signs 8 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a951a850a8a9849184908484a190a1a081))).map Grid.toRows)
private def box17503_12_gram60_run0 : Option (Grid 11) := box17503_12_gram60_run0Rows.map Grid.ofRows
private theorem box17503_12_gram60_run0_eq : (box17503_12_gram59_left.bind (run row17503Orientation.signs 8 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a951a850a8a9849184908484a190a1a081)) = box17503_12_gram60_run0 := by decide +kernel

private def box17503_12_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram60_run0.bind (run row17503Orientation.signs 8 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a9))).map Grid.toRows)
private def box17503_12_gram60_run8 : Option (Grid 11) := box17503_12_gram60_run8Rows.map Grid.ofRows
private theorem box17503_12_gram60_run8_eq : (box17503_12_gram60_run0.bind (run row17503Orientation.signs 8 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a9)) = box17503_12_gram60_run8 := by decide +kernel

private def box17503_12_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram60_run8.bind (run row17503Orientation.signs 8 0x8271726121808240612061a921a960a9a6974296927682a5a28561946052))).map Grid.toRows)
private def box17503_12_gram60_run16 : Option (Grid 11) := box17503_12_gram60_run16Rows.map Grid.ofRows
private theorem box17503_12_gram60_run16_eq : (box17503_12_gram60_run8.bind (run row17503Orientation.signs 8 0x8271726121808240612061a921a960a9a6974296927682a5a28561946052)) = box17503_12_gram60_run16 := by decide +kernel

private def box17503_12_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram60_run16.bind (run row17503Orientation.signs 7 0x8271726121808240612061a921a9))).map Grid.toRows)
private def box17503_12_gram60_run24 : Option (Grid 11) := box17503_12_gram60_run24Rows.map Grid.ofRows
private theorem box17503_12_gram60_run24_eq : (box17503_12_gram60_run16.bind (run row17503Orientation.signs 7 0x8271726121808240612061a921a9)) = box17503_12_gram60_run24 := by decide +kernel

private theorem box17503_12_gram60_run : box17503_12_gram59_left.bind (run row17503Orientation.signs 31 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a951a850a8a9849184908484a190a1a081) = box17503_12_gram60_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a951a850a8a9849184908484a190a1a081 box17503_12_gram60_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a9 box17503_12_gram60_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8271726121808240612061a921a960a9a6974296927682a5a28561946052 box17503_12_gram60_run16_eq (box17503_12_gram60_run24_eq)))

def box17503_12_gram60 : Tree 11 := .close 31 0x8271726121808240612061a921a960a9a6974296927682a5a2856194605297a192a1a251725142a0a980824064a951a850a8a9849184908484a190a1a081
private theorem box17503_12_gram60_checked : box17503_12_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram60_run (by decide +kernel)

private def box17503_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram59_right.bind (run row17503Orientation.signs 8 0x9276728575a192a18271a2512180215051a850a8518750a287a1a081))).map Grid.toRows)
private def box17503_12_gram61_run0 : Option (Grid 11) := box17503_12_gram61_run0Rows.map Grid.ofRows
private theorem box17503_12_gram61_run0_eq : (box17503_12_gram59_right.bind (run row17503Orientation.signs 8 0x9276728575a192a18271a2512180215051a850a8518750a287a1a081)) = box17503_12_gram61_run0 := by decide +kernel

private def box17503_12_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram61_run0.bind (run row17503Orientation.signs 6 0x9276728575a192a18271a251))).map Grid.toRows)
private def box17503_12_gram61_run8 : Option (Grid 11) := box17503_12_gram61_run8Rows.map Grid.ofRows
private theorem box17503_12_gram61_run8_eq : (box17503_12_gram61_run0.bind (run row17503Orientation.signs 6 0x9276728575a192a18271a251)) = box17503_12_gram61_run8 := by decide +kernel

private theorem box17503_12_gram61_run : box17503_12_gram59_right.bind (run row17503Orientation.signs 14 0x9276728575a192a18271a2512180215051a850a8518750a287a1a081) = box17503_12_gram61_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9276728575a192a18271a2512180215051a850a8518750a287a1a081 box17503_12_gram61_run0_eq (box17503_12_gram61_run8_eq)

def box17503_12_gram61 : Tree 11 := .close 14 0x9276728575a192a18271a2512180215051a850a8518750a287a1a081
private theorem box17503_12_gram61_checked : box17503_12_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram61_run (by decide +kernel)

def box17503_12_gram59 : Tree 11 := .split 13 0x75a1518787a575a1518797a175a8a9849184718387a184a142a1 8 10 (-187378836967209) box17503_12_gram60 box17503_12_gram61
private theorem box17503_12_gram59_checked : box17503_12_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram59_run box17503_12_gram59_left_eq box17503_12_gram59_right_eq box17503_12_gram60_checked box17503_12_gram61_checked

def box17503_12_gram57 : Tree 11 := .split 6 0x518390414210408187318031 1 10 (38253123114217) box17503_12_gram58 box17503_12_gram59
private theorem box17503_12_gram57_checked : box17503_12_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram57_run box17503_12_gram57_left_eq box17503_12_gram57_right_eq box17503_12_gram58_checked box17503_12_gram59_checked

private def box17503_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram56_right.bind (run row17503Orientation.signs 8 0xa9809081a041403190a14381a9849184908384a19381a0818031))).map Grid.toRows)
private def box17503_12_gram62_run0 : Option (Grid 11) := box17503_12_gram62_run0Rows.map Grid.ofRows
private theorem box17503_12_gram62_run0_eq : (box17503_12_gram56_right.bind (run row17503Orientation.signs 8 0xa9809081a041403190a14381a9849184908384a19381a0818031)) = box17503_12_gram62_run0 := by decide +kernel

private def box17503_12_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram62_run0.bind (run row17503Orientation.signs 5 0xa9809081a041403190a1))).map Grid.toRows)
private def box17503_12_gram62_run8 : Option (Grid 11) := box17503_12_gram62_run8Rows.map Grid.ofRows
private theorem box17503_12_gram62_run8_eq : (box17503_12_gram62_run0.bind (run row17503Orientation.signs 5 0xa9809081a041403190a1)) = box17503_12_gram62_run8 := by decide +kernel

private theorem box17503_12_gram62_run : box17503_12_gram56_right.bind (run row17503Orientation.signs 13 0xa9809081a041403190a14381a9849184908384a19381a0818031) = box17503_12_gram62_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa9809081a041403190a14381a9849184908384a19381a0818031 box17503_12_gram62_run0_eq (box17503_12_gram62_run8_eq)

private def box17503_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram62_run8 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram62_left : Option (Grid 11) := box17503_12_gram62_leftRows.map Grid.ofRows
private theorem box17503_12_gram62_left_eq : splitChild? row17503Orientation.signs box17503_12_gram62_run8 0 0 1 10 (38253123114217) false = box17503_12_gram62_left := by decide +kernel

private def box17503_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram62_run8 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram62_right : Option (Grid 11) := box17503_12_gram62_rightRows.map Grid.ofRows
private theorem box17503_12_gram62_right_eq : splitChild? row17503Orientation.signs box17503_12_gram62_run8 0 0 1 10 (38253123114217) true = box17503_12_gram62_right := by decide +kernel

private def box17503_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram62_left.bind (run row17503Orientation.signs 7 0x619464a95183a98053a890a1a341))).map Grid.toRows)
private def box17503_12_gram63_run0 : Option (Grid 11) := box17503_12_gram63_run0Rows.map Grid.ofRows
private theorem box17503_12_gram63_run0_eq : (box17503_12_gram62_left.bind (run row17503Orientation.signs 7 0x619464a95183a98053a890a1a341)) = box17503_12_gram63_run0 := by decide +kernel

private theorem box17503_12_gram63_run : box17503_12_gram62_left.bind (run row17503Orientation.signs 7 0x619464a95183a98053a890a1a341) = box17503_12_gram63_run0 :=
  box17503_12_gram63_run0_eq

private def box17503_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram63_run0 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram63_left : Option (Grid 11) := box17503_12_gram63_leftRows.map Grid.ofRows
private theorem box17503_12_gram63_left_eq : splitChild? row17503Orientation.signs box17503_12_gram63_run0 0 0 8 10 (-187378836967209) false = box17503_12_gram63_left := by decide +kernel

private def box17503_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram63_run0 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram63_right : Option (Grid 11) := box17503_12_gram63_rightRows.map Grid.ofRows
private theorem box17503_12_gram63_right_eq : splitChild? row17503Orientation.signs box17503_12_gram63_run0 0 0 8 10 (-187378836967209) true = box17503_12_gram63_right := by decide +kernel

private def box17503_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram63_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a850a8a697918497a184a1a980))).map Grid.toRows)
private def box17503_12_gram64_run0 : Option (Grid 11) := box17503_12_gram64_run0Rows.map Grid.ofRows
private theorem box17503_12_gram64_run0_eq : (box17503_12_gram63_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a850a8a697918497a184a1a980)) = box17503_12_gram64_run0 := by decide +kernel

private def box17503_12_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram64_run0.bind (run row17503Orientation.signs 4 0x605265a160a1a671))).map Grid.toRows)
private def box17503_12_gram64_run8 : Option (Grid 11) := box17503_12_gram64_run8Rows.map Grid.ofRows
private theorem box17503_12_gram64_run8_eq : (box17503_12_gram64_run0.bind (run row17503Orientation.signs 4 0x605265a160a1a671)) = box17503_12_gram64_run8 := by decide +kernel

private theorem box17503_12_gram64_run : box17503_12_gram63_left.bind (run row17503Orientation.signs 12 0x605265a160a1a67161a951a850a8a697918497a184a1a980) = box17503_12_gram64_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x605265a160a1a67161a951a850a8a697918497a184a1a980 box17503_12_gram64_run0_eq (box17503_12_gram64_run8_eq)

def box17503_12_gram64 : Tree 11 := .close 12 0x605265a160a1a67161a951a850a8a697918497a184a1a980
private theorem box17503_12_gram64_checked : box17503_12_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram64_run (by decide +kernel)

private def box17503_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram63_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25151a8))).map Grid.toRows)
private def box17503_12_gram65_run0 : Option (Grid 11) := box17503_12_gram65_run0Rows.map Grid.ofRows
private theorem box17503_12_gram65_run0_eq : (box17503_12_gram63_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25151a8)) = box17503_12_gram65_run0 := by decide +kernel

private def box17503_12_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram65_run0.bind (run row17503Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box17503_12_gram65_run8 : Option (Grid 11) := box17503_12_gram65_run8Rows.map Grid.ofRows
private theorem box17503_12_gram65_run8_eq : (box17503_12_gram65_run0.bind (run row17503Orientation.signs 2 0x21802130)) = box17503_12_gram65_run8 := by decide +kernel

private theorem box17503_12_gram65_run : box17503_12_gram63_right.bind (run row17503Orientation.signs 10 0x218021308210321021a9927697a172a1a25151a8) = box17503_12_gram65_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x218021308210321021a9927697a172a1a25151a8 box17503_12_gram65_run0_eq (box17503_12_gram65_run8_eq)

def box17503_12_gram65 : Tree 11 := .close 10 0x218021308210321021a9927697a172a1a25151a8
private theorem box17503_12_gram65_checked : box17503_12_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram65_run (by decide +kernel)

def box17503_12_gram63 : Tree 11 := .split 7 0x619464a95183a98053a890a1a341 8 10 (-187378836967209) box17503_12_gram64 box17503_12_gram65
private theorem box17503_12_gram63_checked : box17503_12_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram63_run box17503_12_gram63_left_eq box17503_12_gram63_right_eq box17503_12_gram64_checked box17503_12_gram65_checked

private def box17503_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram62_right.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a190a1a9809184908484a190a140a1a081))).map Grid.toRows)
private def box17503_12_gram66_run0 : Option (Grid 11) := box17503_12_gram66_run0Rows.map Grid.ofRows
private theorem box17503_12_gram66_run0_eq : (box17503_12_gram62_right.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a190a1a9809184908484a190a140a1a081)) = box17503_12_gram66_run0 := by decide +kernel

private def box17503_12_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram66_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a1))).map Grid.toRows)
private def box17503_12_gram66_run8 : Option (Grid 11) := box17503_12_gram66_run8Rows.map Grid.ofRows
private theorem box17503_12_gram66_run8_eq : (box17503_12_gram66_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a1)) = box17503_12_gram66_run8 := by decide +kernel

private def box17503_12_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram66_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a697))).map Grid.toRows)
private def box17503_12_gram66_run16 : Option (Grid 11) := box17503_12_gram66_run16Rows.map Grid.ofRows
private theorem box17503_12_gram66_run16_eq : (box17503_12_gram66_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a697)) = box17503_12_gram66_run16 := by decide +kernel

private def box17503_12_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram66_run16.bind (run row17503Orientation.signs 4 0xa085506265a160a1))).map Grid.toRows)
private def box17503_12_gram66_run24 : Option (Grid 11) := box17503_12_gram66_run24Rows.map Grid.ofRows
private theorem box17503_12_gram66_run24_eq : (box17503_12_gram66_run16.bind (run row17503Orientation.signs 4 0xa085506265a160a1)) = box17503_12_gram66_run24 := by decide +kernel

private theorem box17503_12_gram66_run : box17503_12_gram62_right.bind (run row17503Orientation.signs 28 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a190a1a9809184908484a190a140a1a081) = box17503_12_gram66_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a190a1a9809184908484a190a140a1a081 box17503_12_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a1 box17503_12_gram66_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa085506265a160a1a67161a95183a67161a953a850a8a697 box17503_12_gram66_run16_eq (box17503_12_gram66_run24_eq)))

def box17503_12_gram66 : Tree 11 := .close 28 0xa085506265a160a1a67161a95183a67161a953a850a8a69797a6619497a1a341a98064a9a69797a190a1a9809184908484a190a140a1a081
private theorem box17503_12_gram66_checked : box17503_12_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram66_run (by decide +kernel)

def box17503_12_gram62 : Tree 11 := .split 13 0xa9809081a041403190a14381a9849184908384a19381a0818031 1 10 (38253123114217) box17503_12_gram63 box17503_12_gram66
private theorem box17503_12_gram62_checked : box17503_12_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram62_run box17503_12_gram62_left_eq box17503_12_gram62_right_eq box17503_12_gram63_checked box17503_12_gram66_checked

def box17503_12_gram56 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram57 box17503_12_gram62
private theorem box17503_12_gram56_checked : box17503_12_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram56_run box17503_12_gram56_left_eq box17503_12_gram56_right_eq box17503_12_gram57_checked box17503_12_gram62_checked

private def box17503_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram55_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_12_gram67_run0 : Option (Grid 11) := box17503_12_gram67_run0Rows.map Grid.ofRows
private theorem box17503_12_gram67_run0_eq : (box17503_12_gram55_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_12_gram67_run0 := by decide +kernel

private theorem box17503_12_gram67_run : box17503_12_gram55_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_12_gram67_run0 :=
  box17503_12_gram67_run0_eq

private def box17503_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram67_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram67_left : Option (Grid 11) := box17503_12_gram67_leftRows.map Grid.ofRows
private theorem box17503_12_gram67_left_eq : splitChild? row17503Orientation.signs box17503_12_gram67_run0 0 0 1 8 (127412003606019) false = box17503_12_gram67_left := by decide +kernel

private def box17503_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram67_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram67_right : Option (Grid 11) := box17503_12_gram67_rightRows.map Grid.ofRows
private theorem box17503_12_gram67_right_eq : splitChild? row17503Orientation.signs box17503_12_gram67_run0 0 0 1 8 (127412003606019) true = box17503_12_gram67_right := by decide +kernel

private def box17503_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram67_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a28121802130321021a882a5a285918484a182a1a9818031))).map Grid.toRows)
private def box17503_12_gram68_run0 : Option (Grid 11) := box17503_12_gram68_run0Rows.map Grid.ofRows
private theorem box17503_12_gram68_run0_eq : (box17503_12_gram67_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a28121802130321021a882a5a285918484a182a1a9818031)) = box17503_12_gram68_run0 := by decide +kernel

private def box17503_12_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram68_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a281218021303210))).map Grid.toRows)
private def box17503_12_gram68_run8 : Option (Grid 11) := box17503_12_gram68_run8Rows.map Grid.ofRows
private theorem box17503_12_gram68_run8_eq : (box17503_12_gram68_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a281218021303210)) = box17503_12_gram68_run8 := by decide +kernel

private def box17503_12_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram68_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_12_gram68_run16 : Option (Grid 11) := box17503_12_gram68_run16Rows.map Grid.ofRows
private theorem box17503_12_gram68_run16_eq : (box17503_12_gram68_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_12_gram68_run16 := by decide +kernel

private theorem box17503_12_gram68_run : box17503_12_gram67_left.bind (run row17503Orientation.signs 17 0x9276976297a192a172a1a28121802130321021a882a5a285918484a182a1a9818031) = box17503_12_gram68_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9276976297a192a172a1a28121802130321021a882a5a285918484a182a1a9818031 box17503_12_gram68_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976297a192a172a1a281218021303210 box17503_12_gram68_run8_eq (box17503_12_gram68_run16_eq))

def box17503_12_gram68 : Tree 11 := .close 17 0x9276976297a192a172a1a28121802130321021a882a5a285918484a182a1a9818031
private theorem box17503_12_gram68_checked : box17503_12_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram68_run (by decide +kernel)

private def box17503_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram67_right.bind (run row17503Orientation.signs 8 0x875375a151a8518353a8a381a34143818031))).map Grid.toRows)
private def box17503_12_gram69_run0 : Option (Grid 11) := box17503_12_gram69_run0Rows.map Grid.ofRows
private theorem box17503_12_gram69_run0_eq : (box17503_12_gram67_right.bind (run row17503Orientation.signs 8 0x875375a151a8518353a8a381a34143818031)) = box17503_12_gram69_run0 := by decide +kernel

private def box17503_12_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram69_run0.bind (run row17503Orientation.signs 1 0x8753))).map Grid.toRows)
private def box17503_12_gram69_run8 : Option (Grid 11) := box17503_12_gram69_run8Rows.map Grid.ofRows
private theorem box17503_12_gram69_run8_eq : (box17503_12_gram69_run0.bind (run row17503Orientation.signs 1 0x8753)) = box17503_12_gram69_run8 := by decide +kernel

private theorem box17503_12_gram69_run : box17503_12_gram67_right.bind (run row17503Orientation.signs 9 0x875375a151a8518353a8a381a34143818031) = box17503_12_gram69_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x875375a151a8518353a8a381a34143818031 box17503_12_gram69_run0_eq (box17503_12_gram69_run8_eq)

private def box17503_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram69_run8 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram69_left : Option (Grid 11) := box17503_12_gram69_leftRows.map Grid.ofRows
private theorem box17503_12_gram69_left_eq : splitChild? row17503Orientation.signs box17503_12_gram69_run8 0 0 1 10 (38253123114217) false = box17503_12_gram69_left := by decide +kernel

private def box17503_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram69_run8 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram69_right : Option (Grid 11) := box17503_12_gram69_rightRows.map Grid.ofRows
private theorem box17503_12_gram69_right_eq : splitChild? row17503Orientation.signs box17503_12_gram69_run8 0 0 1 10 (38253123114217) true = box17503_12_gram69_right := by decide +kernel

private def box17503_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram69_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a59184708387a175a184a1a981a381a081))).map Grid.toRows)
private def box17503_12_gram70_run0 : Option (Grid 11) := box17503_12_gram70_run0Rows.map Grid.ofRows
private theorem box17503_12_gram70_run0_eq : (box17503_12_gram69_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a59184708387a175a184a1a981a381a081)) = box17503_12_gram70_run0 := by decide +kernel

private def box17503_12_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram70_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a5))).map Grid.toRows)
private def box17503_12_gram70_run8 : Option (Grid 11) := box17503_12_gram70_run8Rows.map Grid.ofRows
private theorem box17503_12_gram70_run8_eq : (box17503_12_gram70_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a5)) = box17503_12_gram70_run8 := by decide +kernel

private def box17503_12_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram70_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285))).map Grid.toRows)
private def box17503_12_gram70_run16 : Option (Grid 11) := box17503_12_gram70_run16Rows.map Grid.ofRows
private theorem box17503_12_gram70_run16_eq : (box17503_12_gram70_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285)) = box17503_12_gram70_run16 := by decide +kernel

private def box17503_12_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram70_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a172a1a251))).map Grid.toRows)
private def box17503_12_gram70_run24 : Option (Grid 11) := box17503_12_gram70_run24Rows.map Grid.ofRows
private theorem box17503_12_gram70_run24_eq : (box17503_12_gram70_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a172a1a251)) = box17503_12_gram70_run24 := by decide +kernel

private theorem box17503_12_gram70_run : box17503_12_gram69_left.bind (run row17503Orientation.signs 30 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a59184708387a175a184a1a981a381a081) = box17503_12_gram70_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a59184708387a175a184a1a981a381a081 box17503_12_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a5 box17503_12_gram70_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285 box17503_12_gram70_run16_eq (box17503_12_gram70_run24_eq)))

def box17503_12_gram70 : Tree 11 := .close 30 0x21a77296a28592a172a1a25182a02130321021a95187927682a5a285a07397a175a182a172a1a251518787a59184708387a175a184a1a981a381a081
private theorem box17503_12_gram70_checked : box17503_12_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram70_run (by decide +kernel)

private def box17503_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram69_right.bind (run row17503Orientation.signs 8 0x90839381a251518787a5918487a175a184a1))).map Grid.toRows)
private def box17503_12_gram71_run0 : Option (Grid 11) := box17503_12_gram71_run0Rows.map Grid.ofRows
private theorem box17503_12_gram71_run0_eq : (box17503_12_gram69_right.bind (run row17503Orientation.signs 8 0x90839381a251518787a5918487a175a184a1)) = box17503_12_gram71_run0 := by decide +kernel

private def box17503_12_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram71_run0.bind (run row17503Orientation.signs 1 0x9083))).map Grid.toRows)
private def box17503_12_gram71_run8 : Option (Grid 11) := box17503_12_gram71_run8Rows.map Grid.ofRows
private theorem box17503_12_gram71_run8_eq : (box17503_12_gram71_run0.bind (run row17503Orientation.signs 1 0x9083)) = box17503_12_gram71_run8 := by decide +kernel

private theorem box17503_12_gram71_run : box17503_12_gram69_right.bind (run row17503Orientation.signs 9 0x90839381a251518787a5918487a175a184a1) = box17503_12_gram71_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90839381a251518787a5918487a175a184a1 box17503_12_gram71_run0_eq (box17503_12_gram71_run8_eq)

private def box17503_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram71_run8 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram71_left : Option (Grid 11) := box17503_12_gram71_leftRows.map Grid.ofRows
private theorem box17503_12_gram71_left_eq : splitChild? row17503Orientation.signs box17503_12_gram71_run8 0 0 8 10 (-162524551325044) false = box17503_12_gram71_left := by decide +kernel

private def box17503_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram71_run8 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram71_right : Option (Grid 11) := box17503_12_gram71_rightRows.map Grid.ofRows
private theorem box17503_12_gram71_right_eq : splitChild? row17503Orientation.signs box17503_12_gram71_run8 0 0 8 10 (-162524551325044) true = box17503_12_gram71_right := by decide +kernel

private def box17503_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram71_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a597a172a1a25121a0a98051a89184908484a140a1a081))).map Grid.toRows)
private def box17503_12_gram72_run0 : Option (Grid 11) := box17503_12_gram72_run0Rows.map Grid.ofRows
private theorem box17503_12_gram72_run0_eq : (box17503_12_gram71_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a597a172a1a25121a0a98051a89184908484a140a1a081)) = box17503_12_gram72_run0 := by decide +kernel

private def box17503_12_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram72_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a597a172a1a251))).map Grid.toRows)
private def box17503_12_gram72_run8 : Option (Grid 11) := box17503_12_gram72_run8Rows.map Grid.ofRows
private theorem box17503_12_gram72_run8_eq : (box17503_12_gram72_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a597a172a1a251)) = box17503_12_gram72_run8 := by decide +kernel

private def box17503_12_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram72_run8.bind (run row17503Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box17503_12_gram72_run16 : Option (Grid 11) := box17503_12_gram72_run16Rows.map Grid.ofRows
private theorem box17503_12_gram72_run16_eq : (box17503_12_gram72_run8.bind (run row17503Orientation.signs 2 0x21802130)) = box17503_12_gram72_run16 := by decide +kernel

private theorem box17503_12_gram72_run : box17503_12_gram71_left.bind (run row17503Orientation.signs 18 0x218021308210321021a9927682a597a172a1a25121a0a98051a89184908484a140a1a081) = box17503_12_gram72_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x218021308210321021a9927682a597a172a1a25121a0a98051a89184908484a140a1a081 box17503_12_gram72_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x218021308210321021a9927682a597a172a1a251 box17503_12_gram72_run8_eq (box17503_12_gram72_run16_eq))

def box17503_12_gram72 : Tree 11 := .close 18 0x218021308210321021a9927682a597a172a1a25121a0a98051a89184908484a140a1a081
private theorem box17503_12_gram72_checked : box17503_12_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram72_run (by decide +kernel)

private def box17503_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram71_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a285a98482a1a081))).map Grid.toRows)
private def box17503_12_gram73_run0 : Option (Grid 11) := box17503_12_gram73_run0Rows.map Grid.ofRows
private theorem box17503_12_gram73_run0_eq : (box17503_12_gram71_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a285a98482a1a081)) = box17503_12_gram73_run0 := by decide +kernel

private def box17503_12_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram73_run0.bind (run row17503Orientation.signs 6 0x312021a932a8927682a572a5))).map Grid.toRows)
private def box17503_12_gram73_run8 : Option (Grid 11) := box17503_12_gram73_run8Rows.map Grid.ofRows
private theorem box17503_12_gram73_run8_eq : (box17503_12_gram73_run0.bind (run row17503Orientation.signs 6 0x312021a932a8927682a572a5)) = box17503_12_gram73_run8 := by decide +kernel

private theorem box17503_12_gram73_run : box17503_12_gram71_right.bind (run row17503Orientation.signs 14 0x312021a932a8927682a572a5a28597a175a182a0a285a98482a1a081) = box17503_12_gram73_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a572a5a28597a175a182a0a285a98482a1a081 box17503_12_gram73_run0_eq (box17503_12_gram73_run8_eq)

def box17503_12_gram73 : Tree 11 := .close 14 0x312021a932a8927682a572a5a28597a175a182a0a285a98482a1a081
private theorem box17503_12_gram73_checked : box17503_12_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram73_run (by decide +kernel)

def box17503_12_gram71 : Tree 11 := .split 9 0x90839381a251518787a5918487a175a184a1 8 10 (-162524551325044) box17503_12_gram72 box17503_12_gram73
private theorem box17503_12_gram71_checked : box17503_12_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram71_run box17503_12_gram71_left_eq box17503_12_gram71_right_eq box17503_12_gram72_checked box17503_12_gram73_checked

def box17503_12_gram69 : Tree 11 := .split 9 0x875375a151a8518353a8a381a34143818031 1 10 (38253123114217) box17503_12_gram70 box17503_12_gram71
private theorem box17503_12_gram69_checked : box17503_12_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram69_run box17503_12_gram69_left_eq box17503_12_gram69_right_eq box17503_12_gram70_checked box17503_12_gram71_checked

def box17503_12_gram67 : Tree 11 := .split 1 0x75a8 1 8 (127412003606019) box17503_12_gram68 box17503_12_gram69
private theorem box17503_12_gram67_checked : box17503_12_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram67_run box17503_12_gram67_left_eq box17503_12_gram67_right_eq box17503_12_gram68_checked box17503_12_gram69_checked

def box17503_12_gram55 : Tree 11 := .split 1 0xa041 8 10 (-174951694146126) box17503_12_gram56 box17503_12_gram67
private theorem box17503_12_gram55_checked : box17503_12_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram55_run box17503_12_gram55_left_eq box17503_12_gram55_right_eq box17503_12_gram56_checked box17503_12_gram67_checked

def box17503_12_gram47 : Tree 11 := .split 1 0x4081 1 10 (25825980293135) box17503_12_gram48 box17503_12_gram55
theorem box17503_12_gram47_checked : box17503_12_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram47_run box17503_12_gram47_left_eq box17503_12_gram47_right_eq box17503_12_gram48_checked box17503_12_gram55_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
