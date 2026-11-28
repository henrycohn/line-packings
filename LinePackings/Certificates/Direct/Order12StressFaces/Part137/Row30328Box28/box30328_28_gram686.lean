module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram685_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram686_run0 : Option (Grid 12) := box30328_28_gram686_run0Rows.map Grid.ofRows
private theorem box30328_28_gram686_run0_eq : (box30328_28_gram685_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram686_run0 := by decide +kernel

private theorem box30328_28_gram686_run : box30328_28_gram685_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram686_run0 :=
  box30328_28_gram686_run0_eq

private def box30328_28_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram686_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram686_left : Option (Grid 12) := box30328_28_gram686_leftRows.map Grid.ofRows
private theorem box30328_28_gram686_left_eq : splitChild? row30328Orientation.signs box30328_28_gram686_run0 0 0 0 7 (141507325715165) false = box30328_28_gram686_left := by decide +kernel

private def box30328_28_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram686_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram686_right : Option (Grid 12) := box30328_28_gram686_rightRows.map Grid.ofRows
private theorem box30328_28_gram686_right_eq : splitChild? row30328Orientation.signs box30328_28_gram686_run0 0 0 0 7 (141507325715165) true = box30328_28_gram686_right := by decide +kernel

private def box30328_28_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram686_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_28_gram687_run0 : Option (Grid 12) := box30328_28_gram687_run0Rows.map Grid.ofRows
private theorem box30328_28_gram687_run0_eq : (box30328_28_gram686_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_28_gram687_run0 := by decide +kernel

private theorem box30328_28_gram687_run : box30328_28_gram686_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_28_gram687_run0 :=
  box30328_28_gram687_run0_eq

private def box30328_28_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram687_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram687_left : Option (Grid 12) := box30328_28_gram687_leftRows.map Grid.ofRows
private theorem box30328_28_gram687_left_eq : splitChild? row30328Orientation.signs box30328_28_gram687_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram687_left := by decide +kernel

private def box30328_28_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram687_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram687_right : Option (Grid 12) := box30328_28_gram687_rightRows.map Grid.ofRows
private theorem box30328_28_gram687_right_eq : splitChild? row30328Orientation.signs box30328_28_gram687_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram687_right := by decide +kernel

private def box30328_28_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram687_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram688_run0 : Option (Grid 12) := box30328_28_gram688_run0Rows.map Grid.ofRows
private theorem box30328_28_gram688_run0_eq : (box30328_28_gram687_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75)) = box30328_28_gram688_run0 := by decide +kernel

private theorem box30328_28_gram688_run : box30328_28_gram687_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75) = box30328_28_gram688_run0 :=
  box30328_28_gram688_run0_eq

private def box30328_28_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram688_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram688_left : Option (Grid 12) := box30328_28_gram688_leftRows.map Grid.ofRows
private theorem box30328_28_gram688_left_eq : splitChild? row30328Orientation.signs box30328_28_gram688_run0 0 0 0 5 (130234429369519) false = box30328_28_gram688_left := by decide +kernel

private def box30328_28_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram688_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram688_right : Option (Grid 12) := box30328_28_gram688_rightRows.map Grid.ofRows
private theorem box30328_28_gram688_right_eq : splitChild? row30328Orientation.signs box30328_28_gram688_run0 0 0 0 5 (130234429369519) true = box30328_28_gram688_right := by decide +kernel

private def box30328_28_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram688_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_28_gram689_run0 : Option (Grid 12) := box30328_28_gram689_run0Rows.map Grid.ofRows
private theorem box30328_28_gram689_run0_eq : (box30328_28_gram688_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_28_gram689_run0 := by decide +kernel

private theorem box30328_28_gram689_run : box30328_28_gram688_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_28_gram689_run0 :=
  box30328_28_gram689_run0_eq

private def box30328_28_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram689_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram689_left : Option (Grid 12) := box30328_28_gram689_leftRows.map Grid.ofRows
private theorem box30328_28_gram689_left_eq : splitChild? row30328Orientation.signs box30328_28_gram689_run0 0 0 0 7 (130234429369519) false = box30328_28_gram689_left := by decide +kernel

private def box30328_28_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram689_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram689_right : Option (Grid 12) := box30328_28_gram689_rightRows.map Grid.ofRows
private theorem box30328_28_gram689_right_eq : splitChild? row30328Orientation.signs box30328_28_gram689_run0 0 0 0 7 (130234429369519) true = box30328_28_gram689_right := by decide +kernel

private def box30328_28_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram689_left.bind (run row30328Orientation.signs 32 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a072a063705310b2103210b073a3723172a072b3a072a032a071a5b073a372a172a0726072b052b271b3a072a03270312071a5a372a172a07272a0327072507120))).map Grid.toRows)
private def box30328_28_gram690_run0 : Option (Grid 12) := box30328_28_gram690_run0Rows.map Grid.ofRows
private theorem box30328_28_gram690_run0_eq : (box30328_28_gram689_left.bind (run row30328Orientation.signs 32 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a072a063705310b2103210b073a3723172a072b3a072a032a071a5b073a372a172a0726072b052b271b3a072a03270312071a5a372a172a07272a0327072507120)) = box30328_28_gram690_run0 := by decide +kernel

private def box30328_28_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram690_run0.bind (run row30328Orientation.signs 32 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a0))).map Grid.toRows)
private def box30328_28_gram690_run32 : Option (Grid 12) := box30328_28_gram690_run32Rows.map Grid.ofRows
private theorem box30328_28_gram690_run32_eq : (box30328_28_gram690_run0.bind (run row30328Orientation.signs 32 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a0)) = box30328_28_gram690_run32 := by decide +kernel

private def box30328_28_gram690_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram690_run32.bind (run row30328Orientation.signs 18 0x65838563865353826370327072607620652063b882766073726386538253873265328730))).map Grid.toRows)
private def box30328_28_gram690_run64 : Option (Grid 12) := box30328_28_gram690_run64Rows.map Grid.ofRows
private theorem box30328_28_gram690_run64_eq : (box30328_28_gram690_run32.bind (run row30328Orientation.signs 18 0x65838563865353826370327072607620652063b882766073726386538253873265328730)) = box30328_28_gram690_run64 := by decide +kernel

private theorem box30328_28_gram690_run : box30328_28_gram689_left.bind (run row30328Orientation.signs 82 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a072a063705310b2103210b073a3723172a072b3a072a032a071a5b073a372a172a0726072b052b271b3a072a03270312071a5a372a172a07272a0327072507120) = box30328_28_gram690_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a072a063705310b2103210b073a3723172a072b3a072a032a071a5b073a372a172a0726072b052b271b3a072a03270312071a5a372a172a07272a0327072507120 box30328_28_gram690_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a0 box30328_28_gram690_run32_eq (box30328_28_gram690_run64_eq))

def box30328_28_gram690 : Tree 12 := .close 82 0x65838563865353826370327072607620652063b882766073726386538253873265328730321063b882b680b686538230531063b8807387533172865053b7b07380738753657265b0b370321053b7b0736072b052b3a0b210b073a3723172a072b052b3a072a063705310b2103210b073a3723172a072b3a072a032a071a5b073a372a172a0726072b052b271b3a072a03270312071a5a372a172a07272a0327072507120
private theorem box30328_28_gram690_checked : box30328_28_gram690.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram689_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram690_run (by decide +kernel)

private def box30328_28_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram689_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b68653825365b063708650315082305320b210321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b05272a0a12071203120b210b2a7b0a5a0738073a0726072327072507230))).map Grid.toRows)
private def box30328_28_gram691_run0 : Option (Grid 12) := box30328_28_gram691_run0Rows.map Grid.ofRows
private theorem box30328_28_gram691_run0_eq : (box30328_28_gram689_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b68653825365b063708650315082305320b210321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b05272a0a12071203120b210b2a7b0a5a0738073a0726072327072507230)) = box30328_28_gram691_run0 := by decide +kernel

private def box30328_28_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram691_run0.bind (run row30328Orientation.signs 16 0x865353826372763285326532321063b882b68653825365b06370865031508230))).map Grid.toRows)
private def box30328_28_gram691_run32 : Option (Grid 12) := box30328_28_gram691_run32Rows.map Grid.ofRows
private theorem box30328_28_gram691_run32_eq : (box30328_28_gram691_run0.bind (run row30328Orientation.signs 16 0x865353826372763285326532321063b882b68653825365b06370865031508230)) = box30328_28_gram691_run32 := by decide +kernel

private theorem box30328_28_gram691_run : box30328_28_gram689_right.bind (run row30328Orientation.signs 48 0x865353826372763285326532321063b882b68653825365b063708650315082305320b210321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b05272a0a12071203120b210b2a7b0a5a0738073a0726072327072507230) = box30328_28_gram691_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x865353826372763285326532321063b882b68653825365b063708650315082305320b210321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b05272a0a12071203120b210b2a7b0a5a0738073a0726072327072507230 box30328_28_gram691_run0_eq (box30328_28_gram691_run32_eq)

def box30328_28_gram691 : Tree 12 := .close 48 0x865353826372763285326532321063b882b68653825365b063708650315082305320b210321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b05272a0a12071203120b210b2a7b0a5a0738073a0726072327072507230
private theorem box30328_28_gram691_checked : box30328_28_gram691.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram689_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram691_run (by decide +kernel)

def box30328_28_gram689 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (130234429369519) box30328_28_gram690 box30328_28_gram691
private theorem box30328_28_gram689_checked : box30328_28_gram689.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram688_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram689_run box30328_28_gram689_left_eq box30328_28_gram689_right_eq box30328_28_gram690_checked box30328_28_gram691_checked

private def box30328_28_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram688_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_28_gram692_run0 : Option (Grid 12) := box30328_28_gram692_run0Rows.map Grid.ofRows
private theorem box30328_28_gram692_run0_eq : (box30328_28_gram688_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_28_gram692_run0 := by decide +kernel

private theorem box30328_28_gram692_run : box30328_28_gram688_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_28_gram692_run0 :=
  box30328_28_gram692_run0_eq

private def box30328_28_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram692_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram692_left : Option (Grid 12) := box30328_28_gram692_leftRows.map Grid.ofRows
private theorem box30328_28_gram692_left_eq : splitChild? row30328Orientation.signs box30328_28_gram692_run0 0 0 0 7 (130234429369519) false = box30328_28_gram692_left := by decide +kernel

private def box30328_28_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram692_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram692_right : Option (Grid 12) := box30328_28_gram692_rightRows.map Grid.ofRows
private theorem box30328_28_gram692_right_eq : splitChild? row30328Orientation.signs box30328_28_gram692_run0 0 0 0 7 (130234429369519) true = box30328_28_gram692_right := by decide +kernel

private def box30328_28_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram692_left.bind (run row30328Orientation.signs 32 0x53b7b073b052b3a0b2a05310b073b052b3a0b2a0b073a372a1723172a072b0526052b3a0b2a072a032a0b0736572a372a072b052b3a0b2a072a032a0b073a072b052b3a0b2a072a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a0a0723270725071203120))).map Grid.toRows)
private def box30328_28_gram693_run0 : Option (Grid 12) := box30328_28_gram693_run0Rows.map Grid.ofRows
private theorem box30328_28_gram693_run0_eq : (box30328_28_gram692_left.bind (run row30328Orientation.signs 32 0x53b7b073b052b3a0b2a05310b073b052b3a0b2a0b073a372a1723172a072b0526052b3a0b2a072a032a0b0736572a372a072b052b3a0b2a072a032a0b073a072b052b3a0b2a072a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a0a0723270725071203120)) = box30328_28_gram693_run0 := by decide +kernel

private def box30328_28_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram693_run0.bind (run row30328Orientation.signs 22 0x53b7b073b052b3a0b2a05310b073b052b3a0b2a0b073a372a1723172a072b0526052b3a0b2a072a032a0b073))).map Grid.toRows)
private def box30328_28_gram693_run32 : Option (Grid 12) := box30328_28_gram693_run32Rows.map Grid.ofRows
private theorem box30328_28_gram693_run32_eq : (box30328_28_gram693_run0.bind (run row30328Orientation.signs 22 0x53b7b073b052b3a0b2a05310b073b052b3a0b2a0b073a372a1723172a072b0526052b3a0b2a072a032a0b073)) = box30328_28_gram693_run32 := by decide +kernel

private theorem box30328_28_gram693_run : box30328_28_gram692_left.bind (run row30328Orientation.signs 54 0x53b7b073b052b3a0b2a05310b073b052b3a0b2a0b073a372a1723172a072b0526052b3a0b2a072a032a0b0736572a372a072b052b3a0b2a072a032a0b073a072b052b3a0b2a072a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a0a0723270725071203120) = box30328_28_gram693_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x53b7b073b052b3a0b2a05310b073b052b3a0b2a0b073a372a1723172a072b0526052b3a0b2a072a032a0b0736572a372a072b052b3a0b2a072a032a0b073a072b052b3a0b2a072a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a0a0723270725071203120 box30328_28_gram693_run0_eq (box30328_28_gram693_run32_eq)

private def box30328_28_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram693_run32 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram693_left : Option (Grid 12) := box30328_28_gram693_leftRows.map Grid.ofRows
private theorem box30328_28_gram693_left_eq : splitChild? row30328Orientation.signs box30328_28_gram693_run32 0 0 5 7 (-158874691505272) false = box30328_28_gram693_left := by decide +kernel

private def box30328_28_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram693_run32 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram693_right : Option (Grid 12) := box30328_28_gram693_rightRows.map Grid.ofRows
private theorem box30328_28_gram693_right_eq : splitChild? row30328Orientation.signs box30328_28_gram693_run32 0 0 5 7 (-158874691505272) true = box30328_28_gram693_right := by decide +kernel

private def box30328_28_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram693_left.bind (run row30328Orientation.signs 32 0x6520658360735382605232a0825063b8a3b782b680b6a2b5658380738753865365b086a065a0b2a0b3706370531063b853b7a0b5b0733172b0526052a8b0b3a0b2a086508230a8b7b2a771a5ba75807387536572))).map Grid.toRows)
private def box30328_28_gram694_run0 : Option (Grid 12) := box30328_28_gram694_run0Rows.map Grid.ofRows
private theorem box30328_28_gram694_run0_eq : (box30328_28_gram693_left.bind (run row30328Orientation.signs 32 0x6520658360735382605232a0825063b8a3b782b680b6a2b5658380738753865365b086a065a0b2a0b3706370531063b853b7a0b5b0733172b0526052a8b0b3a0b2a086508230a8b7b2a771a5ba75807387536572)) = box30328_28_gram694_run0 := by decide +kernel

private def box30328_28_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram694_run0.bind (run row30328Orientation.signs 10 0x6520658360735382605232a0825063b8a3b782b6))).map Grid.toRows)
private def box30328_28_gram694_run32 : Option (Grid 12) := box30328_28_gram694_run32Rows.map Grid.ofRows
private theorem box30328_28_gram694_run32_eq : (box30328_28_gram694_run0.bind (run row30328Orientation.signs 10 0x6520658360735382605232a0825063b8a3b782b6)) = box30328_28_gram694_run32 := by decide +kernel

private theorem box30328_28_gram694_run : box30328_28_gram693_left.bind (run row30328Orientation.signs 42 0x6520658360735382605232a0825063b8a3b782b680b6a2b5658380738753865365b086a065a0b2a0b3706370531063b853b7a0b5b0733172b0526052a8b0b3a0b2a086508230a8b7b2a771a5ba75807387536572) = box30328_28_gram694_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x6520658360735382605232a0825063b8a3b782b680b6a2b5658380738753865365b086a065a0b2a0b3706370531063b853b7a0b5b0733172b0526052a8b0b3a0b2a086508230a8b7b2a771a5ba75807387536572 box30328_28_gram694_run0_eq (box30328_28_gram694_run32_eq)

def box30328_28_gram694 : Tree 12 := .close 42 0x6520658360735382605232a0825063b8a3b782b680b6a2b5658380738753865365b086a065a0b2a0b3706370531063b853b7a0b5b0733172b0526052a8b0b3a0b2a086508230a8b7b2a771a5ba75807387536572
private theorem box30328_28_gram694_checked : box30328_28_gram694.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram693_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram694_run (by decide +kernel)

private def box30328_28_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram693_right.bind (run row30328Orientation.signs 31 0x7632321063b886b086a0b3703170b0738073a8538753a6723172b052b3a05310b210a8b7a3b753b731b7b3a7b2a7b1a571a5ba75a1758753b052b3a0b2a0))).map Grid.toRows)
private def box30328_28_gram695_run0 : Option (Grid 12) := box30328_28_gram695_run0Rows.map Grid.ofRows
private theorem box30328_28_gram695_run0_eq : (box30328_28_gram693_right.bind (run row30328Orientation.signs 31 0x7632321063b886b086a0b3703170b0738073a8538753a6723172b052b3a05310b210a8b7a3b753b731b7b3a7b2a7b1a571a5ba75a1758753b052b3a0b2a0)) = box30328_28_gram695_run0 := by decide +kernel

private theorem box30328_28_gram695_run : box30328_28_gram693_right.bind (run row30328Orientation.signs 31 0x7632321063b886b086a0b3703170b0738073a8538753a6723172b052b3a05310b210a8b7a3b753b731b7b3a7b2a7b1a571a5ba75a1758753b052b3a0b2a0) = box30328_28_gram695_run0 :=
  box30328_28_gram695_run0_eq

def box30328_28_gram695 : Tree 12 := .close 31 0x7632321063b886b086a0b3703170b0738073a8538753a6723172b052b3a05310b210a8b7a3b753b731b7b3a7b2a7b1a571a5ba75a1758753b052b3a0b2a0
private theorem box30328_28_gram695_checked : box30328_28_gram695.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram693_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram695_run (by decide +kernel)

def box30328_28_gram693 : Tree 12 := .split 54 0x53b7b073b052b3a0b2a05310b073b052b3a0b2a0b073a372a1723172a072b0526052b3a0b2a072a032a0b0736572a372a072b052b3a0b2a072a032a0b073a072b052b3a0b2a072a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a0a0723270725071203120 5 7 (-158874691505272) box30328_28_gram694 box30328_28_gram695
private theorem box30328_28_gram693_checked : box30328_28_gram693.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram692_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram693_run box30328_28_gram693_left_eq box30328_28_gram693_right_eq box30328_28_gram694_checked box30328_28_gram695_checked

private def box30328_28_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram692_right.bind (run row30328Orientation.signs 32 0x763063b860b880b680738653b052605287b065a0b2a06370531063b853b780b6b07365723172a072b0526052b3a0b2a072a032a0865071a580736572a372a172a072b052605287b065a0b2a072a032a0a1207120b2a7b0a5a07380736572a372a0726072725072303120))).map Grid.toRows)
private def box30328_28_gram696_run0 : Option (Grid 12) := box30328_28_gram696_run0Rows.map Grid.ofRows
private theorem box30328_28_gram696_run0_eq : (box30328_28_gram692_right.bind (run row30328Orientation.signs 32 0x763063b860b880b680738653b052605287b065a0b2a06370531063b853b780b6b07365723172a072b0526052b3a0b2a072a032a0865071a580736572a372a172a072b052605287b065a0b2a072a032a0a1207120b2a7b0a5a07380736572a372a0726072725072303120)) = box30328_28_gram696_run0 := by decide +kernel

private def box30328_28_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram696_run0.bind (run row30328Orientation.signs 21 0x763063b860b880b680738653b052605287b065a0b2a06370531063b853b780b6b07365723172a072b052))).map Grid.toRows)
private def box30328_28_gram696_run32 : Option (Grid 12) := box30328_28_gram696_run32Rows.map Grid.ofRows
private theorem box30328_28_gram696_run32_eq : (box30328_28_gram696_run0.bind (run row30328Orientation.signs 21 0x763063b860b880b680738653b052605287b065a0b2a06370531063b853b780b6b07365723172a072b052)) = box30328_28_gram696_run32 := by decide +kernel

private theorem box30328_28_gram696_run : box30328_28_gram692_right.bind (run row30328Orientation.signs 53 0x763063b860b880b680738653b052605287b065a0b2a06370531063b853b780b6b07365723172a072b0526052b3a0b2a072a032a0865071a580736572a372a172a072b052605287b065a0b2a072a032a0a1207120b2a7b0a5a07380736572a372a0726072725072303120) = box30328_28_gram696_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x763063b860b880b680738653b052605287b065a0b2a06370531063b853b780b6b07365723172a072b0526052b3a0b2a072a032a0865071a580736572a372a172a072b052605287b065a0b2a072a032a0a1207120b2a7b0a5a07380736572a372a0726072725072303120 box30328_28_gram696_run0_eq (box30328_28_gram696_run32_eq)

def box30328_28_gram696 : Tree 12 := .close 53 0x763063b860b880b680738653b052605287b065a0b2a06370531063b853b780b6b07365723172a072b0526052b3a0b2a072a032a0865071a580736572a372a172a072b052605287b065a0b2a072a032a0a1207120b2a7b0a5a07380736572a372a0726072725072303120
private theorem box30328_28_gram696_checked : box30328_28_gram696.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram692_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram696_run (by decide +kernel)

def box30328_28_gram692 : Tree 12 := .split 2 0xb0522150 0 7 (130234429369519) box30328_28_gram693 box30328_28_gram696
private theorem box30328_28_gram692_checked : box30328_28_gram692.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram688_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram692_run box30328_28_gram692_left_eq box30328_28_gram692_right_eq box30328_28_gram693_checked box30328_28_gram696_checked

def box30328_28_gram688 : Tree 12 := .split 4 0xa1b5b2a5b0a5ba75 0 5 (130234429369519) box30328_28_gram689 box30328_28_gram692
private theorem box30328_28_gram688_checked : box30328_28_gram688.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram687_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram688_run box30328_28_gram688_left_eq box30328_28_gram688_right_eq box30328_28_gram689_checked box30328_28_gram692_checked

private def box30328_28_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram687_right.bind (run row30328Orientation.signs 4 0x65a7b2a687b5ba75))).map Grid.toRows)
private def box30328_28_gram697_run0 : Option (Grid 12) := box30328_28_gram697_run0Rows.map Grid.ofRows
private theorem box30328_28_gram697_run0_eq : (box30328_28_gram687_right.bind (run row30328Orientation.signs 4 0x65a7b2a687b5ba75)) = box30328_28_gram697_run0 := by decide +kernel

private theorem box30328_28_gram697_run : box30328_28_gram687_right.bind (run row30328Orientation.signs 4 0x65a7b2a687b5ba75) = box30328_28_gram697_run0 :=
  box30328_28_gram697_run0_eq

private def box30328_28_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram697_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram697_left : Option (Grid 12) := box30328_28_gram697_leftRows.map Grid.ofRows
private theorem box30328_28_gram697_left_eq : splitChild? row30328Orientation.signs box30328_28_gram697_run0 0 0 0 5 (130234429369519) false = box30328_28_gram697_left := by decide +kernel

private def box30328_28_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram697_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram697_right : Option (Grid 12) := box30328_28_gram697_rightRows.map Grid.ofRows
private theorem box30328_28_gram697_right_eq : splitChild? row30328Orientation.signs box30328_28_gram697_run0 0 0 0 5 (130234429369519) true = box30328_28_gram697_right := by decide +kernel

private def box30328_28_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram697_left.bind (run row30328Orientation.signs 6 0x71a5a1b77120a0b5b0522150))).map Grid.toRows)
private def box30328_28_gram698_run0 : Option (Grid 12) := box30328_28_gram698_run0Rows.map Grid.ofRows
private theorem box30328_28_gram698_run0_eq : (box30328_28_gram697_left.bind (run row30328Orientation.signs 6 0x71a5a1b77120a0b5b0522150)) = box30328_28_gram698_run0 := by decide +kernel

private theorem box30328_28_gram698_run : box30328_28_gram697_left.bind (run row30328Orientation.signs 6 0x71a5a1b77120a0b5b0522150) = box30328_28_gram698_run0 :=
  box30328_28_gram698_run0_eq

private def box30328_28_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram698_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram698_left : Option (Grid 12) := box30328_28_gram698_leftRows.map Grid.ofRows
private theorem box30328_28_gram698_left_eq : splitChild? row30328Orientation.signs box30328_28_gram698_run0 0 0 0 7 (130234429369519) false = box30328_28_gram698_left := by decide +kernel

private def box30328_28_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram698_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram698_right : Option (Grid 12) := box30328_28_gram698_rightRows.map Grid.ofRows
private theorem box30328_28_gram698_right_eq : splitChild? row30328Orientation.signs box30328_28_gram698_run0 0 0 0 7 (130234429369519) true = box30328_28_gram698_right := by decide +kernel

private def box30328_28_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram698_left.bind (run row30328Orientation.signs 20 0x705353705320321053b7b3a5a3723170532053103210317232707210b3a771a5a175a17272a07120))).map Grid.toRows)
private def box30328_28_gram699_run0 : Option (Grid 12) := box30328_28_gram699_run0Rows.map Grid.ofRows
private theorem box30328_28_gram699_run0_eq : (box30328_28_gram698_left.bind (run row30328Orientation.signs 20 0x705353705320321053b7b3a5a3723170532053103210317232707210b3a771a5a175a17272a07120)) = box30328_28_gram699_run0 := by decide +kernel

private theorem box30328_28_gram699_run : box30328_28_gram698_left.bind (run row30328Orientation.signs 20 0x705353705320321053b7b3a5a3723170532053103210317232707210b3a771a5a175a17272a07120) = box30328_28_gram699_run0 :=
  box30328_28_gram699_run0_eq

def box30328_28_gram699 : Tree 12 := .close 20 0x705353705320321053b7b3a5a3723170532053103210317232707210b3a771a5a175a17272a07120
private theorem box30328_28_gram699_checked : box30328_28_gram699.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram698_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram699_run (by decide +kernel)

private def box30328_28_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram698_right.bind (run row30328Orientation.signs 32 0x7632321063b88653b3a06370865031505320321063b853b731b7b3a5b1a571a5a175a372a172a0726072b05272a086505320a1207120b210b3a753a7b2a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_28_gram700_run0 : Option (Grid 12) := box30328_28_gram700_run0Rows.map Grid.ofRows
private theorem box30328_28_gram700_run0_eq : (box30328_28_gram698_right.bind (run row30328Orientation.signs 32 0x7632321063b88653b3a06370865031505320321063b853b731b7b3a5b1a571a5a175a372a172a0726072b05272a086505320a1207120b210b3a753a7b2a7b0a7a07380736572a372a072607232707230)) = box30328_28_gram700_run0 := by decide +kernel

private def box30328_28_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram700_run0.bind (run row30328Orientation.signs 8 0x7632321063b88653b3a0637086503150))).map Grid.toRows)
private def box30328_28_gram700_run32 : Option (Grid 12) := box30328_28_gram700_run32Rows.map Grid.ofRows
private theorem box30328_28_gram700_run32_eq : (box30328_28_gram700_run0.bind (run row30328Orientation.signs 8 0x7632321063b88653b3a0637086503150)) = box30328_28_gram700_run32 := by decide +kernel

private theorem box30328_28_gram700_run : box30328_28_gram698_right.bind (run row30328Orientation.signs 40 0x7632321063b88653b3a06370865031505320321063b853b731b7b3a5b1a571a5a175a372a172a0726072b05272a086505320a1207120b210b3a753a7b2a7b0a7a07380736572a372a072607232707230) = box30328_28_gram700_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7632321063b88653b3a06370865031505320321063b853b731b7b3a5b1a571a5a175a372a172a0726072b05272a086505320a1207120b210b3a753a7b2a7b0a7a07380736572a372a072607232707230 box30328_28_gram700_run0_eq (box30328_28_gram700_run32_eq)

def box30328_28_gram700 : Tree 12 := .close 40 0x7632321063b88653b3a06370865031505320321063b853b731b7b3a5b1a571a5a175a372a172a0726072b05272a086505320a1207120b210b3a753a7b2a7b0a7a07380736572a372a072607232707230
private theorem box30328_28_gram700_checked : box30328_28_gram700.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram698_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram700_run (by decide +kernel)

def box30328_28_gram698 : Tree 12 := .split 6 0x71a5a1b77120a0b5b0522150 0 7 (130234429369519) box30328_28_gram699 box30328_28_gram700
private theorem box30328_28_gram698_checked : box30328_28_gram698.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram697_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram698_run box30328_28_gram698_left_eq box30328_28_gram698_right_eq box30328_28_gram699_checked box30328_28_gram700_checked

private def box30328_28_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram697_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_28_gram701_run0 : Option (Grid 12) := box30328_28_gram701_run0Rows.map Grid.ofRows
private theorem box30328_28_gram701_run0_eq : (box30328_28_gram697_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_28_gram701_run0 := by decide +kernel

private theorem box30328_28_gram701_run : box30328_28_gram697_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_28_gram701_run0 :=
  box30328_28_gram701_run0_eq

private def box30328_28_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram701_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram701_left : Option (Grid 12) := box30328_28_gram701_leftRows.map Grid.ofRows
private theorem box30328_28_gram701_left_eq : splitChild? row30328Orientation.signs box30328_28_gram701_run0 0 0 0 7 (130234429369519) false = box30328_28_gram701_left := by decide +kernel

private def box30328_28_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram701_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram701_right : Option (Grid 12) := box30328_28_gram701_rightRows.map Grid.ofRows
private theorem box30328_28_gram701_right_eq : splitChild? row30328Orientation.signs box30328_28_gram701_run0 0 0 0 7 (130234429369519) true = box30328_28_gram701_right := by decide +kernel

private def box30328_28_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram701_left.bind (run row30328Orientation.signs 32 0x76535362653263b853b7b3a58675658386738753637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a03270b210b1a571a5a175a07272a03120a1b7b3a7b0a771a5a172a07272a07120))).map Grid.toRows)
private def box30328_28_gram702_run0 : Option (Grid 12) := box30328_28_gram702_run0Rows.map Grid.ofRows
private theorem box30328_28_gram702_run0_eq : (box30328_28_gram701_left.bind (run row30328Orientation.signs 32 0x76535362653263b853b7b3a58675658386738753637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a03270b210b1a571a5a175a07272a03120a1b7b3a7b0a771a5a172a07272a07120)) = box30328_28_gram702_run0 := by decide +kernel

private def box30328_28_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram702_run0.bind (run row30328Orientation.signs 13 0x76535362653263b853b7b3a58675658386738753637272a05310))).map Grid.toRows)
private def box30328_28_gram702_run32 : Option (Grid 12) := box30328_28_gram702_run32Rows.map Grid.ofRows
private theorem box30328_28_gram702_run32_eq : (box30328_28_gram702_run0.bind (run row30328Orientation.signs 13 0x76535362653263b853b7b3a58675658386738753637272a05310)) = box30328_28_gram702_run32 := by decide +kernel

private theorem box30328_28_gram702_run : box30328_28_gram701_left.bind (run row30328Orientation.signs 45 0x76535362653263b853b7b3a58675658386738753637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a03270b210b1a571a5a175a07272a03120a1b7b3a7b0a771a5a172a07272a07120) = box30328_28_gram702_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x76535362653263b853b7b3a58675658386738753637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a03270b210b1a571a5a175a07272a03120a1b7b3a7b0a771a5a172a07272a07120 box30328_28_gram702_run0_eq (box30328_28_gram702_run32_eq)

def box30328_28_gram702 : Tree 12 := .close 45 0x76535362653263b853b7b3a58675658386738753637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a03270b210b1a571a5a175a07272a03120a1b7b3a7b0a771a5a172a07272a07120
private theorem box30328_28_gram702_checked : box30328_28_gram702.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram701_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram702_run (by decide +kernel)

private def box30328_28_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram701_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a3726372607265325310321063b853b73172b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a073807332707230))).map Grid.toRows)
private def box30328_28_gram703_run0 : Option (Grid 12) := box30328_28_gram703_run0Rows.map Grid.ofRows
private theorem box30328_28_gram703_run0_eq : (box30328_28_gram701_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a3726372607265325310321063b853b73172b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a073807332707230)) = box30328_28_gram703_run0 := by decide +kernel

private def box30328_28_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram703_run0.bind (run row30328Orientation.signs 5 0x763063b8b3a560738653))).map Grid.toRows)
private def box30328_28_gram703_run32 : Option (Grid 12) := box30328_28_gram703_run32Rows.map Grid.ofRows
private theorem box30328_28_gram703_run32_eq : (box30328_28_gram703_run0.bind (run row30328Orientation.signs 5 0x763063b8b3a560738653)) = box30328_28_gram703_run32 := by decide +kernel

private theorem box30328_28_gram703_run : box30328_28_gram701_right.bind (run row30328Orientation.signs 37 0x763063b8b3a560738653a3726372607265325310321063b853b73172b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a073807332707230) = box30328_28_gram703_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063b8b3a560738653a3726372607265325310321063b853b73172b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a073807332707230 box30328_28_gram703_run0_eq (box30328_28_gram703_run32_eq)

def box30328_28_gram703 : Tree 12 := .close 37 0x763063b8b3a560738653a3726372607265325310321063b853b73172b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a073807332707230
private theorem box30328_28_gram703_checked : box30328_28_gram703.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram701_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram703_run (by decide +kernel)

def box30328_28_gram701 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (130234429369519) box30328_28_gram702 box30328_28_gram703
private theorem box30328_28_gram701_checked : box30328_28_gram701.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram697_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram701_run box30328_28_gram701_left_eq box30328_28_gram701_right_eq box30328_28_gram702_checked box30328_28_gram703_checked

def box30328_28_gram697 : Tree 12 := .split 4 0x65a7b2a687b5ba75 0 5 (130234429369519) box30328_28_gram698 box30328_28_gram701
private theorem box30328_28_gram697_checked : box30328_28_gram697.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram687_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram697_run box30328_28_gram697_left_eq box30328_28_gram697_right_eq box30328_28_gram698_checked box30328_28_gram701_checked

def box30328_28_gram687 : Tree 12 := .split 2 0x63723270 5 7 (-148820689048518) box30328_28_gram688 box30328_28_gram697
private theorem box30328_28_gram687_checked : box30328_28_gram687.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram686_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram687_run box30328_28_gram687_left_eq box30328_28_gram687_right_eq box30328_28_gram688_checked box30328_28_gram697_checked

private def box30328_28_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram686_right.bind (run row30328Orientation.signs 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_28_gram704_run0 : Option (Grid 12) := box30328_28_gram704_run0Rows.map Grid.ofRows
private theorem box30328_28_gram704_run0_eq : (box30328_28_gram686_right.bind (run row30328Orientation.signs 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230)) = box30328_28_gram704_run0 := by decide +kernel

private theorem box30328_28_gram704_run : box30328_28_gram686_right.bind (run row30328Orientation.signs 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230) = box30328_28_gram704_run0 :=
  box30328_28_gram704_run0_eq

private def box30328_28_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram704_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram704_left : Option (Grid 12) := box30328_28_gram704_leftRows.map Grid.ofRows
private theorem box30328_28_gram704_left_eq : splitChild? row30328Orientation.signs box30328_28_gram704_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram704_left := by decide +kernel

private def box30328_28_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram704_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram704_right : Option (Grid 12) := box30328_28_gram704_rightRows.map Grid.ofRows
private theorem box30328_28_gram704_right_eq : splitChild? row30328Orientation.signs box30328_28_gram704_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram704_right := by decide +kernel

private def box30328_28_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram704_left.bind (run row30328Orientation.signs 26 0x87b087608730763063b860b880b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_28_gram705_run0 : Option (Grid 12) := box30328_28_gram705_run0Rows.map Grid.ofRows
private theorem box30328_28_gram705_run0_eq : (box30328_28_gram704_left.bind (run row30328Orientation.signs 26 0x87b087608730763063b860b880b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572)) = box30328_28_gram705_run0 := by decide +kernel

private theorem box30328_28_gram705_run : box30328_28_gram704_left.bind (run row30328Orientation.signs 26 0x87b087608730763063b860b880b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572) = box30328_28_gram705_run0 :=
  box30328_28_gram705_run0_eq

def box30328_28_gram705 : Tree 12 := .close 26 0x87b087608730763063b860b880b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572
private theorem box30328_28_gram705_checked : box30328_28_gram705.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram704_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram705_run (by decide +kernel)

private def box30328_28_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram704_right.bind (run row30328Orientation.signs 32 0x8576768586758765657287323270726082507630652063b882b680b686756073b3a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram706_run0 : Option (Grid 12) := box30328_28_gram706_run0Rows.map Grid.ofRows
private theorem box30328_28_gram706_run0_eq : (box30328_28_gram704_right.bind (run row30328Orientation.signs 32 0x8576768586758765657287323270726082507630652063b882b680b686756073b3a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75)) = box30328_28_gram706_run0 := by decide +kernel

private def box30328_28_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram706_run0.bind (run row30328Orientation.signs 4 0x8576768586758765))).map Grid.toRows)
private def box30328_28_gram706_run32 : Option (Grid 12) := box30328_28_gram706_run32Rows.map Grid.ofRows
private theorem box30328_28_gram706_run32_eq : (box30328_28_gram706_run0.bind (run row30328Orientation.signs 4 0x8576768586758765)) = box30328_28_gram706_run32 := by decide +kernel

private theorem box30328_28_gram706_run : box30328_28_gram704_right.bind (run row30328Orientation.signs 36 0x8576768586758765657287323270726082507630652063b882b680b686756073b3a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75) = box30328_28_gram706_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x8576768586758765657287323270726082507630652063b882b680b686756073b3a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75 box30328_28_gram706_run0_eq (box30328_28_gram706_run32_eq)

def box30328_28_gram706 : Tree 12 := .close 36 0x8576768586758765657287323270726082507630652063b882b680b686756073b3a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75
private theorem box30328_28_gram706_checked : box30328_28_gram706.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram704_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram706_run (by decide +kernel)

def box30328_28_gram704 : Tree 12 := .split 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230 5 7 (-148820689048518) box30328_28_gram705 box30328_28_gram706
private theorem box30328_28_gram704_checked : box30328_28_gram704.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram686_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram704_run box30328_28_gram704_left_eq box30328_28_gram704_right_eq box30328_28_gram705_checked box30328_28_gram706_checked

def box30328_28_gram686 : Tree 12 := .split 1 0x2150 0 7 (141507325715165) box30328_28_gram687 box30328_28_gram704
theorem box30328_28_gram686_checked : box30328_28_gram686.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram685_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram686_run box30328_28_gram686_left_eq box30328_28_gram686_right_eq box30328_28_gram687_checked box30328_28_gram704_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
