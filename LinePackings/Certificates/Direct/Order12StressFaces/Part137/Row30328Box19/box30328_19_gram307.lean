module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram297_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_19_gram307_run0 : Option (Grid 12) := box30328_19_gram307_run0Rows.map Grid.ofRows
private theorem box30328_19_gram307_run0_eq : (box30328_19_gram297_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_19_gram307_run0 := by decide +kernel

private theorem box30328_19_gram307_run : box30328_19_gram297_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_19_gram307_run0 :=
  box30328_19_gram307_run0_eq

private def box30328_19_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram307_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram307_left : Option (Grid 12) := box30328_19_gram307_leftRows.map Grid.ofRows
private theorem box30328_19_gram307_left_eq : splitChild? row30328Orientation.signs box30328_19_gram307_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram307_left := by decide +kernel

private def box30328_19_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram307_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram307_right : Option (Grid 12) := box30328_19_gram307_rightRows.map Grid.ofRows
private theorem box30328_19_gram307_right_eq : splitChild? row30328Orientation.signs box30328_19_gram307_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram307_right := by decide +kernel

private def box30328_19_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram307_left.bind (run row30328Orientation.signs 12 0x6372327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_19_gram308_run0 : Option (Grid 12) := box30328_19_gram308_run0Rows.map Grid.ofRows
private theorem box30328_19_gram308_run0_eq : (box30328_19_gram307_left.bind (run row30328Orientation.signs 12 0x6372327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075)) = box30328_19_gram308_run0 := by decide +kernel

private theorem box30328_19_gram308_run : box30328_19_gram307_left.bind (run row30328Orientation.signs 12 0x6372327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075) = box30328_19_gram308_run0 :=
  box30328_19_gram308_run0_eq

private def box30328_19_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram308_run0 0 0 0 5 (173053319372764) false).map Grid.toRows)
private def box30328_19_gram308_left : Option (Grid 12) := box30328_19_gram308_leftRows.map Grid.ofRows
private theorem box30328_19_gram308_left_eq : splitChild? row30328Orientation.signs box30328_19_gram308_run0 0 0 0 5 (173053319372764) false = box30328_19_gram308_left := by decide +kernel

private def box30328_19_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram308_run0 0 0 0 5 (173053319372764) true).map Grid.toRows)
private def box30328_19_gram308_right : Option (Grid 12) := box30328_19_gram308_rightRows.map Grid.ofRows
private theorem box30328_19_gram308_right_eq : splitChild? row30328Orientation.signs box30328_19_gram308_run0 0 0 0 5 (173053319372764) true = box30328_19_gram308_right := by decide +kernel

private def box30328_19_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram308_left.bind (run row30328Orientation.signs 14 0xa051a1b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150))).map Grid.toRows)
private def box30328_19_gram309_run0 : Option (Grid 12) := box30328_19_gram309_run0Rows.map Grid.ofRows
private theorem box30328_19_gram309_run0_eq : (box30328_19_gram308_left.bind (run row30328Orientation.signs 14 0xa051a1b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150)) = box30328_19_gram309_run0 := by decide +kernel

private theorem box30328_19_gram309_run : box30328_19_gram308_left.bind (run row30328Orientation.signs 14 0xa051a1b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150) = box30328_19_gram309_run0 :=
  box30328_19_gram309_run0_eq

private def box30328_19_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram309_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram309_left : Option (Grid 12) := box30328_19_gram309_leftRows.map Grid.ofRows
private theorem box30328_19_gram309_left_eq : splitChild? row30328Orientation.signs box30328_19_gram309_run0 0 0 0 7 (104195473702612) false = box30328_19_gram309_left := by decide +kernel

private def box30328_19_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram309_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram309_right : Option (Grid 12) := box30328_19_gram309_rightRows.map Grid.ofRows
private theorem box30328_19_gram309_right_eq : splitChild? row30328Orientation.signs box30328_19_gram309_run0 0 0 0 7 (104195473702612) true = box30328_19_gram309_right := by decide +kernel

private def box30328_19_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram309_left.bind (run row30328Orientation.signs 32 0x728676b572b5b2656583865382535382657287328532653263708730652063b882b680b6867382536072b3a072a0637063b8b3a58673827380738753a3726072b352b052b271a05171b072a0637053103210a0b5a1726072b052b271a05171b03170a1723172b052b27171b072a032707210))).map Grid.toRows)
private def box30328_19_gram310_run0 : Option (Grid 12) := box30328_19_gram310_run0Rows.map Grid.ofRows
private theorem box30328_19_gram310_run0_eq : (box30328_19_gram309_left.bind (run row30328Orientation.signs 32 0x728676b572b5b2656583865382535382657287328532653263708730652063b882b680b6867382536072b3a072a0637063b8b3a58673827380738753a3726072b352b052b271a05171b072a0637053103210a0b5a1726072b052b271a05171b03170a1723172b052b27171b072a032707210)) = box30328_19_gram310_run0 := by decide +kernel

private def box30328_19_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram310_run0.bind (run row30328Orientation.signs 25 0x728676b572b5b2656583865382535382657287328532653263708730652063b882b680b6867382536072b3a072a0637063b8))).map Grid.toRows)
private def box30328_19_gram310_run32 : Option (Grid 12) := box30328_19_gram310_run32Rows.map Grid.ofRows
private theorem box30328_19_gram310_run32_eq : (box30328_19_gram310_run0.bind (run row30328Orientation.signs 25 0x728676b572b5b2656583865382535382657287328532653263708730652063b882b680b6867382536072b3a072a0637063b8)) = box30328_19_gram310_run32 := by decide +kernel

private theorem box30328_19_gram310_run : box30328_19_gram309_left.bind (run row30328Orientation.signs 57 0x728676b572b5b2656583865382535382657287328532653263708730652063b882b680b6867382536072b3a072a0637063b8b3a58673827380738753a3726072b352b052b271a05171b072a0637053103210a0b5a1726072b052b271a05171b03170a1723172b052b27171b072a032707210) = box30328_19_gram310_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x728676b572b5b2656583865382535382657287328532653263708730652063b882b680b6867382536072b3a072a0637063b8b3a58673827380738753a3726072b352b052b271a05171b072a0637053103210a0b5a1726072b052b271a05171b03170a1723172b052b27171b072a032707210 box30328_19_gram310_run0_eq (box30328_19_gram310_run32_eq)

def box30328_19_gram310 : Tree 12 := .close 57 0x728676b572b5b2656583865382535382657287328532653263708730652063b882b680b6867382536072b3a072a0637063b8b3a58673827380738753a3726072b352b052b271a05171b072a0637053103210a0b5a1726072b052b271a05171b03170a1723172b052b27171b072a032707210
private theorem box30328_19_gram310_checked : box30328_19_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram309_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram310_run (by decide +kernel)

private def box30328_19_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram309_right.bind (run row30328Orientation.signs 17 0x867063708073a37231726072b05287b0b2a072a032a0a370a8b7b0a5a073807387b0))).map Grid.toRows)
private def box30328_19_gram311_run0 : Option (Grid 12) := box30328_19_gram311_run0Rows.map Grid.ofRows
private theorem box30328_19_gram311_run0_eq : (box30328_19_gram309_right.bind (run row30328Orientation.signs 17 0x867063708073a37231726072b05287b0b2a072a032a0a370a8b7b0a5a073807387b0)) = box30328_19_gram311_run0 := by decide +kernel

private theorem box30328_19_gram311_run : box30328_19_gram309_right.bind (run row30328Orientation.signs 17 0x867063708073a37231726072b05287b0b2a072a032a0a370a8b7b0a5a073807387b0) = box30328_19_gram311_run0 :=
  box30328_19_gram311_run0_eq

private def box30328_19_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram311_run0 0 0 5 7 (-154342438447096) false).map Grid.toRows)
private def box30328_19_gram311_left : Option (Grid 12) := box30328_19_gram311_leftRows.map Grid.ofRows
private theorem box30328_19_gram311_left_eq : splitChild? row30328Orientation.signs box30328_19_gram311_run0 0 0 5 7 (-154342438447096) false = box30328_19_gram311_left := by decide +kernel

private def box30328_19_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram311_run0 0 0 5 7 (-154342438447096) true).map Grid.toRows)
private def box30328_19_gram311_right : Option (Grid 12) := box30328_19_gram311_rightRows.map Grid.ofRows
private theorem box30328_19_gram311_right_eq : splitChild? row30328Orientation.signs box30328_19_gram311_run0 0 0 5 7 (-154342438447096) true = box30328_19_gram311_right := by decide +kernel

private def box30328_19_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram311_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram312_run0 : Option (Grid 12) := box30328_19_gram312_run0Rows.map Grid.ofRows
private theorem box30328_19_gram312_run0_eq : (box30328_19_gram311_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram312_run0 := by decide +kernel

private theorem box30328_19_gram312_run : box30328_19_gram311_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram312_run0 :=
  box30328_19_gram312_run0_eq

def box30328_19_gram312 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram312_checked : box30328_19_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram311_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram312_run (by decide +kernel)

private def box30328_19_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram311_right.bind (run row30328Orientation.signs 32 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5a0b5b3a58673807387538253b2a082a0b3706370b3105310321063b882b6a2b586738073a8536072b05287b0b2a072a03170b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba753172b3a032a053707130))).map Grid.toRows)
private def box30328_19_gram313_run0 : Option (Grid 12) := box30328_19_gram313_run0Rows.map Grid.ofRows
private theorem box30328_19_gram313_run0_eq : (box30328_19_gram311_right.bind (run row30328Orientation.signs 32 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5a0b5b3a58673807387538253b2a082a0b3706370b3105310321063b882b6a2b586738073a8536072b05287b0b2a072a03170b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba753172b3a032a053707130)) = box30328_19_gram313_run0 := by decide +kernel

private def box30328_19_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram313_run0.bind (run row30328Orientation.signs 23 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5a0b5b3a58673807387538253b2a082a0))).map Grid.toRows)
private def box30328_19_gram313_run32 : Option (Grid 12) := box30328_19_gram313_run32Rows.map Grid.ofRows
private theorem box30328_19_gram313_run32_eq : (box30328_19_gram313_run0.bind (run row30328Orientation.signs 23 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5a0b5b3a58673807387538253b2a082a0)) = box30328_19_gram313_run32 := by decide +kernel

private theorem box30328_19_gram313_run : box30328_19_gram311_right.bind (run row30328Orientation.signs 55 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5a0b5b3a58673807387538253b2a082a0b3706370b3105310321063b882b6a2b586738073a8536072b05287b0b2a072a03170b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba753172b3a032a053707130) = box30328_19_gram313_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5a0b5b3a58673807387538253b2a082a0b3706370b3105310321063b882b6a2b586738073a8536072b05287b0b2a072a03170b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba753172b3a032a053707130 box30328_19_gram313_run0_eq (box30328_19_gram313_run32_eq)

def box30328_19_gram313 : Tree 12 := .close 55 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5a0b5b3a58673807387538253b2a082a0b3706370b3105310321063b882b6a2b586738073a8536072b05287b0b2a072a03170b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba753172b3a032a053707130
private theorem box30328_19_gram313_checked : box30328_19_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram311_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram313_run (by decide +kernel)

def box30328_19_gram311 : Tree 12 := .split 17 0x867063708073a37231726072b05287b0b2a072a032a0a370a8b7b0a5a073807387b0 5 7 (-154342438447096) box30328_19_gram312 box30328_19_gram313
private theorem box30328_19_gram311_checked : box30328_19_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram309_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram311_run box30328_19_gram311_left_eq box30328_19_gram311_right_eq box30328_19_gram312_checked box30328_19_gram313_checked

def box30328_19_gram309 : Tree 12 := .split 14 0xa051a1b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150 0 7 (104195473702612) box30328_19_gram310 box30328_19_gram311
private theorem box30328_19_gram309_checked : box30328_19_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram308_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram309_run box30328_19_gram309_left_eq box30328_19_gram309_right_eq box30328_19_gram310_checked box30328_19_gram311_checked

private def box30328_19_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram308_right.bind (run row30328Orientation.signs 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0823072b5a0b571a58073b05287b0a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_19_gram314_run0 : Option (Grid 12) := box30328_19_gram314_run0Rows.map Grid.ofRows
private theorem box30328_19_gram314_run0_eq : (box30328_19_gram308_right.bind (run row30328Orientation.signs 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0823072b5a0b571a58073b05287b0a1b0b2a0a0b5b0a52150)) = box30328_19_gram314_run0 := by decide +kernel

private theorem box30328_19_gram314_run : box30328_19_gram308_right.bind (run row30328Orientation.signs 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0823072b5a0b571a58073b05287b0a1b0b2a0a0b5b0a52150) = box30328_19_gram314_run0 :=
  box30328_19_gram314_run0_eq

private def box30328_19_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram314_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram314_left : Option (Grid 12) := box30328_19_gram314_leftRows.map Grid.ofRows
private theorem box30328_19_gram314_left_eq : splitChild? row30328Orientation.signs box30328_19_gram314_run0 0 0 0 7 (104195473702612) false = box30328_19_gram314_left := by decide +kernel

private def box30328_19_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram314_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram314_right : Option (Grid 12) := box30328_19_gram314_rightRows.map Grid.ofRows
private theorem box30328_19_gram314_right_eq : splitChild? row30328Orientation.signs box30328_19_gram314_run0 0 0 0 7 (104195473702612) true = box30328_19_gram314_right := by decide +kernel

private def box30328_19_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram314_left.bind (run row30328Orientation.signs 32 0x63b882b68673807387b063b886738073805287b082a063b8a8b782b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867382a063b8a8b7867387b063b8807387b086706370b3108073a853a3723172607287b0b2a05370327072507150))).map Grid.toRows)
private def box30328_19_gram315_run0 : Option (Grid 12) := box30328_19_gram315_run0Rows.map Grid.ofRows
private theorem box30328_19_gram315_run0_eq : (box30328_19_gram314_left.bind (run row30328Orientation.signs 32 0x63b882b68673807387b063b886738073805287b082a063b8a8b782b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867382a063b8a8b7867387b063b8807387b086706370b3108073a853a3723172607287b0b2a05370327072507150)) = box30328_19_gram315_run0 := by decide +kernel

private def box30328_19_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram315_run0.bind (run row30328Orientation.signs 23 0x63b882b68673807387b063b886738073805287b082a063b8a8b782b686738073805287b063b882b68673805263b8))).map Grid.toRows)
private def box30328_19_gram315_run32 : Option (Grid 12) := box30328_19_gram315_run32Rows.map Grid.ofRows
private theorem box30328_19_gram315_run32_eq : (box30328_19_gram315_run0.bind (run row30328Orientation.signs 23 0x63b882b68673807387b063b886738073805287b082a063b8a8b782b686738073805287b063b882b68673805263b8)) = box30328_19_gram315_run32 := by decide +kernel

private theorem box30328_19_gram315_run : box30328_19_gram314_left.bind (run row30328Orientation.signs 55 0x63b882b68673807387b063b886738073805287b082a063b8a8b782b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867382a063b8a8b7867387b063b8807387b086706370b3108073a853a3723172607287b0b2a05370327072507150) = box30328_19_gram315_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x63b882b68673807387b063b886738073805287b082a063b8a8b782b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867382a063b8a8b7867387b063b8807387b086706370b3108073a853a3723172607287b0b2a05370327072507150 box30328_19_gram315_run0_eq (box30328_19_gram315_run32_eq)

private def box30328_19_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram315_run32 0 0 5 7 (-154342438447096) false).map Grid.toRows)
private def box30328_19_gram315_left : Option (Grid 12) := box30328_19_gram315_leftRows.map Grid.ofRows
private theorem box30328_19_gram315_left_eq : splitChild? row30328Orientation.signs box30328_19_gram315_run32 0 0 5 7 (-154342438447096) false = box30328_19_gram315_left := by decide +kernel

private def box30328_19_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram315_run32 0 0 5 7 (-154342438447096) true).map Grid.toRows)
private def box30328_19_gram315_right : Option (Grid 12) := box30328_19_gram315_rightRows.map Grid.ofRows
private theorem box30328_19_gram315_right_eq : splitChild? row30328Orientation.signs box30328_19_gram315_run32 0 0 5 7 (-154342438447096) true = box30328_19_gram315_right := by decide +kernel

private def box30328_19_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram315_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram316_run0 : Option (Grid 12) := box30328_19_gram316_run0Rows.map Grid.ofRows
private theorem box30328_19_gram316_run0_eq : (box30328_19_gram315_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram316_run0 := by decide +kernel

private theorem box30328_19_gram316_run : box30328_19_gram315_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram316_run0 :=
  box30328_19_gram316_run0_eq

def box30328_19_gram316 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram316_checked : box30328_19_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram316_run (by decide +kernel)

private def box30328_19_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram315_right.bind (run row30328Orientation.signs 32 0x658385636572653272a0637076305310321063b8a2b5867360736072a05187b0a1b0b2a072a0b370637031708730b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b0528052a05187b0a1b0b2a082a072a0327063b8b3a782b6a2b572b5a0b5b1a571a5b0a5ba75a87586738073a8538753805282a05370))).map Grid.toRows)
private def box30328_19_gram317_run0 : Option (Grid 12) := box30328_19_gram317_run0Rows.map Grid.ofRows
private theorem box30328_19_gram317_run0_eq : (box30328_19_gram315_right.bind (run row30328Orientation.signs 32 0x658385636572653272a0637076305310321063b8a2b5867360736072a05187b0a1b0b2a072a0b370637031708730b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b0528052a05187b0a1b0b2a082a072a0327063b8b3a782b6a2b572b5a0b5b1a571a5b0a5ba75a87586738073a8538753805282a05370)) = box30328_19_gram317_run0 := by decide +kernel

private def box30328_19_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram317_run0.bind (run row30328Orientation.signs 29 0x658385636572653272a0637076305310321063b8a2b5867360736072a05187b0a1b0b2a072a0b370637031708730b31063b8a2b5a0b5b1a5b0a5))).map Grid.toRows)
private def box30328_19_gram317_run32 : Option (Grid 12) := box30328_19_gram317_run32Rows.map Grid.ofRows
private theorem box30328_19_gram317_run32_eq : (box30328_19_gram317_run0.bind (run row30328Orientation.signs 29 0x658385636572653272a0637076305310321063b8a2b5867360736072a05187b0a1b0b2a072a0b370637031708730b31063b8a2b5a0b5b1a5b0a5)) = box30328_19_gram317_run32 := by decide +kernel

private theorem box30328_19_gram317_run : box30328_19_gram315_right.bind (run row30328Orientation.signs 61 0x658385636572653272a0637076305310321063b8a2b5867360736072a05187b0a1b0b2a072a0b370637031708730b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b0528052a05187b0a1b0b2a082a072a0327063b8b3a782b6a2b572b5a0b5b1a571a5b0a5ba75a87586738073a8538753805282a05370) = box30328_19_gram317_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x658385636572653272a0637076305310321063b8a2b5867360736072a05187b0a1b0b2a072a0b370637031708730b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b0528052a05187b0a1b0b2a082a072a0327063b8b3a782b6a2b572b5a0b5b1a571a5b0a5ba75a87586738073a8538753805282a05370 box30328_19_gram317_run0_eq (box30328_19_gram317_run32_eq)

def box30328_19_gram317 : Tree 12 := .close 61 0x658385636572653272a0637076305310321063b8a2b5867360736072a05187b0a1b0b2a072a0b370637031708730b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b0528052a05187b0a1b0b2a082a072a0327063b8b3a782b6a2b572b5a0b5b1a571a5b0a5ba75a87586738073a8538753805282a05370
private theorem box30328_19_gram317_checked : box30328_19_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram317_run (by decide +kernel)

def box30328_19_gram315 : Tree 12 := .split 55 0x63b882b68673807387b063b886738073805287b082a063b8a8b782b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867382a063b8a8b7867387b063b8807387b086706370b3108073a853a3723172607287b0b2a05370327072507150 5 7 (-154342438447096) box30328_19_gram316 box30328_19_gram317
private theorem box30328_19_gram315_checked : box30328_19_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram315_run box30328_19_gram315_left_eq box30328_19_gram315_right_eq box30328_19_gram316_checked box30328_19_gram317_checked

private def box30328_19_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram314_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram318_run0 : Option (Grid 12) := box30328_19_gram318_run0Rows.map Grid.ofRows
private theorem box30328_19_gram318_run0_eq : (box30328_19_gram314_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram318_run0 := by decide +kernel

private theorem box30328_19_gram318_run : box30328_19_gram314_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram318_run0 :=
  box30328_19_gram318_run0_eq

def box30328_19_gram318 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram318_checked : box30328_19_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram314_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram318_run (by decide +kernel)

def box30328_19_gram314 : Tree 12 := .split 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0823072b5a0b571a58073b05287b0a1b0b2a0a0b5b0a52150 0 7 (104195473702612) box30328_19_gram315 box30328_19_gram318
private theorem box30328_19_gram314_checked : box30328_19_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram308_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram314_run box30328_19_gram314_left_eq box30328_19_gram314_right_eq box30328_19_gram315_checked box30328_19_gram318_checked

def box30328_19_gram308 : Tree 12 := .split 12 0x6372327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075 0 5 (173053319372764) box30328_19_gram309 box30328_19_gram314
private theorem box30328_19_gram308_checked : box30328_19_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram307_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram308_run box30328_19_gram308_left_eq box30328_19_gram308_right_eq box30328_19_gram309_checked box30328_19_gram314_checked

private def box30328_19_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram307_right.bind (run row30328Orientation.signs 4 0x65b765a7b3a7ba75))).map Grid.toRows)
private def box30328_19_gram319_run0 : Option (Grid 12) := box30328_19_gram319_run0Rows.map Grid.ofRows
private theorem box30328_19_gram319_run0_eq : (box30328_19_gram307_right.bind (run row30328Orientation.signs 4 0x65b765a7b3a7ba75)) = box30328_19_gram319_run0 := by decide +kernel

private theorem box30328_19_gram319_run : box30328_19_gram307_right.bind (run row30328Orientation.signs 4 0x65b765a7b3a7ba75) = box30328_19_gram319_run0 :=
  box30328_19_gram319_run0_eq

private def box30328_19_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram319_run0 0 0 0 5 (173053319372764) false).map Grid.toRows)
private def box30328_19_gram319_left : Option (Grid 12) := box30328_19_gram319_leftRows.map Grid.ofRows
private theorem box30328_19_gram319_left_eq : splitChild? row30328Orientation.signs box30328_19_gram319_run0 0 0 0 5 (173053319372764) false = box30328_19_gram319_left := by decide +kernel

private def box30328_19_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram319_run0 0 0 0 5 (173053319372764) true).map Grid.toRows)
private def box30328_19_gram319_right : Option (Grid 12) := box30328_19_gram319_rightRows.map Grid.ofRows
private theorem box30328_19_gram319_right_eq : splitChild? row30328Orientation.signs box30328_19_gram319_run0 0 0 0 5 (173053319372764) true = box30328_19_gram319_right := by decide +kernel

private def box30328_19_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram319_left.bind (run row30328Orientation.signs 25 0x72b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_19_gram320_run0 : Option (Grid 12) := box30328_19_gram320_run0Rows.map Grid.ofRows
private theorem box30328_19_gram320_run0_eq : (box30328_19_gram319_left.bind (run row30328Orientation.signs 25 0x72b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150)) = box30328_19_gram320_run0 := by decide +kernel

private theorem box30328_19_gram320_run : box30328_19_gram319_left.bind (run row30328Orientation.signs 25 0x72b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150) = box30328_19_gram320_run0 :=
  box30328_19_gram320_run0_eq

private def box30328_19_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram320_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram320_left : Option (Grid 12) := box30328_19_gram320_leftRows.map Grid.ofRows
private theorem box30328_19_gram320_left_eq : splitChild? row30328Orientation.signs box30328_19_gram320_run0 0 0 0 7 (104195473702612) false = box30328_19_gram320_left := by decide +kernel

private def box30328_19_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram320_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram320_right : Option (Grid 12) := box30328_19_gram320_rightRows.map Grid.ofRows
private theorem box30328_19_gram320_right_eq : splitChild? row30328Orientation.signs box30328_19_gram320_run0 0 0 0 7 (104195473702612) true = box30328_19_gram320_right := by decide +kernel

private def box30328_19_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram320_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b27172a032707120))).map Grid.toRows)
private def box30328_19_gram321_run0 : Option (Grid 12) := box30328_19_gram321_run0Rows.map Grid.ofRows
private theorem box30328_19_gram321_run0_eq : (box30328_19_gram320_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b27172a032707120)) = box30328_19_gram321_run0 := by decide +kernel

private def box30328_19_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram321_run0.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b5))).map Grid.toRows)
private def box30328_19_gram321_run32 : Option (Grid 12) := box30328_19_gram321_run32Rows.map Grid.ofRows
private theorem box30328_19_gram321_run32_eq : (box30328_19_gram321_run0.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b5)) = box30328_19_gram321_run32 := by decide +kernel

private def box30328_19_gram321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram321_run32.bind (run row30328Orientation.signs 10 0x76535382653232a0825063b8a3b753b782b680b6))).map Grid.toRows)
private def box30328_19_gram321_run64 : Option (Grid 12) := box30328_19_gram321_run64Rows.map Grid.ofRows
private theorem box30328_19_gram321_run64_eq : (box30328_19_gram321_run32.bind (run row30328Orientation.signs 10 0x76535382653232a0825063b8a3b753b782b680b6)) = box30328_19_gram321_run64 := by decide +kernel

private theorem box30328_19_gram321_run : box30328_19_gram320_left.bind (run row30328Orientation.signs 74 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b27172a032707120) = box30328_19_gram321_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b27172a032707120 box30328_19_gram321_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b5 box30328_19_gram321_run32_eq (box30328_19_gram321_run64_eq))

def box30328_19_gram321 : Tree 12 := .close 74 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b572b5b1a58675b275876565723172a0726072b052b271b071a051a1b071b03270b3107210a0b7a2b572b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b27172a032707120
private theorem box30328_19_gram321_checked : box30328_19_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram320_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram321_run (by decide +kernel)

private def box30328_19_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram320_right.bind (run row30328Orientation.signs 32 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052b2a072a032707130a2b572b5a0b571a5b0a53172b052a1b0b2a072a032707130312072b5a0b571a5b052a1b0b2a072a032a0a370b0a5a0736372b052b2a03270))).map Grid.toRows)
private def box30328_19_gram322_run0 : Option (Grid 12) := box30328_19_gram322_run0Rows.map Grid.ofRows
private theorem box30328_19_gram322_run0_eq : (box30328_19_gram320_right.bind (run row30328Orientation.signs 32 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052b2a072a032707130a2b572b5a0b571a5b0a53172b052a1b0b2a072a032707130312072b5a0b571a5b052a1b0b2a072a032a0a370b0a5a0736372b052b2a03270)) = box30328_19_gram322_run0 := by decide +kernel

private def box30328_19_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram322_run0.bind (run row30328Orientation.signs 32 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052))).map Grid.toRows)
private def box30328_19_gram322_run32 : Option (Grid 12) := box30328_19_gram322_run32Rows.map Grid.ofRows
private theorem box30328_19_gram322_run32_eq : (box30328_19_gram322_run0.bind (run row30328Orientation.signs 32 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052)) = box30328_19_gram322_run32 := by decide +kernel

private def box30328_19_gram322_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram322_run32.bind (run row30328Orientation.signs 20 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a0))).map Grid.toRows)
private def box30328_19_gram322_run64 : Option (Grid 12) := box30328_19_gram322_run64Rows.map Grid.ofRows
private theorem box30328_19_gram322_run64_eq : (box30328_19_gram322_run32.bind (run row30328Orientation.signs 20 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a0)) = box30328_19_gram322_run64 := by decide +kernel

private theorem box30328_19_gram322_run : box30328_19_gram320_right.bind (run row30328Orientation.signs 84 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052b2a072a032707130a2b572b5a0b571a5b0a53172b052a1b0b2a072a032707130312072b5a0b571a5b052a1b0b2a072a032a0a370b0a5a0736372b052b2a03270) = box30328_19_gram322_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052b2a072a032707130a2b572b5a0b571a5b0a53172b052a1b0b2a072a032707130312072b5a0b571a5b052a1b0b2a072a032a0a370b0a5a0736372b052b2a03270 box30328_19_gram322_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052 box30328_19_gram322_run32_eq (box30328_19_gram322_run64_eq))

def box30328_19_gram322 : Tree 12 := .close 84 0x76535382652063b882b660738653825365326370b31063b8b1a5a1758673827387536072b07172a063707130b3105310321063b8a2b5b0523170b31072b5b1a571a5b0a58675b2756572a17231726072b052b27172a032707130a2b572b5a0b571a5a1723172b052b2a072a032707130a2b572b5a0b571a5b0a53172b052a1b0b2a072a032707130312072b5a0b571a5b052a1b0b2a072a032a0a370b0a5a0736372b052b2a03270
private theorem box30328_19_gram322_checked : box30328_19_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram320_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram322_run (by decide +kernel)

def box30328_19_gram320 : Tree 12 := .split 25 0x72b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150 0 7 (104195473702612) box30328_19_gram321 box30328_19_gram322
private theorem box30328_19_gram320_checked : box30328_19_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram319_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram320_run box30328_19_gram320_left_eq box30328_19_gram320_right_eq box30328_19_gram321_checked box30328_19_gram322_checked

private def box30328_19_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram319_right.bind (run row30328Orientation.signs 32 0xa2b572b5b1a571a5a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b0a5b052b2a0b052b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_19_gram323_run0 : Option (Grid 12) := box30328_19_gram323_run0Rows.map Grid.ofRows
private theorem box30328_19_gram323_run0_eq : (box30328_19_gram319_right.bind (run row30328Orientation.signs 32 0xa2b572b5b1a571a5a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b0a5b052b2a0b052b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150)) = box30328_19_gram323_run0 := by decide +kernel

private def box30328_19_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram323_run0.bind (run row30328Orientation.signs 27 0xa2b572b5b1a571a5a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5))).map Grid.toRows)
private def box30328_19_gram323_run32 : Option (Grid 12) := box30328_19_gram323_run32Rows.map Grid.ofRows
private theorem box30328_19_gram323_run32_eq : (box30328_19_gram323_run0.bind (run row30328Orientation.signs 27 0xa2b572b5b1a571a5a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5)) = box30328_19_gram323_run32 := by decide +kernel

private theorem box30328_19_gram323_run : box30328_19_gram319_right.bind (run row30328Orientation.signs 59 0xa2b572b5b1a571a5a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b0a5b052b2a0b052b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150) = box30328_19_gram323_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0xa2b572b5b1a571a5a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b0a5b052b2a0b052b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150 box30328_19_gram323_run0_eq (box30328_19_gram323_run32_eq)

private def box30328_19_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram323_run32 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram323_left : Option (Grid 12) := box30328_19_gram323_leftRows.map Grid.ofRows
private theorem box30328_19_gram323_left_eq : splitChild? row30328Orientation.signs box30328_19_gram323_run32 0 0 0 7 (104195473702612) false = box30328_19_gram323_left := by decide +kernel

private def box30328_19_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram323_run32 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram323_right : Option (Grid 12) := box30328_19_gram323_rightRows.map Grid.ofRows
private theorem box30328_19_gram323_right_eq : splitChild? row30328Orientation.signs box30328_19_gram323_run32 0 0 0 7 (104195473702612) true = box30328_19_gram323_right := by decide +kernel

private def box30328_19_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram323_left.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5b275a1753172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b27172a0327071207210))).map Grid.toRows)
private def box30328_19_gram324_run0 : Option (Grid 12) := box30328_19_gram324_run0Rows.map Grid.ofRows
private theorem box30328_19_gram324_run0_eq : (box30328_19_gram323_left.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5b275a1753172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b27172a0327071207210)) = box30328_19_gram324_run0 := by decide +kernel

private def box30328_19_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram324_run0.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071))).map Grid.toRows)
private def box30328_19_gram324_run32 : Option (Grid 12) := box30328_19_gram324_run32Rows.map Grid.ofRows
private theorem box30328_19_gram324_run32_eq : (box30328_19_gram324_run0.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071)) = box30328_19_gram324_run32 := by decide +kernel

private def box30328_19_gram324_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram324_run32.bind (run row30328Orientation.signs 12 0x8752873232707260763063b882b660738653825360726532))).map Grid.toRows)
private def box30328_19_gram324_run64 : Option (Grid 12) := box30328_19_gram324_run64Rows.map Grid.ofRows
private theorem box30328_19_gram324_run64_eq : (box30328_19_gram324_run32.bind (run row30328Orientation.signs 12 0x8752873232707260763063b882b660738653825360726532)) = box30328_19_gram324_run64 := by decide +kernel

private theorem box30328_19_gram324_run : box30328_19_gram323_left.bind (run row30328Orientation.signs 76 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5b275a1753172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b27172a0327071207210) = box30328_19_gram324_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5b275a1753172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b27172a0327071207210 box30328_19_gram324_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071 box30328_19_gram324_run32_eq (box30328_19_gram324_run64_eq))

def box30328_19_gram324 : Tree 12 := .close 76 0x8752873232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5b275a1753172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b27172a0327071207210
private theorem box30328_19_gram324_checked : box30328_19_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram323_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram324_run (by decide +kernel)

private def box30328_19_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram323_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a072a032a08670317082307130b310a8b7a2b572b5a0b5b1a571a5b2758073a853a37231726072b05287b0a1b0b2a072a032a0a370b0a5a0738073537071303120))).map Grid.toRows)
private def box30328_19_gram325_run0 : Option (Grid 12) := box30328_19_gram325_run0Rows.map Grid.ofRows
private theorem box30328_19_gram325_run0_eq : (box30328_19_gram323_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a072a032a08670317082307130b310a8b7a2b572b5a0b5b1a571a5b2758073a853a37231726072b05287b0a1b0b2a072a032a0a370b0a5a0738073537071303120)) = box30328_19_gram325_run0 := by decide +kernel

private def box30328_19_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram325_run0.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a0))).map Grid.toRows)
private def box30328_19_gram325_run32 : Option (Grid 12) := box30328_19_gram325_run32Rows.map Grid.ofRows
private theorem box30328_19_gram325_run32_eq : (box30328_19_gram325_run0.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a0)) = box30328_19_gram325_run32 := by decide +kernel

private def box30328_19_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram325_run32.bind (run row30328Orientation.signs 9 0x708680767685867587658073607387638762))).map Grid.toRows)
private def box30328_19_gram325_run64 : Option (Grid 12) := box30328_19_gram325_run64Rows.map Grid.ofRows
private theorem box30328_19_gram325_run64_eq : (box30328_19_gram325_run32.bind (run row30328Orientation.signs 9 0x708680767685867587658073607387638762)) = box30328_19_gram325_run64 := by decide +kernel

private theorem box30328_19_gram325_run : box30328_19_gram323_right.bind (run row30328Orientation.signs 73 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a072a032a08670317082307130b310a8b7a2b572b5a0b5b1a571a5b2758073a853a37231726072b05287b0a1b0b2a072a032a0a370b0a5a0738073537071303120) = box30328_19_gram325_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a072a032a08670317082307130b310a8b7a2b572b5a0b5b1a571a5b2758073a853a37231726072b05287b0a1b0b2a072a032a0a370b0a5a0738073537071303120 box30328_19_gram325_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a0 box30328_19_gram325_run32_eq (box30328_19_gram325_run64_eq))

def box30328_19_gram325 : Tree 12 := .close 73 0x7086807676858675876580736073876387628732653232a08730531063b882b6a2b5b2758673807387538253a372805232a063703170b310531063b882b6a2b5a0b5b1a571a5a372a1726072b052b2a082a072a032a08670317082307130b310a8b7a2b572b5a0b5b1a571a5b2758073a853a37231726072b05287b0a1b0b2a072a032a0a370b0a5a0738073537071303120
private theorem box30328_19_gram325_checked : box30328_19_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram323_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram325_run (by decide +kernel)

def box30328_19_gram323 : Tree 12 := .split 59 0xa2b572b5b1a571a5a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b0a5b052b2a0b052b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150 0 7 (104195473702612) box30328_19_gram324 box30328_19_gram325
private theorem box30328_19_gram323_checked : box30328_19_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram319_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram323_run box30328_19_gram323_left_eq box30328_19_gram323_right_eq box30328_19_gram324_checked box30328_19_gram325_checked

def box30328_19_gram319 : Tree 12 := .split 4 0x65b765a7b3a7ba75 0 5 (173053319372764) box30328_19_gram320 box30328_19_gram323
private theorem box30328_19_gram319_checked : box30328_19_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram307_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram319_run box30328_19_gram319_left_eq box30328_19_gram319_right_eq box30328_19_gram320_checked box30328_19_gram323_checked

def box30328_19_gram307 : Tree 12 := .split 1 0xa073 5 7 (-143714477694947) box30328_19_gram308 box30328_19_gram319
theorem box30328_19_gram307_checked : box30328_19_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram297_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram307_run box30328_19_gram307_left_eq box30328_19_gram307_right_eq box30328_19_gram308_checked box30328_19_gram319_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
