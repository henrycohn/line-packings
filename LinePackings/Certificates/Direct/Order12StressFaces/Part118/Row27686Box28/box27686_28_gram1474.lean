module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1473_left.bind (run row27686Orientation.signs 2 0x708387a1))).map Grid.toRows)
private def box27686_28_gram1474_run0 : Option (Grid 12) := box27686_28_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1474_run0_eq : (box27686_28_gram1473_left.bind (run row27686Orientation.signs 2 0x708387a1)) = box27686_28_gram1474_run0 := by decide +kernel

private theorem box27686_28_gram1474_run : box27686_28_gram1473_left.bind (run row27686Orientation.signs 2 0x708387a1) = box27686_28_gram1474_run0 :=
  box27686_28_gram1474_run0_eq

private def box27686_28_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1474_run0 0 0 1 7 (-49896555589790) false).map Grid.toRows)
private def box27686_28_gram1474_left : Option (Grid 12) := box27686_28_gram1474_leftRows.map Grid.ofRows
private theorem box27686_28_gram1474_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1474_run0 0 0 1 7 (-49896555589790) false = box27686_28_gram1474_left := by decide +kernel

private def box27686_28_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1474_run0 0 0 1 7 (-49896555589790) true).map Grid.toRows)
private def box27686_28_gram1474_right : Option (Grid 12) := box27686_28_gram1474_rightRows.map Grid.ofRows
private theorem box27686_28_gram1474_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1474_run0 0 0 1 7 (-49896555589790) true = box27686_28_gram1474_right := by decide +kernel

private def box27686_28_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1474_left.bind (run row27686Orientation.signs 11 0x8174817387a18490983084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_28_gram1475_run0 : Option (Grid 12) := box27686_28_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1475_run0_eq : (box27686_28_gram1474_left.bind (run row27686Orientation.signs 11 0x8174817387a18490983084a78173807387a1a4717031)) = box27686_28_gram1475_run0 := by decide +kernel

private theorem box27686_28_gram1475_run : box27686_28_gram1474_left.bind (run row27686Orientation.signs 11 0x8174817387a18490983084a78173807387a1a4717031) = box27686_28_gram1475_run0 :=
  box27686_28_gram1475_run0_eq

def box27686_28_gram1475 : Tree 12 := .close 11 0x8174817387a18490983084a78173807387a1a4717031
private theorem box27686_28_gram1475_checked : box27686_28_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1474_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1475_run (by decide +kernel)

private def box27686_28_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1474_right.bind (run row27686Orientation.signs 4 0x9273327075a17031))).map Grid.toRows)
private def box27686_28_gram1476_run0 : Option (Grid 12) := box27686_28_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1476_run0_eq : (box27686_28_gram1474_right.bind (run row27686Orientation.signs 4 0x9273327075a17031)) = box27686_28_gram1476_run0 := by decide +kernel

private theorem box27686_28_gram1476_run : box27686_28_gram1474_right.bind (run row27686Orientation.signs 4 0x9273327075a17031) = box27686_28_gram1476_run0 :=
  box27686_28_gram1476_run0_eq

private def box27686_28_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1476_run0 0 0 3 7 (103288366973610) false).map Grid.toRows)
private def box27686_28_gram1476_left : Option (Grid 12) := box27686_28_gram1476_leftRows.map Grid.ofRows
private theorem box27686_28_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1476_run0 0 0 3 7 (103288366973610) false = box27686_28_gram1476_left := by decide +kernel

private def box27686_28_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1476_run0 0 0 3 7 (103288366973610) true).map Grid.toRows)
private def box27686_28_gram1476_right : Option (Grid 12) := box27686_28_gram1476_rightRows.map Grid.ofRows
private theorem box27686_28_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1476_run0 0 0 3 7 (103288366973610) true = box27686_28_gram1476_right := by decide +kernel

private def box27686_28_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1476_left.bind (run row27686Orientation.signs 12 0xb783b0836372918032709830b3a8807376536372a3717031))).map Grid.toRows)
private def box27686_28_gram1477_run0 : Option (Grid 12) := box27686_28_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1477_run0_eq : (box27686_28_gram1476_left.bind (run row27686Orientation.signs 12 0xb783b0836372918032709830b3a8807376536372a3717031)) = box27686_28_gram1477_run0 := by decide +kernel

private theorem box27686_28_gram1477_run : box27686_28_gram1476_left.bind (run row27686Orientation.signs 12 0xb783b0836372918032709830b3a8807376536372a3717031) = box27686_28_gram1477_run0 :=
  box27686_28_gram1477_run0_eq

private def box27686_28_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1477_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1477_left : Option (Grid 12) := box27686_28_gram1477_leftRows.map Grid.ofRows
private theorem box27686_28_gram1477_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1477_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1477_left := by decide +kernel

private def box27686_28_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1477_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1477_right : Option (Grid 12) := box27686_28_gram1477_rightRows.map Grid.ofRows
private theorem box27686_28_gram1477_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1477_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1477_right := by decide +kernel

private def box27686_28_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1477_left.bind (run row27686Orientation.signs 20 0x8490637098406087607270814081807387a184a184909831903191838173765387a175a1a471a451))).map Grid.toRows)
private def box27686_28_gram1478_run0 : Option (Grid 12) := box27686_28_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1478_run0_eq : (box27686_28_gram1477_left.bind (run row27686Orientation.signs 20 0x8490637098406087607270814081807387a184a184909831903191838173765387a175a1a471a451)) = box27686_28_gram1478_run0 := by decide +kernel

private theorem box27686_28_gram1478_run : box27686_28_gram1477_left.bind (run row27686Orientation.signs 20 0x8490637098406087607270814081807387a184a184909831903191838173765387a175a1a471a451) = box27686_28_gram1478_run0 :=
  box27686_28_gram1478_run0_eq

private def box27686_28_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1478_run0 0 0 1 7 (-39337458924250) false).map Grid.toRows)
private def box27686_28_gram1478_left : Option (Grid 12) := box27686_28_gram1478_leftRows.map Grid.ofRows
private theorem box27686_28_gram1478_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1478_run0 0 0 1 7 (-39337458924250) false = box27686_28_gram1478_left := by decide +kernel

private def box27686_28_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1478_run0 0 0 1 7 (-39337458924250) true).map Grid.toRows)
private def box27686_28_gram1478_right : Option (Grid 12) := box27686_28_gram1478_rightRows.map Grid.ofRows
private theorem box27686_28_gram1478_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1478_run0 0 0 1 7 (-39337458924250) true = box27686_28_gram1478_right := by decide +kernel

private def box27686_28_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1478_left.bind (run row27686Orientation.signs 3 0x8174817387a1))).map Grid.toRows)
private def box27686_28_gram1479_run0 : Option (Grid 12) := box27686_28_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1479_run0_eq : (box27686_28_gram1478_left.bind (run row27686Orientation.signs 3 0x8174817387a1)) = box27686_28_gram1479_run0 := by decide +kernel

private theorem box27686_28_gram1479_run : box27686_28_gram1478_left.bind (run row27686Orientation.signs 3 0x8174817387a1) = box27686_28_gram1479_run0 :=
  box27686_28_gram1479_run0_eq

def box27686_28_gram1479 : Tree 12 := .close 3 0x8174817387a1
private theorem box27686_28_gram1479_checked : box27686_28_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1478_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1479_run (by decide +kernel)

private def box27686_28_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1478_right.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a6537653607287a184a182a1708140815371a451854175419031849063708640608764a59183527381738073a6537653607287a175a154a1a471a371537175417031))).map Grid.toRows)
private def box27686_28_gram1480_run0 : Option (Grid 12) := box27686_28_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1480_run0_eq : (box27686_28_gram1478_right.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a6537653607287a184a182a1708140815371a451854175419031849063708640608764a59183527381738073a6537653607287a175a154a1a471a371537175417031)) = box27686_28_gram1480_run0 := by decide +kernel

private def box27686_28_gram1480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1480_run0.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a653))).map Grid.toRows)
private def box27686_28_gram1480_run32 : Option (Grid 12) := box27686_28_gram1480_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1480_run32_eq : (box27686_28_gram1480_run0.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a653)) = box27686_28_gram1480_run32 := by decide +kernel

private def box27686_28_gram1480_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1480_run32.bind (run row27686Orientation.signs 5 0x80b990b8807370828072))).map Grid.toRows)
private def box27686_28_gram1480_run64 : Option (Grid 12) := box27686_28_gram1480_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1480_run64_eq : (box27686_28_gram1480_run32.bind (run row27686Orientation.signs 5 0x80b990b8807370828072)) = box27686_28_gram1480_run64 := by decide +kernel

private theorem box27686_28_gram1480_run : box27686_28_gram1478_right.bind (run row27686Orientation.signs 69 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a6537653607287a184a182a1708140815371a451854175419031849063708640608764a59183527381738073a6537653607287a175a154a1a471a371537175417031) = box27686_28_gram1480_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a6537653607287a184a182a1708140815371a451854175419031849063708640608764a59183527381738073a6537653607287a175a154a1a471a371537175417031 box27686_28_gram1480_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a653 box27686_28_gram1480_run32_eq (box27686_28_gram1480_run64_eq))

def box27686_28_gram1480 : Tree 12 := .close 69 0x80b990b8807370828072b0627081872198402130321032872187608782b6b28582735273217380737653b25387a184a184906370327098408640b3986087b58664a5857381738073a6537653607287a184a182a1708140815371a451854175419031849063708640608764a59183527381738073a6537653607287a175a154a1a471a371537175417031
private theorem box27686_28_gram1480_checked : box27686_28_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1478_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1480_run (by decide +kernel)

def box27686_28_gram1478 : Tree 12 := .split 20 0x8490637098406087607270814081807387a184a184909831903191838173765387a175a1a471a451 1 7 (-39337458924250) box27686_28_gram1479 box27686_28_gram1480
private theorem box27686_28_gram1478_checked : box27686_28_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1477_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1478_run box27686_28_gram1478_left_eq box27686_28_gram1478_right_eq box27686_28_gram1479_checked box27686_28_gram1480_checked

private def box27686_28_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1477_right.bind (run row27686Orientation.signs 5 0x9183817387a184738173))).map Grid.toRows)
private def box27686_28_gram1481_run0 : Option (Grid 12) := box27686_28_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1481_run0_eq : (box27686_28_gram1477_right.bind (run row27686Orientation.signs 5 0x9183817387a184738173)) = box27686_28_gram1481_run0 := by decide +kernel

private theorem box27686_28_gram1481_run : box27686_28_gram1477_right.bind (run row27686Orientation.signs 5 0x9183817387a184738173) = box27686_28_gram1481_run0 :=
  box27686_28_gram1481_run0_eq

private def box27686_28_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1481_run0 0 0 1 7 (-39337458924250) false).map Grid.toRows)
private def box27686_28_gram1481_left : Option (Grid 12) := box27686_28_gram1481_leftRows.map Grid.ofRows
private theorem box27686_28_gram1481_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1481_run0 0 0 1 7 (-39337458924250) false = box27686_28_gram1481_left := by decide +kernel

private def box27686_28_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1481_run0 0 0 1 7 (-39337458924250) true).map Grid.toRows)
private def box27686_28_gram1481_right : Option (Grid 12) := box27686_28_gram1481_rightRows.map Grid.ofRows
private theorem box27686_28_gram1481_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1481_run0 0 0 1 7 (-39337458924250) true = box27686_28_gram1481_right := by decide +kernel

private def box27686_28_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1481_left.bind (run row27686Orientation.signs 14 0x80944081847190318490917497839183817387a184a19871a4719741))).map Grid.toRows)
private def box27686_28_gram1482_run0 : Option (Grid 12) := box27686_28_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1482_run0_eq : (box27686_28_gram1481_left.bind (run row27686Orientation.signs 14 0x80944081847190318490917497839183817387a184a19871a4719741)) = box27686_28_gram1482_run0 := by decide +kernel

private theorem box27686_28_gram1482_run : box27686_28_gram1481_left.bind (run row27686Orientation.signs 14 0x80944081847190318490917497839183817387a184a19871a4719741) = box27686_28_gram1482_run0 :=
  box27686_28_gram1482_run0_eq

def box27686_28_gram1482 : Tree 12 := .close 14 0x80944081847190318490917497839183817387a184a19871a4719741
private theorem box27686_28_gram1482_checked : box27686_28_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1481_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1482_run (by decide +kernel)

private def box27686_28_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1481_right.bind (run row27686Orientation.signs 30 0xb781a2718490b1806370b0986087b1939783217376534081857154715371983190316370327061759183817380737653607287a175a184a1a4717031))).map Grid.toRows)
private def box27686_28_gram1483_run0 : Option (Grid 12) := box27686_28_gram1483_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1483_run0_eq : (box27686_28_gram1481_right.bind (run row27686Orientation.signs 30 0xb781a2718490b1806370b0986087b1939783217376534081857154715371983190316370327061759183817380737653607287a175a184a1a4717031)) = box27686_28_gram1483_run0 := by decide +kernel

private theorem box27686_28_gram1483_run : box27686_28_gram1481_right.bind (run row27686Orientation.signs 30 0xb781a2718490b1806370b0986087b1939783217376534081857154715371983190316370327061759183817380737653607287a175a184a1a4717031) = box27686_28_gram1483_run0 :=
  box27686_28_gram1483_run0_eq

private def box27686_28_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1483_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram1483_left : Option (Grid 12) := box27686_28_gram1483_leftRows.map Grid.ofRows
private theorem box27686_28_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1483_run0 0 0 3 7 (97407459372753) false = box27686_28_gram1483_left := by decide +kernel

private def box27686_28_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1483_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram1483_right : Option (Grid 12) := box27686_28_gram1483_rightRows.map Grid.ofRows
private theorem box27686_28_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1483_run0 0 0 3 7 (97407459372753) true = box27686_28_gram1483_right := by decide +kernel

private def box27686_28_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1483_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b09880737082b062608782b6b28582738073b253763287a185a184a14081864063a8b398b58664a55273a653a67198318490637032708640608764a591838573817361738073a65376536072a37153717031))).map Grid.toRows)
private def box27686_28_gram1484_run0 : Option (Grid 12) := box27686_28_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1484_run0_eq : (box27686_28_gram1483_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b09880737082b062608782b6b28582738073b253763287a185a184a14081864063a8b398b58664a55273a653a67198318490637032708640608764a591838573817361738073a65376536072a37153717031)) = box27686_28_gram1484_run0 := by decide +kernel

private def box27686_28_gram1484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1484_run0.bind (run row27686Orientation.signs 13 0xb490b48080b990b8b09880737082b062608782b6b28582738073))).map Grid.toRows)
private def box27686_28_gram1484_run32 : Option (Grid 12) := box27686_28_gram1484_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1484_run32_eq : (box27686_28_gram1484_run0.bind (run row27686Orientation.signs 13 0xb490b48080b990b8b09880737082b062608782b6b28582738073)) = box27686_28_gram1484_run32 := by decide +kernel

private theorem box27686_28_gram1484_run : box27686_28_gram1483_left.bind (run row27686Orientation.signs 45 0xb490b48080b990b8b09880737082b062608782b6b28582738073b253763287a185a184a14081864063a8b398b58664a55273a653a67198318490637032708640608764a591838573817361738073a65376536072a37153717031) = box27686_28_gram1484_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb490b48080b990b8b09880737082b062608782b6b28582738073b253763287a185a184a14081864063a8b398b58664a55273a653a67198318490637032708640608764a591838573817361738073a65376536072a37153717031 box27686_28_gram1484_run0_eq (box27686_28_gram1484_run32_eq)

def box27686_28_gram1484 : Tree 12 := .close 45 0xb490b48080b990b8b09880737082b062608782b6b28582738073b253763287a185a184a14081864063a8b398b58664a55273a653a67198318490637032708640608764a591838573817361738073a65376536072a37153717031
private theorem box27686_28_gram1484_checked : box27686_28_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1483_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1484_run (by decide +kernel)

private def box27686_28_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1483_right.bind (run row27686Orientation.signs 32 0x98b08073b062b281b180b098b297b1976087978391838273817321737653925387a182a1b7819541983192a0b18063703270b1976087a983918352738173a07380737653b0726072a37197317031))).map Grid.toRows)
private def box27686_28_gram1485_run0 : Option (Grid 12) := box27686_28_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1485_run0_eq : (box27686_28_gram1483_right.bind (run row27686Orientation.signs 32 0x98b08073b062b281b180b098b297b1976087978391838273817321737653925387a182a1b7819541983192a0b18063703270b1976087a983918352738173a07380737653b0726072a37197317031)) = box27686_28_gram1485_run0 := by decide +kernel

private def box27686_28_gram1485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1485_run0.bind (run row27686Orientation.signs 7 0x98b08073b062b281b180b098b297))).map Grid.toRows)
private def box27686_28_gram1485_run32 : Option (Grid 12) := box27686_28_gram1485_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1485_run32_eq : (box27686_28_gram1485_run0.bind (run row27686Orientation.signs 7 0x98b08073b062b281b180b098b297)) = box27686_28_gram1485_run32 := by decide +kernel

private theorem box27686_28_gram1485_run : box27686_28_gram1483_right.bind (run row27686Orientation.signs 39 0x98b08073b062b281b180b098b297b1976087978391838273817321737653925387a182a1b7819541983192a0b18063703270b1976087a983918352738173a07380737653b0726072a37197317031) = box27686_28_gram1485_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b08073b062b281b180b098b297b1976087978391838273817321737653925387a182a1b7819541983192a0b18063703270b1976087a983918352738173a07380737653b0726072a37197317031 box27686_28_gram1485_run0_eq (box27686_28_gram1485_run32_eq)

def box27686_28_gram1485 : Tree 12 := .close 39 0x98b08073b062b281b180b098b297b1976087978391838273817321737653925387a182a1b7819541983192a0b18063703270b1976087a983918352738173a07380737653b0726072a37197317031
private theorem box27686_28_gram1485_checked : box27686_28_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1483_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1485_run (by decide +kernel)

def box27686_28_gram1483 : Tree 12 := .split 30 0xb781a2718490b1806370b0986087b1939783217376534081857154715371983190316370327061759183817380737653607287a175a184a1a4717031 3 7 (97407459372753) box27686_28_gram1484 box27686_28_gram1485
private theorem box27686_28_gram1483_checked : box27686_28_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1481_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1483_run box27686_28_gram1483_left_eq box27686_28_gram1483_right_eq box27686_28_gram1484_checked box27686_28_gram1485_checked

def box27686_28_gram1481 : Tree 12 := .split 5 0x9183817387a184738173 1 7 (-39337458924250) box27686_28_gram1482 box27686_28_gram1483
private theorem box27686_28_gram1481_checked : box27686_28_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1477_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1481_run box27686_28_gram1481_left_eq box27686_28_gram1481_right_eq box27686_28_gram1482_checked box27686_28_gram1483_checked

def box27686_28_gram1477 : Tree 12 := .split 12 0xb783b0836372918032709830b3a8807376536372a3717031 1 10 (40051258604355) box27686_28_gram1478 box27686_28_gram1481
private theorem box27686_28_gram1477_checked : box27686_28_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1476_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1477_run box27686_28_gram1477_left_eq box27686_28_gram1477_right_eq box27686_28_gram1478_checked box27686_28_gram1481_checked

private def box27686_28_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1476_right.bind (run row27686Orientation.signs 18 0x817387a1b781b183b398b1939831b7839183a27381732173a07391439871a37143719731))).map Grid.toRows)
private def box27686_28_gram1486_run0 : Option (Grid 12) := box27686_28_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1486_run0_eq : (box27686_28_gram1476_right.bind (run row27686Orientation.signs 18 0x817387a1b781b183b398b1939831b7839183a27381732173a07391439871a37143719731)) = box27686_28_gram1486_run0 := by decide +kernel

private theorem box27686_28_gram1486_run : box27686_28_gram1476_right.bind (run row27686Orientation.signs 18 0x817387a1b781b183b398b1939831b7839183a27381732173a07391439871a37143719731) = box27686_28_gram1486_run0 :=
  box27686_28_gram1486_run0_eq

private def box27686_28_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1486_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1486_left : Option (Grid 12) := box27686_28_gram1486_leftRows.map Grid.ofRows
private theorem box27686_28_gram1486_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1486_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1486_left := by decide +kernel

private def box27686_28_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1486_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1486_right : Option (Grid 12) := box27686_28_gram1486_rightRows.map Grid.ofRows
private theorem box27686_28_gram1486_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1486_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1486_right := by decide +kernel

private def box27686_28_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1486_left.bind (run row27686Orientation.signs 30 0x90b8b072b2a1ba81b7817081a2719831803121a0b198b197978391837183817387a1b781a0819831973187318031b1979783918371838173807387a1))).map Grid.toRows)
private def box27686_28_gram1487_run0 : Option (Grid 12) := box27686_28_gram1487_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1487_run0_eq : (box27686_28_gram1486_left.bind (run row27686Orientation.signs 30 0x90b8b072b2a1ba81b7817081a2719831803121a0b198b197978391837183817387a1b781a0819831973187318031b1979783918371838173807387a1)) = box27686_28_gram1487_run0 := by decide +kernel

private theorem box27686_28_gram1487_run : box27686_28_gram1486_left.bind (run row27686Orientation.signs 30 0x90b8b072b2a1ba81b7817081a2719831803121a0b198b197978391837183817387a1b781a0819831973187318031b1979783918371838173807387a1) = box27686_28_gram1487_run0 :=
  box27686_28_gram1487_run0_eq

def box27686_28_gram1487 : Tree 12 := .close 30 0x90b8b072b2a1ba81b7817081a2719831803121a0b198b197978391837183817387a1b781a0819831973187318031b1979783918371838173807387a1
private theorem box27686_28_gram1487_checked : box27686_28_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1486_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1487_run (by decide +kernel)

private def box27686_28_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1486_right.bind (run row27686Orientation.signs 27 0xb1979783b1839183817387a1b78121a08490b398b1979783b781a0814081a2719831903180318490b197a983978391838173807387a1))).map Grid.toRows)
private def box27686_28_gram1488_run0 : Option (Grid 12) := box27686_28_gram1488_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1488_run0_eq : (box27686_28_gram1486_right.bind (run row27686Orientation.signs 27 0xb1979783b1839183817387a1b78121a08490b398b1979783b781a0814081a2719831903180318490b197a983978391838173807387a1)) = box27686_28_gram1488_run0 := by decide +kernel

private theorem box27686_28_gram1488_run : box27686_28_gram1486_right.bind (run row27686Orientation.signs 27 0xb1979783b1839183817387a1b78121a08490b398b1979783b781a0814081a2719831903180318490b197a983978391838173807387a1) = box27686_28_gram1488_run0 :=
  box27686_28_gram1488_run0_eq

private def box27686_28_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1488_run0 0 0 1 7 (-39337458924250) false).map Grid.toRows)
private def box27686_28_gram1488_left : Option (Grid 12) := box27686_28_gram1488_leftRows.map Grid.ofRows
private theorem box27686_28_gram1488_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1488_run0 0 0 1 7 (-39337458924250) false = box27686_28_gram1488_left := by decide +kernel

private def box27686_28_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1488_run0 0 0 1 7 (-39337458924250) true).map Grid.toRows)
private def box27686_28_gram1488_right : Option (Grid 12) := box27686_28_gram1488_rightRows.map Grid.ofRows
private theorem box27686_28_gram1488_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1488_run0 0 0 1 7 (-39337458924250) true = box27686_28_gram1488_right := by decide +kernel

private def box27686_28_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1488_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_28_gram1489_run0 : Option (Grid 12) := box27686_28_gram1489_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1489_run0_eq : (box27686_28_gram1488_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_28_gram1489_run0 := by decide +kernel

private theorem box27686_28_gram1489_run : box27686_28_gram1488_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_28_gram1489_run0 :=
  box27686_28_gram1489_run0_eq

def box27686_28_gram1489 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_28_gram1489_checked : box27686_28_gram1489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1488_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1489_run (by decide +kernel)

private def box27686_28_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1488_right.bind (run row27686Orientation.signs 26 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a27197317031))).map Grid.toRows)
private def box27686_28_gram1490_run0 : Option (Grid 12) := box27686_28_gram1490_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1490_run0_eq : (box27686_28_gram1488_right.bind (run row27686Orientation.signs 26 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a27197317031)) = box27686_28_gram1490_run0 := by decide +kernel

private theorem box27686_28_gram1490_run : box27686_28_gram1488_right.bind (run row27686Orientation.signs 26 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a27197317031) = box27686_28_gram1490_run0 :=
  box27686_28_gram1490_run0_eq

def box27686_28_gram1490 : Tree 12 := .close 26 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a27197317031
private theorem box27686_28_gram1490_checked : box27686_28_gram1490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1488_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1490_run (by decide +kernel)

def box27686_28_gram1488 : Tree 12 := .split 27 0xb1979783b1839183817387a1b78121a08490b398b1979783b781a0814081a2719831903180318490b197a983978391838173807387a1 1 7 (-39337458924250) box27686_28_gram1489 box27686_28_gram1490
private theorem box27686_28_gram1488_checked : box27686_28_gram1488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1486_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1488_run box27686_28_gram1488_left_eq box27686_28_gram1488_right_eq box27686_28_gram1489_checked box27686_28_gram1490_checked

def box27686_28_gram1486 : Tree 12 := .split 18 0x817387a1b781b183b398b1939831b7839183a27381732173a07391439871a37143719731 1 10 (40051258604355) box27686_28_gram1487 box27686_28_gram1488
private theorem box27686_28_gram1486_checked : box27686_28_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1476_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1486_run box27686_28_gram1486_left_eq box27686_28_gram1486_right_eq box27686_28_gram1487_checked box27686_28_gram1488_checked

def box27686_28_gram1476 : Tree 12 := .split 4 0x9273327075a17031 3 7 (103288366973610) box27686_28_gram1477 box27686_28_gram1486
private theorem box27686_28_gram1476_checked : box27686_28_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1474_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1476_run box27686_28_gram1476_left_eq box27686_28_gram1476_right_eq box27686_28_gram1477_checked box27686_28_gram1486_checked

def box27686_28_gram1474 : Tree 12 := .split 2 0x708387a1 1 7 (-49896555589790) box27686_28_gram1475 box27686_28_gram1476
theorem box27686_28_gram1474_checked : box27686_28_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1473_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1474_run box27686_28_gram1474_left_eq box27686_28_gram1474_right_eq box27686_28_gram1475_checked box27686_28_gram1476_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
