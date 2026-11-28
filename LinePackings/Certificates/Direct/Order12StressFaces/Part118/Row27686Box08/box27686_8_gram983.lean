module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram982_left.bind (run row27686Orientation.signs 14 0x7183817387a173817183817387a1738187317183817387a1718387a1))).map Grid.toRows)
private def box27686_8_gram983_run0 : Option (Grid 12) := box27686_8_gram983_run0Rows.map Grid.ofRows
private theorem box27686_8_gram983_run0_eq : (box27686_8_gram982_left.bind (run row27686Orientation.signs 14 0x7183817387a173817183817387a1738187317183817387a1718387a1)) = box27686_8_gram983_run0 := by decide +kernel

private theorem box27686_8_gram983_run : box27686_8_gram982_left.bind (run row27686Orientation.signs 14 0x7183817387a173817183817387a1738187317183817387a1718387a1) = box27686_8_gram983_run0 :=
  box27686_8_gram983_run0_eq

private def box27686_8_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram983_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram983_left : Option (Grid 12) := box27686_8_gram983_leftRows.map Grid.ofRows
private theorem box27686_8_gram983_left_eq : splitChild? row27686Orientation.signs box27686_8_gram983_run0 0 0 1 10 (41348115526885) false = box27686_8_gram983_left := by decide +kernel

private def box27686_8_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram983_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram983_right : Option (Grid 12) := box27686_8_gram983_rightRows.map Grid.ofRows
private theorem box27686_8_gram983_right_eq : splitChild? row27686Orientation.signs box27686_8_gram983_run0 0 0 1 10 (41348115526885) true = box27686_8_gram983_right := by decide +kernel

private def box27686_8_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram983_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b781738170814081547176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a38761a5718381738073914387a175a173814371))).map Grid.toRows)
private def box27686_8_gram984_run0 : Option (Grid 12) := box27686_8_gram984_run0Rows.map Grid.ofRows
private theorem box27686_8_gram984_run0_eq : (box27686_8_gram983_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b781738170814081547176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a38761a5718381738073914387a175a173814371)) = box27686_8_gram984_run0 := by decide +kernel

private def box27686_8_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram984_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b78173817081408154717651983197318731903180318490))).map Grid.toRows)
private def box27686_8_gram984_run32 : Option (Grid 12) := box27686_8_gram984_run32Rows.map Grid.ofRows
private theorem box27686_8_gram984_run32_eq : (box27686_8_gram984_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b78173817081408154717651983197318731903180318490)) = box27686_8_gram984_run32 := by decide +kernel

private def box27686_8_gram984_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram984_run32.bind (run row27686Orientation.signs 7 0x32103287218782b67183217387a1))).map Grid.toRows)
private def box27686_8_gram984_run64 : Option (Grid 12) := box27686_8_gram984_run64Rows.map Grid.ofRows
private theorem box27686_8_gram984_run64_eq : (box27686_8_gram984_run32.bind (run row27686Orientation.signs 7 0x32103287218782b67183217387a1)) = box27686_8_gram984_run64 := by decide +kernel

private theorem box27686_8_gram984_run : box27686_8_gram983_left.bind (run row27686Orientation.signs 71 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b781738170814081547176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a38761a5718381738073914387a175a173814371) = box27686_8_gram984_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b781738170814081547176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a38761a5718381738073914387a175a173814371 box27686_8_gram984_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b78173817081408154717651983197318731903180318490 box27686_8_gram984_run32_eq (box27686_8_gram984_run64_eq))

def box27686_8_gram984 : Tree 12 := .close 71 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b781738170814081547176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a38761a5718381738073914387a175a173814371
private theorem box27686_8_gram984_checked : box27686_8_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram983_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram984_run (by decide +kernel)

private def box27686_8_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram983_right.bind (run row27686Orientation.signs 2 0xa38787a1))).map Grid.toRows)
private def box27686_8_gram985_run0 : Option (Grid 12) := box27686_8_gram985_run0Rows.map Grid.ofRows
private theorem box27686_8_gram985_run0_eq : (box27686_8_gram983_right.bind (run row27686Orientation.signs 2 0xa38787a1)) = box27686_8_gram985_run0 := by decide +kernel

private theorem box27686_8_gram985_run : box27686_8_gram983_right.bind (run row27686Orientation.signs 2 0xa38787a1) = box27686_8_gram985_run0 :=
  box27686_8_gram985_run0_eq

private def box27686_8_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram985_run0 0 0 3 7 (130547031292327) false).map Grid.toRows)
private def box27686_8_gram985_left : Option (Grid 12) := box27686_8_gram985_leftRows.map Grid.ofRows
private theorem box27686_8_gram985_left_eq : splitChild? row27686Orientation.signs box27686_8_gram985_run0 0 0 3 7 (130547031292327) false = box27686_8_gram985_left := by decide +kernel

private def box27686_8_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram985_run0 0 0 3 7 (130547031292327) true).map Grid.toRows)
private def box27686_8_gram985_right : Option (Grid 12) := box27686_8_gram985_rightRows.map Grid.ofRows
private theorem box27686_8_gram985_right_eq : splitChild? row27686Orientation.signs box27686_8_gram985_run0 0 0 3 7 (130547031292327) true = box27686_8_gram985_right := by decide +kernel

private def box27686_8_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram985_left.bind (run row27686Orientation.signs 22 0xb180b098b7838473983190319183b0839273817387a19871803197809180b3a8a3878173a073807397317031))).map Grid.toRows)
private def box27686_8_gram986_run0 : Option (Grid 12) := box27686_8_gram986_run0Rows.map Grid.ofRows
private theorem box27686_8_gram986_run0_eq : (box27686_8_gram985_left.bind (run row27686Orientation.signs 22 0xb180b098b7838473983190319183b0839273817387a19871803197809180b3a8a3878173a073807397317031)) = box27686_8_gram986_run0 := by decide +kernel

private theorem box27686_8_gram986_run : box27686_8_gram985_left.bind (run row27686Orientation.signs 22 0xb180b098b7838473983190319183b0839273817387a19871803197809180b3a8a3878173a073807397317031) = box27686_8_gram986_run0 :=
  box27686_8_gram986_run0_eq

private def box27686_8_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram986_run0 0 0 1 7 (-31352709992817) false).map Grid.toRows)
private def box27686_8_gram986_left : Option (Grid 12) := box27686_8_gram986_leftRows.map Grid.ofRows
private theorem box27686_8_gram986_left_eq : splitChild? row27686Orientation.signs box27686_8_gram986_run0 0 0 1 7 (-31352709992817) false = box27686_8_gram986_left := by decide +kernel

private def box27686_8_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram986_run0 0 0 1 7 (-31352709992817) true).map Grid.toRows)
private def box27686_8_gram986_right : Option (Grid 12) := box27686_8_gram986_rightRows.map Grid.ofRows
private theorem box27686_8_gram986_right_eq : splitChild? row27686Orientation.signs box27686_8_gram986_run0 0 0 1 7 (-31352709992817) true = box27686_8_gram986_right := by decide +kernel

private def box27686_8_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram986_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_8_gram987_run0 : Option (Grid 12) := box27686_8_gram987_run0Rows.map Grid.ofRows
private theorem box27686_8_gram987_run0_eq : (box27686_8_gram986_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_8_gram987_run0 := by decide +kernel

private theorem box27686_8_gram987_run : box27686_8_gram986_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_8_gram987_run0 :=
  box27686_8_gram987_run0_eq

def box27686_8_gram987 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_8_gram987_checked : box27686_8_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram986_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram987_run (by decide +kernel)

private def box27686_8_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram986_right.bind (run row27686Orientation.signs 19 0x6472b7814273217360728571765184909780327075a170814081637143719731873170318490))).map Grid.toRows)
private def box27686_8_gram988_run0 : Option (Grid 12) := box27686_8_gram988_run0Rows.map Grid.ofRows
private theorem box27686_8_gram988_run0_eq : (box27686_8_gram986_right.bind (run row27686Orientation.signs 19 0x6472b7814273217360728571765184909780327075a170814081637143719731873170318490)) = box27686_8_gram988_run0 := by decide +kernel

private theorem box27686_8_gram988_run : box27686_8_gram986_right.bind (run row27686Orientation.signs 19 0x6472b7814273217360728571765184909780327075a170814081637143719731873170318490) = box27686_8_gram988_run0 :=
  box27686_8_gram988_run0_eq

private def box27686_8_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram988_run0 0 0 1 10 (53069703326372) false).map Grid.toRows)
private def box27686_8_gram988_left : Option (Grid 12) := box27686_8_gram988_leftRows.map Grid.ofRows
private theorem box27686_8_gram988_left_eq : splitChild? row27686Orientation.signs box27686_8_gram988_run0 0 0 1 10 (53069703326372) false = box27686_8_gram988_left := by decide +kernel

private def box27686_8_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram988_run0 0 0 1 10 (53069703326372) true).map Grid.toRows)
private def box27686_8_gram988_right : Option (Grid 12) := box27686_8_gram988_rightRows.map Grid.ofRows
private theorem box27686_8_gram988_right_eq : splitChild? row27686Orientation.signs box27686_8_gram988_run0 0 0 1 10 (53069703326372) true = box27686_8_gram988_right := by decide +kernel

private def box27686_8_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram988_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a97198319731803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320))).map Grid.toRows)
private def box27686_8_gram989_run0 : Option (Grid 12) := box27686_8_gram989_run0Rows.map Grid.ofRows
private theorem box27686_8_gram989_run0_eq : (box27686_8_gram988_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a97198319731803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320)) = box27686_8_gram989_run0 := by decide +kernel

private def box27686_8_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram989_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685))).map Grid.toRows)
private def box27686_8_gram989_run32 : Option (Grid 12) := box27686_8_gram989_run32Rows.map Grid.ofRows
private theorem box27686_8_gram989_run32_eq : (box27686_8_gram989_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685)) = box27686_8_gram989_run32 := by decide +kernel

private theorem box27686_8_gram989_run : box27686_8_gram988_left.bind (run row27686Orientation.signs 47 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a97198319731803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320) = box27686_8_gram989_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a97198319731803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320 box27686_8_gram989_run0_eq (box27686_8_gram989_run32_eq)

def box27686_8_gram989 : Tree 12 := .close 47 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a97198319731803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320
private theorem box27686_8_gram989_checked : box27686_8_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram988_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram989_run (by decide +kernel)

private def box27686_8_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram988_right.bind (run row27686Orientation.signs 32 0xb297b19760846072b7817651b19764a561a5b183b7814081645192a0a6908490978096b8b398b19761a5a685607285a184a198318640b781a08170814081a971547164518031b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320))).map Grid.toRows)
private def box27686_8_gram990_run0 : Option (Grid 12) := box27686_8_gram990_run0Rows.map Grid.ofRows
private theorem box27686_8_gram990_run0_eq : (box27686_8_gram988_right.bind (run row27686Orientation.signs 32 0xb297b19760846072b7817651b19764a561a5b183b7814081645192a0a6908490978096b8b398b19761a5a685607285a184a198318640b781a08170814081a971547164518031b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320)) = box27686_8_gram990_run0 := by decide +kernel

private def box27686_8_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram990_run0.bind (run row27686Orientation.signs 19 0xb297b19760846072b7817651b19764a561a5b183b7814081645192a0a6908490978096b8b398))).map Grid.toRows)
private def box27686_8_gram990_run32 : Option (Grid 12) := box27686_8_gram990_run32Rows.map Grid.ofRows
private theorem box27686_8_gram990_run32_eq : (box27686_8_gram990_run0.bind (run row27686Orientation.signs 19 0xb297b19760846072b7817651b19764a561a5b183b7814081645192a0a6908490978096b8b398)) = box27686_8_gram990_run32 := by decide +kernel

private theorem box27686_8_gram990_run : box27686_8_gram988_right.bind (run row27686Orientation.signs 51 0xb297b19760846072b7817651b19764a561a5b183b7814081645192a0a6908490978096b8b398b19761a5a685607285a184a198318640b781a08170814081a971547164518031b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320) = box27686_8_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb297b19760846072b7817651b19764a561a5b183b7814081645192a0a6908490978096b8b398b19761a5a685607285a184a198318640b781a08170814081a971547164518031b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320 box27686_8_gram990_run0_eq (box27686_8_gram990_run32_eq)

private def box27686_8_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram990_run32 0 0 3 7 (119801821894663) false).map Grid.toRows)
private def box27686_8_gram990_left : Option (Grid 12) := box27686_8_gram990_leftRows.map Grid.ofRows
private theorem box27686_8_gram990_left_eq : splitChild? row27686Orientation.signs box27686_8_gram990_run32 0 0 3 7 (119801821894663) false = box27686_8_gram990_left := by decide +kernel

private def box27686_8_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram990_run32 0 0 3 7 (119801821894663) true).map Grid.toRows)
private def box27686_8_gram990_right : Option (Grid 12) := box27686_8_gram990_rightRows.map Grid.ofRows
private theorem box27686_8_gram990_right_eq : splitChild? row27686Orientation.signs box27686_8_gram990_run32 0 0 3 7 (119801821894663) true = box27686_8_gram990_right := by decide +kernel

private def box27686_8_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram990_left.bind (run row27686Orientation.signs 29 0x8760762086b996b860b8b098807396726072b06287a170819831973192a0762060a996b8b297a685a9839783918385738173a073a37170318640))).map Grid.toRows)
private def box27686_8_gram991_run0 : Option (Grid 12) := box27686_8_gram991_run0Rows.map Grid.ofRows
private theorem box27686_8_gram991_run0_eq : (box27686_8_gram990_left.bind (run row27686Orientation.signs 29 0x8760762086b996b860b8b098807396726072b06287a170819831973192a0762060a996b8b297a685a9839783918385738173a073a37170318640)) = box27686_8_gram991_run0 := by decide +kernel

private theorem box27686_8_gram991_run : box27686_8_gram990_left.bind (run row27686Orientation.signs 29 0x8760762086b996b860b8b098807396726072b06287a170819831973192a0762060a996b8b297a685a9839783918385738173a073a37170318640) = box27686_8_gram991_run0 :=
  box27686_8_gram991_run0_eq

def box27686_8_gram991 : Tree 12 := .close 29 0x8760762086b996b860b8b098807396726072b06287a170819831973192a0762060a996b8b297a685a9839783918385738173a073a37170318640
private theorem box27686_8_gram991_checked : box27686_8_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram990_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram991_run (by decide +kernel)

private def box27686_8_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram990_right.bind (run row27686Orientation.signs 25 0xb072b2a1ba81b781b081a2718031b1802180b198b098b19782b6978391837183827381738073b062b7819871973187317031))).map Grid.toRows)
private def box27686_8_gram992_run0 : Option (Grid 12) := box27686_8_gram992_run0Rows.map Grid.ofRows
private theorem box27686_8_gram992_run0_eq : (box27686_8_gram990_right.bind (run row27686Orientation.signs 25 0xb072b2a1ba81b781b081a2718031b1802180b198b098b19782b6978391837183827381738073b062b7819871973187317031)) = box27686_8_gram992_run0 := by decide +kernel

private theorem box27686_8_gram992_run : box27686_8_gram990_right.bind (run row27686Orientation.signs 25 0xb072b2a1ba81b781b081a2718031b1802180b198b098b19782b6978391837183827381738073b062b7819871973187317031) = box27686_8_gram992_run0 :=
  box27686_8_gram992_run0_eq

def box27686_8_gram992 : Tree 12 := .close 25 0xb072b2a1ba81b781b081a2718031b1802180b198b098b19782b6978391837183827381738073b062b7819871973187317031
private theorem box27686_8_gram992_checked : box27686_8_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram990_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram992_run (by decide +kernel)

def box27686_8_gram990 : Tree 12 := .split 51 0xb297b19760846072b7817651b19764a561a5b183b7814081645192a0a6908490978096b8b398b19761a5a685607285a184a198318640b781a08170814081a971547164518031b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320 3 7 (119801821894663) box27686_8_gram991 box27686_8_gram992
private theorem box27686_8_gram990_checked : box27686_8_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram988_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram990_run box27686_8_gram990_left_eq box27686_8_gram990_right_eq box27686_8_gram991_checked box27686_8_gram992_checked

def box27686_8_gram988 : Tree 12 := .split 19 0x6472b7814273217360728571765184909780327075a170814081637143719731873170318490 1 10 (53069703326372) box27686_8_gram989 box27686_8_gram990
private theorem box27686_8_gram988_checked : box27686_8_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram986_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram988_run box27686_8_gram988_left_eq box27686_8_gram988_right_eq box27686_8_gram989_checked box27686_8_gram990_checked

def box27686_8_gram986 : Tree 12 := .split 22 0xb180b098b7838473983190319183b0839273817387a19871803197809180b3a8a3878173a073807397317031 1 7 (-31352709992817) box27686_8_gram987 box27686_8_gram988
private theorem box27686_8_gram986_checked : box27686_8_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram985_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram986_run box27686_8_gram986_left_eq box27686_8_gram986_right_eq box27686_8_gram987_checked box27686_8_gram988_checked

private def box27686_8_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram985_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_8_gram993_run0 : Option (Grid 12) := box27686_8_gram993_run0Rows.map Grid.ofRows
private theorem box27686_8_gram993_run0_eq : (box27686_8_gram985_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_8_gram993_run0 := by decide +kernel

private theorem box27686_8_gram993_run : box27686_8_gram985_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_8_gram993_run0 :=
  box27686_8_gram993_run0_eq

def box27686_8_gram993 : Tree 12 := .close 1 0x8731
private theorem box27686_8_gram993_checked : box27686_8_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram985_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram993_run (by decide +kernel)

def box27686_8_gram985 : Tree 12 := .split 2 0xa38787a1 3 7 (130547031292327) box27686_8_gram986 box27686_8_gram993
private theorem box27686_8_gram985_checked : box27686_8_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram983_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram985_run box27686_8_gram985_left_eq box27686_8_gram985_right_eq box27686_8_gram986_checked box27686_8_gram993_checked

def box27686_8_gram983 : Tree 12 := .split 14 0x7183817387a173817183817387a1738187317183817387a1718387a1 1 10 (41348115526885) box27686_8_gram984 box27686_8_gram985
theorem box27686_8_gram983_checked : box27686_8_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram982_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram983_run box27686_8_gram983_left_eq box27686_8_gram983_right_eq box27686_8_gram984_checked box27686_8_gram985_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
