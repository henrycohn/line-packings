module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1018_left.bind (run row27686Orientation.signs 17 0x7183817387a173817183817387a173818731817387a173817183817387a1718387a1))).map Grid.toRows)
private def box27686_9_gram1019_run0 : Option (Grid 12) := box27686_9_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1019_run0_eq : (box27686_9_gram1018_left.bind (run row27686Orientation.signs 17 0x7183817387a173817183817387a173818731817387a173817183817387a1718387a1)) = box27686_9_gram1019_run0 := by decide +kernel

private theorem box27686_9_gram1019_run : box27686_9_gram1018_left.bind (run row27686Orientation.signs 17 0x7183817387a173817183817387a173818731817387a173817183817387a1718387a1) = box27686_9_gram1019_run0 :=
  box27686_9_gram1019_run0_eq

private def box27686_9_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1019_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram1019_left : Option (Grid 12) := box27686_9_gram1019_leftRows.map Grid.ofRows
private theorem box27686_9_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1019_run0 0 0 1 10 (41842886894570) false = box27686_9_gram1019_left := by decide +kernel

private def box27686_9_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1019_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram1019_right : Option (Grid 12) := box27686_9_gram1019_rightRows.map Grid.ofRows
private theorem box27686_9_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1019_run0 0 0 1 10 (41842886894570) true = box27686_9_gram1019_right := by decide +kernel

private def box27686_9_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1019_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7b193b783b18391837183b08381738073607287a175a1738170819871a47154717651973187318031b3a8a387718381738073914387a175a173814371))).map Grid.toRows)
private def box27686_9_gram1020_run0 : Option (Grid 12) := box27686_9_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1020_run0_eq : (box27686_9_gram1019_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7b193b783b18391837183b08381738073607287a175a1738170819871a47154717651973187318031b3a8a387718381738073914387a175a173814371)) = box27686_9_gram1020_run0 := by decide +kernel

private def box27686_9_gram1020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1020_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780))).map Grid.toRows)
private def box27686_9_gram1020_run32 : Option (Grid 12) := box27686_9_gram1020_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1020_run32_eq : (box27686_9_gram1020_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780)) = box27686_9_gram1020_run32 := by decide +kernel

private def box27686_9_gram1020_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1020_run32.bind (run row27686Orientation.signs 6 0x32103287218782b671832173))).map Grid.toRows)
private def box27686_9_gram1020_run64 : Option (Grid 12) := box27686_9_gram1020_run64Rows.map Grid.ofRows
private theorem box27686_9_gram1020_run64_eq : (box27686_9_gram1020_run32.bind (run row27686Orientation.signs 6 0x32103287218782b671832173)) = box27686_9_gram1020_run64 := by decide +kernel

private theorem box27686_9_gram1020_run : box27686_9_gram1019_left.bind (run row27686Orientation.signs 70 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7b193b783b18391837183b08381738073607287a175a1738170819871a47154717651973187318031b3a8a387718381738073914387a175a173814371) = box27686_9_gram1020_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7b193b783b18391837183b08381738073607287a175a1738170819871a47154717651973187318031b3a8a387718381738073914387a175a173814371 box27686_9_gram1020_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780 box27686_9_gram1020_run32_eq (box27686_9_gram1020_run64_eq))

def box27686_9_gram1020 : Tree 12 := .close 70 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7b193b783b18391837183b08381738073607287a175a1738170819871a47154717651973187318031b3a8a387718381738073914387a175a173814371
private theorem box27686_9_gram1020_checked : box27686_9_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1019_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1020_run (by decide +kernel)

private def box27686_9_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1019_right.bind (run row27686Orientation.signs 2 0xa38787a1))).map Grid.toRows)
private def box27686_9_gram1021_run0 : Option (Grid 12) := box27686_9_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1021_run0_eq : (box27686_9_gram1019_right.bind (run row27686Orientation.signs 2 0xa38787a1)) = box27686_9_gram1021_run0 := by decide +kernel

private theorem box27686_9_gram1021_run : box27686_9_gram1019_right.bind (run row27686Orientation.signs 2 0xa38787a1) = box27686_9_gram1021_run0 :=
  box27686_9_gram1021_run0_eq

private def box27686_9_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1021_run0 0 0 3 7 (130876270131769) false).map Grid.toRows)
private def box27686_9_gram1021_left : Option (Grid 12) := box27686_9_gram1021_leftRows.map Grid.ofRows
private theorem box27686_9_gram1021_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1021_run0 0 0 3 7 (130876270131769) false = box27686_9_gram1021_left := by decide +kernel

private def box27686_9_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1021_run0 0 0 3 7 (130876270131769) true).map Grid.toRows)
private def box27686_9_gram1021_right : Option (Grid 12) := box27686_9_gram1021_rightRows.map Grid.ofRows
private theorem box27686_9_gram1021_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1021_run0 0 0 3 7 (130876270131769) true = box27686_9_gram1021_right := by decide +kernel

private def box27686_9_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1021_left.bind (run row27686Orientation.signs 19 0xb180b398b098b783847398319031b0a89183a08198718031918092308173a073807397317031))).map Grid.toRows)
private def box27686_9_gram1022_run0 : Option (Grid 12) := box27686_9_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1022_run0_eq : (box27686_9_gram1021_left.bind (run row27686Orientation.signs 19 0xb180b398b098b783847398319031b0a89183a08198718031918092308173a073807397317031)) = box27686_9_gram1022_run0 := by decide +kernel

private theorem box27686_9_gram1022_run : box27686_9_gram1021_left.bind (run row27686Orientation.signs 19 0xb180b398b098b783847398319031b0a89183a08198718031918092308173a073807397317031) = box27686_9_gram1022_run0 :=
  box27686_9_gram1022_run0_eq

private def box27686_9_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1022_run0 0 0 1 7 (-31707801816760) false).map Grid.toRows)
private def box27686_9_gram1022_left : Option (Grid 12) := box27686_9_gram1022_leftRows.map Grid.ofRows
private theorem box27686_9_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1022_run0 0 0 1 7 (-31707801816760) false = box27686_9_gram1022_left := by decide +kernel

private def box27686_9_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1022_run0 0 0 1 7 (-31707801816760) true).map Grid.toRows)
private def box27686_9_gram1022_right : Option (Grid 12) := box27686_9_gram1022_rightRows.map Grid.ofRows
private theorem box27686_9_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1022_run0 0 0 1 7 (-31707801816760) true = box27686_9_gram1022_right := by decide +kernel

private def box27686_9_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1022_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_9_gram1023_run0 : Option (Grid 12) := box27686_9_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1023_run0_eq : (box27686_9_gram1022_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_9_gram1023_run0 := by decide +kernel

private theorem box27686_9_gram1023_run : box27686_9_gram1022_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_9_gram1023_run0 :=
  box27686_9_gram1023_run0_eq

def box27686_9_gram1023 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_9_gram1023_checked : box27686_9_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1022_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1023_run (by decide +kernel)

private def box27686_9_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1022_right.bind (run row27686Orientation.signs 18 0x60726472427321734081857176518490327075a184a170814081a4716371437170318490))).map Grid.toRows)
private def box27686_9_gram1024_run0 : Option (Grid 12) := box27686_9_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1024_run0_eq : (box27686_9_gram1022_right.bind (run row27686Orientation.signs 18 0x60726472427321734081857176518490327075a184a170814081a4716371437170318490)) = box27686_9_gram1024_run0 := by decide +kernel

private theorem box27686_9_gram1024_run : box27686_9_gram1022_right.bind (run row27686Orientation.signs 18 0x60726472427321734081857176518490327075a184a170814081a4716371437170318490) = box27686_9_gram1024_run0 :=
  box27686_9_gram1024_run0_eq

private def box27686_9_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1024_run0 0 0 1 10 (53542328021613) false).map Grid.toRows)
private def box27686_9_gram1024_left : Option (Grid 12) := box27686_9_gram1024_leftRows.map Grid.ofRows
private theorem box27686_9_gram1024_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1024_run0 0 0 1 10 (53542328021613) false = box27686_9_gram1024_left := by decide +kernel

private def box27686_9_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1024_run0 0 0 1 10 (53542328021613) true).map Grid.toRows)
private def box27686_9_gram1024_right : Option (Grid 12) := box27686_9_gram1024_rightRows.map Grid.ofRows
private theorem box27686_9_gram1024_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1024_run0 0 0 1 10 (53542328021613) true = box27686_9_gram1024_right := by decide +kernel

private def box27686_9_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1024_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b193a98391838173807376536453b06287a175a184a154a1a471a2716320))).map Grid.toRows)
private def box27686_9_gram1025_run0 : Option (Grid 12) := box27686_9_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1025_run0_eq : (box27686_9_gram1024_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b193a98391838173807376536453b06287a175a184a154a1a471a2716320)) = box27686_9_gram1025_run0 := by decide +kernel

private def box27686_9_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1025_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685))).map Grid.toRows)
private def box27686_9_gram1025_run32 : Option (Grid 12) := box27686_9_gram1025_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1025_run32_eq : (box27686_9_gram1025_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685)) = box27686_9_gram1025_run32 := by decide +kernel

private theorem box27686_9_gram1025_run : box27686_9_gram1024_left.bind (run row27686Orientation.signs 47 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b193a98391838173807376536453b06287a175a184a154a1a471a2716320) = box27686_9_gram1025_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b193a98391838173807376536453b06287a175a184a154a1a471a2716320 box27686_9_gram1025_run0_eq (box27686_9_gram1025_run32_eq)

def box27686_9_gram1025 : Tree 12 := .close 47 0x80b990b8b062b2a1ba81ba71a271803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b193a98391838173807376536453b06287a175a184a154a1a471a2716320
private theorem box27686_9_gram1025_checked : box27686_9_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1024_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1025_run (by decide +kernel)

private def box27686_9_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1024_right.bind (run row27686Orientation.signs 32 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390978032708640b39861a5a685607287a185a184a1b781a08170814081a971645198319731903180315471a98391838173765387a175a184a1a471a371a2716320))).map Grid.toRows)
private def box27686_9_gram1026_run0 : Option (Grid 12) := box27686_9_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1026_run0_eq : (box27686_9_gram1024_right.bind (run row27686Orientation.signs 32 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390978032708640b39861a5a685607287a185a184a1b781a08170814081a971645198319731903180315471a98391838173765387a175a184a1a471a371a2716320)) = box27686_9_gram1026_run0 := by decide +kernel

private def box27686_9_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1026_run0.bind (run row27686Orientation.signs 32 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390))).map Grid.toRows)
private def box27686_9_gram1026_run32 : Option (Grid 12) := box27686_9_gram1026_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1026_run32_eq : (box27686_9_gram1026_run0.bind (run row27686Orientation.signs 32 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390)) = box27686_9_gram1026_run32 := by decide +kernel

private def box27686_9_gram1026_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1026_run32.bind (run row27686Orientation.signs 7 0x63b996b8608460727651864064a5))).map Grid.toRows)
private def box27686_9_gram1026_run64 : Option (Grid 12) := box27686_9_gram1026_run64Rows.map Grid.ofRows
private theorem box27686_9_gram1026_run64_eq : (box27686_9_gram1026_run32.bind (run row27686Orientation.signs 7 0x63b996b8608460727651864064a5)) = box27686_9_gram1026_run64 := by decide +kernel

private theorem box27686_9_gram1026_run : box27686_9_gram1024_right.bind (run row27686Orientation.signs 71 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390978032708640b39861a5a685607287a185a184a1b781a08170814081a971645198319731903180315471a98391838173765387a175a184a1a471a371a2716320) = box27686_9_gram1026_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390978032708640b39861a5a685607287a185a184a1b781a08170814081a971645198319731903180315471a98391838173765387a175a184a1a471a371a2716320 box27686_9_gram1026_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390 box27686_9_gram1026_run32_eq (box27686_9_gram1026_run64_eq))

private def box27686_9_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1026_run64 0 0 3 7 (120113746848239) false).map Grid.toRows)
private def box27686_9_gram1026_left : Option (Grid 12) := box27686_9_gram1026_leftRows.map Grid.ofRows
private theorem box27686_9_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1026_run64 0 0 3 7 (120113746848239) false = box27686_9_gram1026_left := by decide +kernel

private def box27686_9_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1026_run64 0 0 3 7 (120113746848239) true).map Grid.toRows)
private def box27686_9_gram1026_right : Option (Grid 12) := box27686_9_gram1026_rightRows.map Grid.ofRows
private theorem box27686_9_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1026_run64 0 0 3 7 (120113746848239) true = box27686_9_gram1026_right := by decide +kernel

private def box27686_9_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1026_left.bind (run row27686Orientation.signs 28 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a0b2976084a983978391838173a07380736453a37153717031))).map Grid.toRows)
private def box27686_9_gram1027_run0 : Option (Grid 12) := box27686_9_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1027_run0_eq : (box27686_9_gram1026_left.bind (run row27686Orientation.signs 28 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a0b2976084a983978391838173a07380736453a37153717031)) = box27686_9_gram1027_run0 := by decide +kernel

private theorem box27686_9_gram1027_run : box27686_9_gram1026_left.bind (run row27686Orientation.signs 28 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a0b2976084a983978391838173a07380736453a37153717031) = box27686_9_gram1027_run0 :=
  box27686_9_gram1027_run0_eq

def box27686_9_gram1027 : Tree 12 := .close 28 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a0b2976084a983978391838173a07380736453a37153717031
private theorem box27686_9_gram1027_checked : box27686_9_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1026_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1027_run (by decide +kernel)

private def box27686_9_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1026_right.bind (run row27686Orientation.signs 26 0x76326371768063703270762086b996b860b8b0986084708384738073645396726072b06298715371437197318731703186406320))).map Grid.toRows)
private def box27686_9_gram1028_run0 : Option (Grid 12) := box27686_9_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1028_run0_eq : (box27686_9_gram1026_right.bind (run row27686Orientation.signs 26 0x76326371768063703270762086b996b860b8b0986084708384738073645396726072b06298715371437197318731703186406320)) = box27686_9_gram1028_run0 := by decide +kernel

private theorem box27686_9_gram1028_run : box27686_9_gram1026_right.bind (run row27686Orientation.signs 26 0x76326371768063703270762086b996b860b8b0986084708384738073645396726072b06298715371437197318731703186406320) = box27686_9_gram1028_run0 :=
  box27686_9_gram1028_run0_eq

def box27686_9_gram1028 : Tree 12 := .close 26 0x76326371768063703270762086b996b860b8b0986084708384738073645396726072b06298715371437197318731703186406320
private theorem box27686_9_gram1028_checked : box27686_9_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1026_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1028_run (by decide +kernel)

def box27686_9_gram1026 : Tree 12 := .split 71 0x63b996b8608460727651864064a561a5a69096b8607276518640b29761a56072b7817651a69096b8b19761a5b781a690864096b8b19764a5b781a690864096b8b197b1834081645192a084904390978032708640b39861a5a685607287a185a184a1b781a08170814081a971645198319731903180315471a98391838173765387a175a184a1a471a371a2716320 3 7 (120113746848239) box27686_9_gram1027 box27686_9_gram1028
private theorem box27686_9_gram1026_checked : box27686_9_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1024_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1026_run box27686_9_gram1026_left_eq box27686_9_gram1026_right_eq box27686_9_gram1027_checked box27686_9_gram1028_checked

def box27686_9_gram1024 : Tree 12 := .split 18 0x60726472427321734081857176518490327075a184a170814081a4716371437170318490 1 10 (53542328021613) box27686_9_gram1025 box27686_9_gram1026
private theorem box27686_9_gram1024_checked : box27686_9_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1022_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1024_run box27686_9_gram1024_left_eq box27686_9_gram1024_right_eq box27686_9_gram1025_checked box27686_9_gram1026_checked

def box27686_9_gram1022 : Tree 12 := .split 19 0xb180b398b098b783847398319031b0a89183a08198718031918092308173a073807397317031 1 7 (-31707801816760) box27686_9_gram1023 box27686_9_gram1024
private theorem box27686_9_gram1022_checked : box27686_9_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1021_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1022_run box27686_9_gram1022_left_eq box27686_9_gram1022_right_eq box27686_9_gram1023_checked box27686_9_gram1024_checked

private def box27686_9_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1021_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_9_gram1029_run0 : Option (Grid 12) := box27686_9_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1029_run0_eq : (box27686_9_gram1021_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_9_gram1029_run0 := by decide +kernel

private theorem box27686_9_gram1029_run : box27686_9_gram1021_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_9_gram1029_run0 :=
  box27686_9_gram1029_run0_eq

def box27686_9_gram1029 : Tree 12 := .close 1 0x8731
private theorem box27686_9_gram1029_checked : box27686_9_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1021_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1029_run (by decide +kernel)

def box27686_9_gram1021 : Tree 12 := .split 2 0xa38787a1 3 7 (130876270131769) box27686_9_gram1022 box27686_9_gram1029
private theorem box27686_9_gram1021_checked : box27686_9_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1019_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1021_run box27686_9_gram1021_left_eq box27686_9_gram1021_right_eq box27686_9_gram1022_checked box27686_9_gram1029_checked

def box27686_9_gram1019 : Tree 12 := .split 17 0x7183817387a173817183817387a173818731817387a173817183817387a1718387a1 1 10 (41842886894570) box27686_9_gram1020 box27686_9_gram1021
theorem box27686_9_gram1019_checked : box27686_9_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1018_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1019_run box27686_9_gram1019_left_eq box27686_9_gram1019_right_eq box27686_9_gram1020_checked box27686_9_gram1021_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
