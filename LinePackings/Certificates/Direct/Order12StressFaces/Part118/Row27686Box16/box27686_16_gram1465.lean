module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1457_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_16_gram1465_run0 : Option (Grid 12) := box27686_16_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1465_run0_eq : (box27686_16_gram1457_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_16_gram1465_run0 := by decide +kernel

private theorem box27686_16_gram1465_run : box27686_16_gram1457_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_16_gram1465_run0 :=
  box27686_16_gram1465_run0_eq

private def box27686_16_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1465_run0 0 0 3 7 (123365846285914) false).map Grid.toRows)
private def box27686_16_gram1465_left : Option (Grid 12) := box27686_16_gram1465_leftRows.map Grid.ofRows
private theorem box27686_16_gram1465_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1465_run0 0 0 3 7 (123365846285914) false = box27686_16_gram1465_left := by decide +kernel

private def box27686_16_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1465_run0 0 0 3 7 (123365846285914) true).map Grid.toRows)
private def box27686_16_gram1465_right : Option (Grid 12) := box27686_16_gram1465_rightRows.map Grid.ofRows
private theorem box27686_16_gram1465_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1465_run0 0 0 3 7 (123365846285914) true = box27686_16_gram1465_right := by decide +kernel

private def box27686_16_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1465_left.bind (run row27686Orientation.signs 12 0x9830923021308573807387a1327032a787a3a273a3717031))).map Grid.toRows)
private def box27686_16_gram1466_run0 : Option (Grid 12) := box27686_16_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1466_run0_eq : (box27686_16_gram1465_left.bind (run row27686Orientation.signs 12 0x9830923021308573807387a1327032a787a3a273a3717031)) = box27686_16_gram1466_run0 := by decide +kernel

private theorem box27686_16_gram1466_run : box27686_16_gram1465_left.bind (run row27686Orientation.signs 12 0x9830923021308573807387a1327032a787a3a273a3717031) = box27686_16_gram1466_run0 :=
  box27686_16_gram1466_run0_eq

private def box27686_16_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1466_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram1466_left : Option (Grid 12) := box27686_16_gram1466_leftRows.map Grid.ofRows
private theorem box27686_16_gram1466_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1466_run0 0 0 1 10 (103035995500932) false = box27686_16_gram1466_left := by decide +kernel

private def box27686_16_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1466_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram1466_right : Option (Grid 12) := box27686_16_gram1466_rightRows.map Grid.ofRows
private theorem box27686_16_gram1466_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1466_run0 0 0 1 10 (103035995500932) true = box27686_16_gram1466_right := by decide +kernel

private def box27686_16_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1466_left.bind (run row27686Orientation.signs 8 0x9143405143a7a983507375a154a1a471))).map Grid.toRows)
private def box27686_16_gram1467_run0 : Option (Grid 12) := box27686_16_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1467_run0_eq : (box27686_16_gram1466_left.bind (run row27686Orientation.signs 8 0x9143405143a7a983507375a154a1a471)) = box27686_16_gram1467_run0 := by decide +kernel

private theorem box27686_16_gram1467_run : box27686_16_gram1466_left.bind (run row27686Orientation.signs 8 0x9143405143a7a983507375a154a1a471) = box27686_16_gram1467_run0 :=
  box27686_16_gram1467_run0_eq

private def box27686_16_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1467_run0 0 0 1 7 (-30082072490163) false).map Grid.toRows)
private def box27686_16_gram1467_left : Option (Grid 12) := box27686_16_gram1467_leftRows.map Grid.ofRows
private theorem box27686_16_gram1467_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1467_run0 0 0 1 7 (-30082072490163) false = box27686_16_gram1467_left := by decide +kernel

private def box27686_16_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1467_run0 0 0 1 7 (-30082072490163) true).map Grid.toRows)
private def box27686_16_gram1467_right : Option (Grid 12) := box27686_16_gram1467_rightRows.map Grid.ofRows
private theorem box27686_16_gram1467_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1467_run0 0 0 1 7 (-30082072490163) true = box27686_16_gram1467_right := by decide +kernel

private def box27686_16_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1467_left.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398984391439043547153714371a27140519731503184a0849032709830213084a743a732a78173a0738073a072607287a175a1a4715471a3716371537187317031))).map Grid.toRows)
private def box27686_16_gram1468_run0 : Option (Grid 12) := box27686_16_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1468_run0_eq : (box27686_16_gram1467_left.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398984391439043547153714371a27140519731503184a0849032709830213084a743a732a78173a0738073a072607287a175a1a4715471a3716371537187317031)) = box27686_16_gram1468_run0 := by decide +kernel

private def box27686_16_gram1468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1468_run0.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398))).map Grid.toRows)
private def box27686_16_gram1468_run32 : Option (Grid 12) := box27686_16_gram1468_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1468_run32_eq : (box27686_16_gram1468_run0.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398)) = box27686_16_gram1468_run32 := by decide +kernel

private def box27686_16_gram1468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1468_run32.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0))).map Grid.toRows)
private def box27686_16_gram1468_run64 : Option (Grid 12) := box27686_16_gram1468_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1468_run64_eq : (box27686_16_gram1468_run32.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0)) = box27686_16_gram1468_run64 := by decide +kernel

private def box27686_16_gram1468_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1468_run64.bind (run row27686Orientation.signs 2 0x32b5b395))).map Grid.toRows)
private def box27686_16_gram1468_run96 : Option (Grid 12) := box27686_16_gram1468_run96Rows.map Grid.ofRows
private theorem box27686_16_gram1468_run96_eq : (box27686_16_gram1468_run64.bind (run row27686Orientation.signs 2 0x32b5b395)) = box27686_16_gram1468_run96 := by decide +kernel

private theorem box27686_16_gram1468_run : box27686_16_gram1467_left.bind (run row27686Orientation.signs 98 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398984391439043547153714371a27140519731503184a0849032709830213084a743a732a78173a0738073a072607287a175a1a4715471a3716371537187317031) = box27686_16_gram1468_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398984391439043547153714371a27140519731503184a0849032709830213084a743a732a78173a0738073a072607287a175a1a4715471a3716371537187317031 box27686_16_gram1468_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398 box27686_16_gram1468_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0 box27686_16_gram1468_run64_eq (box27686_16_gram1468_run96_eq)))

def box27686_16_gram1468 : Tree 12 := .close 98 0x32b5b3953275b265b562b2818271b398b597b19782b652b6b792b781b2819840864086b996b8b597b297b1979783b1838073b792967287a1b7819571827184a092a082a0b1a0a9409840b7408640b398b098b197b7839783b0838173807397536453b7927692647287a1a27152719541403184a092a042a0a980a940984021306320b398984391439043547153714371a27140519731503184a0849032709830213084a743a732a78173a0738073a072607287a175a1a4715471a3716371537187317031
private theorem box27686_16_gram1468_checked : box27686_16_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1467_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1468_run (by decide +kernel)

private def box27686_16_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1467_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617586737621983021306320321021a78573904376929672615252a15371a27152719541923192a082a02130321032a721a7a983a07380739143a072607287a175a1a9715471a37163714371a271974197317031))).map Grid.toRows)
private def box27686_16_gram1469_run0 : Option (Grid 12) := box27686_16_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1469_run0_eq : (box27686_16_gram1467_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617586737621983021306320321021a78573904376929672615252a15371a27152719541923192a082a02130321032a721a7a983a07380739143a072607287a175a1a9715471a37163714371a271974197317031)) = box27686_16_gram1469_run0 := by decide +kernel

private def box27686_16_gram1469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1469_run0.bind (run row27686Orientation.signs 15 0x826186b996b896758675617586737621983021306320321021a785739043))).map Grid.toRows)
private def box27686_16_gram1469_run32 : Option (Grid 12) := box27686_16_gram1469_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1469_run32_eq : (box27686_16_gram1469_run0.bind (run row27686Orientation.signs 15 0x826186b996b896758675617586737621983021306320321021a785739043)) = box27686_16_gram1469_run32 := by decide +kernel

private theorem box27686_16_gram1469_run : box27686_16_gram1467_right.bind (run row27686Orientation.signs 47 0x826186b996b896758675617586737621983021306320321021a78573904376929672615252a15371a27152719541923192a082a02130321032a721a7a983a07380739143a072607287a175a1a9715471a37163714371a271974197317031) = box27686_16_gram1469_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b896758675617586737621983021306320321021a78573904376929672615252a15371a27152719541923192a082a02130321032a721a7a983a07380739143a072607287a175a1a9715471a37163714371a271974197317031 box27686_16_gram1469_run0_eq (box27686_16_gram1469_run32_eq)

def box27686_16_gram1469 : Tree 12 := .close 47 0x826186b996b896758675617586737621983021306320321021a78573904376929672615252a15371a27152719541923192a082a02130321032a721a7a983a07380739143a072607287a175a1a9715471a37163714371a271974197317031
private theorem box27686_16_gram1469_checked : box27686_16_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1467_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1469_run (by decide +kernel)

def box27686_16_gram1467 : Tree 12 := .split 8 0x9143405143a7a983507375a154a1a471 1 7 (-30082072490163) box27686_16_gram1468 box27686_16_gram1469
private theorem box27686_16_gram1467_checked : box27686_16_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1466_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1467_run box27686_16_gram1467_left_eq box27686_16_gram1467_right_eq box27686_16_gram1468_checked box27686_16_gram1469_checked

private def box27686_16_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1466_right.bind (run row27686Orientation.signs 32 0xa1828132a27182612130321086b996b832a721a796758675617587a382a39753a3729571a2719541854186217621a32184a084902130321021a7615252a1a27182715271a0514051503184a02130321021a75073914376a25371a27198308230213043a732a721a79783a073807387a185a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_16_gram1470_run0 : Option (Grid 12) := box27686_16_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1470_run0_eq : (box27686_16_gram1466_right.bind (run row27686Orientation.signs 32 0xa1828132a27182612130321086b996b832a721a796758675617587a382a39753a3729571a2719541854186217621a32184a084902130321021a7615252a1a27182715271a0514051503184a02130321021a75073914376a25371a27198308230213043a732a721a79783a073807387a185a175a154a1a471a371a271)) = box27686_16_gram1470_run0 := by decide +kernel

private def box27686_16_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1470_run0.bind (run row27686Orientation.signs 30 0xa1828132a27182612130321086b996b832a721a796758675617587a382a39753a3729571a2719541854186217621a32184a084902130321021a76152))).map Grid.toRows)
private def box27686_16_gram1470_run32 : Option (Grid 12) := box27686_16_gram1470_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1470_run32_eq : (box27686_16_gram1470_run0.bind (run row27686Orientation.signs 30 0xa1828132a27182612130321086b996b832a721a796758675617587a382a39753a3729571a2719541854186217621a32184a084902130321021a76152)) = box27686_16_gram1470_run32 := by decide +kernel

private theorem box27686_16_gram1470_run : box27686_16_gram1466_right.bind (run row27686Orientation.signs 62 0xa1828132a27182612130321086b996b832a721a796758675617587a382a39753a3729571a2719541854186217621a32184a084902130321021a7615252a1a27182715271a0514051503184a02130321021a75073914376a25371a27198308230213043a732a721a79783a073807387a185a175a154a1a471a371a271) = box27686_16_gram1470_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa1828132a27182612130321086b996b832a721a796758675617587a382a39753a3729571a2719541854186217621a32184a084902130321021a7615252a1a27182715271a0514051503184a02130321021a75073914376a25371a27198308230213043a732a721a79783a073807387a185a175a154a1a471a371a271 box27686_16_gram1470_run0_eq (box27686_16_gram1470_run32_eq)

def box27686_16_gram1470 : Tree 12 := .close 62 0xa1828132a27182612130321086b996b832a721a796758675617587a382a39753a3729571a2719541854186217621a32184a084902130321021a7615252a1a27182715271a0514051503184a02130321021a75073914376a25371a27198308230213043a732a721a79783a073807387a185a175a154a1a471a371a271
private theorem box27686_16_gram1470_checked : box27686_16_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1466_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1470_run (by decide +kernel)

def box27686_16_gram1466 : Tree 12 := .split 12 0x9830923021308573807387a1327032a787a3a273a3717031 1 10 (103035995500932) box27686_16_gram1467 box27686_16_gram1470
private theorem box27686_16_gram1466_checked : box27686_16_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1465_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1466_run box27686_16_gram1466_left_eq box27686_16_gram1466_right_eq box27686_16_gram1467_checked box27686_16_gram1470_checked

private def box27686_16_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1465_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032a7a2739273a3717031))).map Grid.toRows)
private def box27686_16_gram1471_run0 : Option (Grid 12) := box27686_16_gram1471_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1471_run0_eq : (box27686_16_gram1465_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032a7a2739273a3717031)) = box27686_16_gram1471_run0 := by decide +kernel

private theorem box27686_16_gram1471_run : box27686_16_gram1465_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032a7a2739273a3717031) = box27686_16_gram1471_run0 :=
  box27686_16_gram1471_run0_eq

private def box27686_16_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1471_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram1471_left : Option (Grid 12) := box27686_16_gram1471_leftRows.map Grid.ofRows
private theorem box27686_16_gram1471_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1471_run0 0 0 1 10 (103035995500932) false = box27686_16_gram1471_left := by decide +kernel

private def box27686_16_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1471_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram1471_right : Option (Grid 12) := box27686_16_gram1471_rightRows.map Grid.ofRows
private theorem box27686_16_gram1471_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1471_run0 0 0 1 10 (103035995500932) true = box27686_16_gram1471_right := by decide +kernel

private def box27686_16_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1471_left.bind (run row27686Orientation.signs 29 0x92a0a97192314031602184904390a980978391439043615287a1a081527184a0983043a78173a073807376a287a175a152a1a971a471a371a271))).map Grid.toRows)
private def box27686_16_gram1472_run0 : Option (Grid 12) := box27686_16_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1472_run0_eq : (box27686_16_gram1471_left.bind (run row27686Orientation.signs 29 0x92a0a97192314031602184904390a980978391439043615287a1a081527184a0983043a78173a073807376a287a175a152a1a971a471a371a271)) = box27686_16_gram1472_run0 := by decide +kernel

private theorem box27686_16_gram1472_run : box27686_16_gram1471_left.bind (run row27686Orientation.signs 29 0x92a0a97192314031602184904390a980978391439043615287a1a081527184a0983043a78173a073807376a287a175a152a1a971a471a371a271) = box27686_16_gram1472_run0 :=
  box27686_16_gram1472_run0_eq

private def box27686_16_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1472_run0 0 0 1 7 (-30082072490163) false).map Grid.toRows)
private def box27686_16_gram1472_left : Option (Grid 12) := box27686_16_gram1472_leftRows.map Grid.ofRows
private theorem box27686_16_gram1472_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1472_run0 0 0 1 7 (-30082072490163) false = box27686_16_gram1472_left := by decide +kernel

private def box27686_16_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1472_run0 0 0 1 7 (-30082072490163) true).map Grid.toRows)
private def box27686_16_gram1472_right : Option (Grid 12) := box27686_16_gram1472_rightRows.map Grid.ofRows
private theorem box27686_16_gram1472_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1472_run0 0 0 1 7 (-30082072490163) true = box27686_16_gram1472_right := by decide +kernel

private def box27686_16_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1472_left.bind (run row27686Orientation.signs 32 0x856252a186718571827152718541762184902130321086b996b821a7617586738173769296726352615287a152a1a27152714051923192a0a980984021306320321084a782a732a721a797838173a073807391439043504376929672607287a175a1a4715471a371637153714371a271973187317031))).map Grid.toRows)
private def box27686_16_gram1473_run0 : Option (Grid 12) := box27686_16_gram1473_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1473_run0_eq : (box27686_16_gram1472_left.bind (run row27686Orientation.signs 32 0x856252a186718571827152718541762184902130321086b996b821a7617586738173769296726352615287a152a1a27152714051923192a0a980984021306320321084a782a732a721a797838173a073807391439043504376929672607287a175a1a4715471a371637153714371a271973187317031)) = box27686_16_gram1473_run0 := by decide +kernel

private def box27686_16_gram1473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1473_run0.bind (run row27686Orientation.signs 27 0x856252a186718571827152718541762184902130321086b996b821a7617586738173769296726352615287a152a1a271527140519231))).map Grid.toRows)
private def box27686_16_gram1473_run32 : Option (Grid 12) := box27686_16_gram1473_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1473_run32_eq : (box27686_16_gram1473_run0.bind (run row27686Orientation.signs 27 0x856252a186718571827152718541762184902130321086b996b821a7617586738173769296726352615287a152a1a271527140519231)) = box27686_16_gram1473_run32 := by decide +kernel

private theorem box27686_16_gram1473_run : box27686_16_gram1472_left.bind (run row27686Orientation.signs 59 0x856252a186718571827152718541762184902130321086b996b821a7617586738173769296726352615287a152a1a27152714051923192a0a980984021306320321084a782a732a721a797838173a073807391439043504376929672607287a175a1a4715471a371637153714371a271973187317031) = box27686_16_gram1473_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x856252a186718571827152718541762184902130321086b996b821a7617586738173769296726352615287a152a1a27152714051923192a0a980984021306320321084a782a732a721a797838173a073807391439043504376929672607287a175a1a4715471a371637153714371a271973187317031 box27686_16_gram1473_run0_eq (box27686_16_gram1473_run32_eq)

def box27686_16_gram1473 : Tree 12 := .close 59 0x856252a186718571827152718541762184902130321086b996b821a7617586738173769296726352615287a152a1a27152714051923192a0a980984021306320321084a782a732a721a797838173a073807391439043504376929672607287a175a1a4715471a371637153714371a271973187317031
private theorem box27686_16_gram1473_checked : box27686_16_gram1473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1472_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1473_run (by decide +kernel)

private def box27686_16_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1472_right.bind (run row27686Orientation.signs 32 0xa09898b6967598a386738073904387a26352a03252a1a9719571a27182717621a3218230213063206120321032a721a791437692a072607275a1a37163714371a2719741973187317031))).map Grid.toRows)
private def box27686_16_gram1474_run0 : Option (Grid 12) := box27686_16_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1474_run0_eq : (box27686_16_gram1472_right.bind (run row27686Orientation.signs 32 0xa09898b6967598a386738073904387a26352a03252a1a9719571a27182717621a3218230213063206120321032a721a791437692a072607275a1a37163714371a2719741973187317031)) = box27686_16_gram1474_run0 := by decide +kernel

private def box27686_16_gram1474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1474_run0.bind (run row27686Orientation.signs 5 0xa09898b6967598a38673))).map Grid.toRows)
private def box27686_16_gram1474_run32 : Option (Grid 12) := box27686_16_gram1474_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1474_run32_eq : (box27686_16_gram1474_run0.bind (run row27686Orientation.signs 5 0xa09898b6967598a38673)) = box27686_16_gram1474_run32 := by decide +kernel

private theorem box27686_16_gram1474_run : box27686_16_gram1472_right.bind (run row27686Orientation.signs 37 0xa09898b6967598a386738073904387a26352a03252a1a9719571a27182717621a3218230213063206120321032a721a791437692a072607275a1a37163714371a2719741973187317031) = box27686_16_gram1474_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa09898b6967598a386738073904387a26352a03252a1a9719571a27182717621a3218230213063206120321032a721a791437692a072607275a1a37163714371a2719741973187317031 box27686_16_gram1474_run0_eq (box27686_16_gram1474_run32_eq)

def box27686_16_gram1474 : Tree 12 := .close 37 0xa09898b6967598a386738073904387a26352a03252a1a9719571a27182717621a3218230213063206120321032a721a791437692a072607275a1a37163714371a2719741973187317031
private theorem box27686_16_gram1474_checked : box27686_16_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1472_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1474_run (by decide +kernel)

def box27686_16_gram1472 : Tree 12 := .split 29 0x92a0a97192314031602184904390a980978391439043615287a1a081527184a0983043a78173a073807376a287a175a152a1a971a471a371a271 1 7 (-30082072490163) box27686_16_gram1473 box27686_16_gram1474
private theorem box27686_16_gram1472_checked : box27686_16_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1471_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1472_run box27686_16_gram1472_left_eq box27686_16_gram1472_right_eq box27686_16_gram1473_checked box27686_16_gram1474_checked

private def box27686_16_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1471_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_16_gram1475_run0 : Option (Grid 12) := box27686_16_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1475_run0_eq : (box27686_16_gram1471_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_16_gram1475_run0 := by decide +kernel

private theorem box27686_16_gram1475_run : box27686_16_gram1471_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_16_gram1475_run0 :=
  box27686_16_gram1475_run0_eq

def box27686_16_gram1475 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_16_gram1475_checked : box27686_16_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1471_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1475_run (by decide +kernel)

def box27686_16_gram1471 : Tree 12 := .split 10 0x2130321021303210213032a7a2739273a3717031 1 10 (103035995500932) box27686_16_gram1472 box27686_16_gram1475
private theorem box27686_16_gram1471_checked : box27686_16_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1465_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1471_run box27686_16_gram1471_left_eq box27686_16_gram1471_right_eq box27686_16_gram1472_checked box27686_16_gram1475_checked

def box27686_16_gram1465 : Tree 12 := .split 1 0x75a1 3 7 (123365846285914) box27686_16_gram1466 box27686_16_gram1471
theorem box27686_16_gram1465_checked : box27686_16_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1457_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1465_run box27686_16_gram1465_left_eq box27686_16_gram1465_right_eq box27686_16_gram1466_checked box27686_16_gram1471_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
