module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram916_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_7_gram936_run0 : Option (Grid 12) := box27686_7_gram936_run0Rows.map Grid.ofRows
private theorem box27686_7_gram936_run0_eq : (box27686_7_gram916_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_7_gram936_run0 := by decide +kernel

private theorem box27686_7_gram936_run : box27686_7_gram916_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_7_gram936_run0 :=
  box27686_7_gram936_run0_eq

private def box27686_7_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram936_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram936_left : Option (Grid 12) := box27686_7_gram936_leftRows.map Grid.ofRows
private theorem box27686_7_gram936_left_eq : splitChild? row27686Orientation.signs box27686_7_gram936_run0 0 0 1 10 (134803401766387) false = box27686_7_gram936_left := by decide +kernel

private def box27686_7_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram936_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram936_right : Option (Grid 12) := box27686_7_gram936_rightRows.map Grid.ofRows
private theorem box27686_7_gram936_right_eq : splitChild? row27686Orientation.signs box27686_7_gram936_run0 0 0 1 10 (134803401766387) true = box27686_7_gram936_right := by decide +kernel

private def box27686_7_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram936_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_7_gram937_run0 : Option (Grid 12) := box27686_7_gram937_run0Rows.map Grid.ofRows
private theorem box27686_7_gram937_run0_eq : (box27686_7_gram936_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_7_gram937_run0 := by decide +kernel

private theorem box27686_7_gram937_run : box27686_7_gram936_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_7_gram937_run0 :=
  box27686_7_gram937_run0_eq

private def box27686_7_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram937_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram937_left : Option (Grid 12) := box27686_7_gram937_leftRows.map Grid.ofRows
private theorem box27686_7_gram937_left_eq : splitChild? row27686Orientation.signs box27686_7_gram937_run0 0 0 3 7 (96699644592924) false = box27686_7_gram937_left := by decide +kernel

private def box27686_7_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram937_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram937_right : Option (Grid 12) := box27686_7_gram937_rightRows.map Grid.ofRows
private theorem box27686_7_gram937_right_eq : splitChild? row27686Orientation.signs box27686_7_gram937_run0 0 0 3 7 (96699644592924) true = box27686_7_gram937_right := by decide +kernel

private def box27686_7_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram937_left.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031))).map Grid.toRows)
private def box27686_7_gram938_run0 : Option (Grid 12) := box27686_7_gram938_run0Rows.map Grid.ofRows
private theorem box27686_7_gram938_run0_eq : (box27686_7_gram937_left.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031)) = box27686_7_gram938_run0 := by decide +kernel

private theorem box27686_7_gram938_run : box27686_7_gram937_left.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031) = box27686_7_gram938_run0 :=
  box27686_7_gram938_run0_eq

private def box27686_7_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram938_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram938_left : Option (Grid 12) := box27686_7_gram938_leftRows.map Grid.ofRows
private theorem box27686_7_gram938_left_eq : splitChild? row27686Orientation.signs box27686_7_gram938_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram938_left := by decide +kernel

private def box27686_7_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram938_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram938_right : Option (Grid 12) := box27686_7_gram938_rightRows.map Grid.ofRows
private theorem box27686_7_gram938_right_eq : splitChild? row27686Orientation.signs box27686_7_gram938_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram938_right := by decide +kernel

private def box27686_7_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram938_left.bind (run row27686Orientation.signs 12 0x984084a04031327084a787a380a3a073a072a37143717031))).map Grid.toRows)
private def box27686_7_gram939_run0 : Option (Grid 12) := box27686_7_gram939_run0Rows.map Grid.ofRows
private theorem box27686_7_gram939_run0_eq : (box27686_7_gram938_left.bind (run row27686Orientation.signs 12 0x984084a04031327084a787a380a3a073a072a37143717031)) = box27686_7_gram939_run0 := by decide +kernel

private theorem box27686_7_gram939_run : box27686_7_gram938_left.bind (run row27686Orientation.signs 12 0x984084a04031327084a787a380a3a073a072a37143717031) = box27686_7_gram939_run0 :=
  box27686_7_gram939_run0_eq

private def box27686_7_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram939_run0 0 0 1 10 (123059697599744) false).map Grid.toRows)
private def box27686_7_gram939_left : Option (Grid 12) := box27686_7_gram939_leftRows.map Grid.ofRows
private theorem box27686_7_gram939_left_eq : splitChild? row27686Orientation.signs box27686_7_gram939_run0 0 0 1 10 (123059697599744) false = box27686_7_gram939_left := by decide +kernel

private def box27686_7_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram939_run0 0 0 1 10 (123059697599744) true).map Grid.toRows)
private def box27686_7_gram939_right : Option (Grid 12) := box27686_7_gram939_rightRows.map Grid.ofRows
private theorem box27686_7_gram939_right_eq : splitChild? row27686Orientation.signs box27686_7_gram939_run0 0 0 1 10 (123059697599744) true = box27686_7_gram939_right := by decide +kernel

private def box27686_7_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram939_left.bind (run row27686Orientation.signs 31 0x6320607252737692967284a092a03270a9409783a2738073975387a1a05170519541503181935073914354715371984043a7a983807387a175a1a471a371))).map Grid.toRows)
private def box27686_7_gram940_run0 : Option (Grid 12) := box27686_7_gram940_run0Rows.map Grid.ofRows
private theorem box27686_7_gram940_run0_eq : (box27686_7_gram939_left.bind (run row27686Orientation.signs 31 0x6320607252737692967284a092a03270a9409783a2738073975387a1a05170519541503181935073914354715371984043a7a983807387a175a1a471a371)) = box27686_7_gram940_run0 := by decide +kernel

private theorem box27686_7_gram940_run : box27686_7_gram939_left.bind (run row27686Orientation.signs 31 0x6320607252737692967284a092a03270a9409783a2738073975387a1a05170519541503181935073914354715371984043a7a983807387a175a1a471a371) = box27686_7_gram940_run0 :=
  box27686_7_gram940_run0_eq

private def box27686_7_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram940_run0 0 0 3 7 (90668201138850) false).map Grid.toRows)
private def box27686_7_gram940_left : Option (Grid 12) := box27686_7_gram940_leftRows.map Grid.ofRows
private theorem box27686_7_gram940_left_eq : splitChild? row27686Orientation.signs box27686_7_gram940_run0 0 0 3 7 (90668201138850) false = box27686_7_gram940_left := by decide +kernel

private def box27686_7_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram940_run0 0 0 3 7 (90668201138850) true).map Grid.toRows)
private def box27686_7_gram940_right : Option (Grid 12) := box27686_7_gram940_rightRows.map Grid.ofRows
private theorem box27686_7_gram940_right_eq : splitChild? row27686Orientation.signs box27686_7_gram940_run0 0 0 3 7 (90668201138850) true = box27686_7_gram940_right := by decide +kernel

private def box27686_7_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram940_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b882a721a796a561a5a68581938573a27382732173a0738073914390439672607287a195717051954150314031a621862192a082a032a0a940984043a721a761a584938193a9839783a27382732173a07380739753a6539143a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_7_gram941_run0 : Option (Grid 12) := box27686_7_gram941_run0Rows.map Grid.ofRows
private theorem box27686_7_gram941_run0_eq : (box27686_7_gram940_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b882a721a796a561a5a68581938573a27382732173a0738073914390439672607287a195717051954150314031a621862192a082a032a0a940984043a721a761a584938193a9839783a27382732173a07380739753a6539143a0726352a3715371437170313270)) = box27686_7_gram941_run0 := by decide +kernel

private def box27686_7_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram941_run0.bind (run row27686Orientation.signs 24 0x8621618086b960a996b882a721a796a561a5a68581938573a27382732173a0738073914390439672607287a195717051))).map Grid.toRows)
private def box27686_7_gram941_run32 : Option (Grid 12) := box27686_7_gram941_run32Rows.map Grid.ofRows
private theorem box27686_7_gram941_run32_eq : (box27686_7_gram941_run0.bind (run row27686Orientation.signs 24 0x8621618086b960a996b882a721a796a561a5a68581938573a27382732173a0738073914390439672607287a195717051)) = box27686_7_gram941_run32 := by decide +kernel

private theorem box27686_7_gram941_run : box27686_7_gram940_left.bind (run row27686Orientation.signs 56 0x8621618086b960a996b882a721a796a561a5a68581938573a27382732173a0738073914390439672607287a195717051954150314031a621862192a082a032a0a940984043a721a761a584938193a9839783a27382732173a07380739753a6539143a0726352a3715371437170313270) = box27686_7_gram941_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8621618086b960a996b882a721a796a561a5a68581938573a27382732173a0738073914390439672607287a195717051954150314031a621862192a082a032a0a940984043a721a761a584938193a9839783a27382732173a07380739753a6539143a0726352a3715371437170313270 box27686_7_gram941_run0_eq (box27686_7_gram941_run32_eq)

def box27686_7_gram941 : Tree 12 := .close 56 0x8621618086b960a996b882a721a796a561a5a68581938573a27382732173a0738073914390439672607287a195717051954150314031a621862192a082a032a0a940984043a721a761a584938193a9839783a27382732173a07380739753a6539143a0726352a3715371437170313270
private theorem box27686_7_gram941_checked : box27686_7_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram940_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram941_run (by decide +kernel)

private def box27686_7_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram940_right.bind (run row27686Orientation.signs 25 0x98b6967586759783857397539543762198402130861043a732a721a761a584938073a65363529571a3715371437197317031))).map Grid.toRows)
private def box27686_7_gram942_run0 : Option (Grid 12) := box27686_7_gram942_run0Rows.map Grid.ofRows
private theorem box27686_7_gram942_run0_eq : (box27686_7_gram940_right.bind (run row27686Orientation.signs 25 0x98b6967586759783857397539543762198402130861043a732a721a761a584938073a65363529571a3715371437197317031)) = box27686_7_gram942_run0 := by decide +kernel

private theorem box27686_7_gram942_run : box27686_7_gram940_right.bind (run row27686Orientation.signs 25 0x98b6967586759783857397539543762198402130861043a732a721a761a584938073a65363529571a3715371437197317031) = box27686_7_gram942_run0 :=
  box27686_7_gram942_run0_eq

def box27686_7_gram942 : Tree 12 := .close 25 0x98b6967586759783857397539543762198402130861043a732a721a761a584938073a65363529571a3715371437197317031
private theorem box27686_7_gram942_checked : box27686_7_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram940_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram942_run (by decide +kernel)

def box27686_7_gram940 : Tree 12 := .split 31 0x6320607252737692967284a092a03270a9409783a2738073975387a1a05170519541503181935073914354715371984043a7a983807387a175a1a471a371 3 7 (90668201138850) box27686_7_gram941 box27686_7_gram942
private theorem box27686_7_gram940_checked : box27686_7_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram939_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram940_run box27686_7_gram940_left_eq box27686_7_gram940_right_eq box27686_7_gram941_checked box27686_7_gram942_checked

private def box27686_7_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram939_right.bind (run row27686Orientation.signs 27 0x21868675617587a385a382a3a2738273a37286717621a3212130321021a776a2615285715371a2715271213032a721a7a27375a1a371))).map Grid.toRows)
private def box27686_7_gram943_run0 : Option (Grid 12) := box27686_7_gram943_run0Rows.map Grid.ofRows
private theorem box27686_7_gram943_run0_eq : (box27686_7_gram939_right.bind (run row27686Orientation.signs 27 0x21868675617587a385a382a3a2738273a37286717621a3212130321021a776a2615285715371a2715271213032a721a7a27375a1a371)) = box27686_7_gram943_run0 := by decide +kernel

private theorem box27686_7_gram943_run : box27686_7_gram939_right.bind (run row27686Orientation.signs 27 0x21868675617587a385a382a3a2738273a37286717621a3212130321021a776a2615285715371a2715271213032a721a7a27375a1a371) = box27686_7_gram943_run0 :=
  box27686_7_gram943_run0_eq

def box27686_7_gram943 : Tree 12 := .close 27 0x21868675617587a385a382a3a2738273a37286717621a3212130321021a776a2615285715371a2715271213032a721a7a27375a1a371
private theorem box27686_7_gram943_checked : box27686_7_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram939_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram943_run (by decide +kernel)

def box27686_7_gram939 : Tree 12 := .split 12 0x984084a04031327084a787a380a3a073a072a37143717031 1 10 (123059697599744) box27686_7_gram940 box27686_7_gram943
private theorem box27686_7_gram939_checked : box27686_7_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram938_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram939_run box27686_7_gram939_left_eq box27686_7_gram939_right_eq box27686_7_gram940_checked box27686_7_gram943_checked

private def box27686_7_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram938_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a273a07284715371a271403132a02130321084a743a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_7_gram944_run0 : Option (Grid 12) := box27686_7_gram944_run0Rows.map Grid.ofRows
private theorem box27686_7_gram944_run0_eq : (box27686_7_gram938_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a273a07284715371a271403132a02130321084a743a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031)) = box27686_7_gram944_run0 := by decide +kernel

private def box27686_7_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram944_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37295418541))).map Grid.toRows)
private def box27686_7_gram944_run32 : Option (Grid 12) := box27686_7_gram944_run32Rows.map Grid.ofRows
private theorem box27686_7_gram944_run32_eq : (box27686_7_gram944_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37295418541)) = box27686_7_gram944_run32 := by decide +kernel

private def box27686_7_gram944_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram944_run32.bind (run row27686Orientation.signs 30 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a073))).map Grid.toRows)
private def box27686_7_gram944_run64 : Option (Grid 12) := box27686_7_gram944_run64Rows.map Grid.ofRows
private theorem box27686_7_gram944_run64_eq : (box27686_7_gram944_run32.bind (run row27686Orientation.signs 30 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a073)) = box27686_7_gram944_run64 := by decide +kernel

private theorem box27686_7_gram944_run : box27686_7_gram938_right.bind (run row27686Orientation.signs 94 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a273a07284715371a271403132a02130321084a743a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031) = box27686_7_gram944_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a273a07284715371a271403132a02130321084a743a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031 box27686_7_gram944_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37295418541 box27686_7_gram944_run32_eq (box27686_7_gram944_run64_eq))

def box27686_7_gram944 : Tree 12 := .close 94 0x409884a798b6967587a380a3a07380a2a382a372a072873286718261762198a0a9402130321096b821a78675617587a382a38573a27382738173a0738073a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a273a07284715371a271403132a02130321084a743a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031
private theorem box27686_7_gram944_checked : box27686_7_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram938_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram944_run (by decide +kernel)

def box27686_7_gram938 : Tree 12 := .split 5 0x3270923043a7a3717031 1 7 (-29110064266603) box27686_7_gram939 box27686_7_gram944
private theorem box27686_7_gram938_checked : box27686_7_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram937_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram938_run box27686_7_gram938_left_eq box27686_7_gram938_right_eq box27686_7_gram939_checked box27686_7_gram944_checked

private def box27686_7_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram937_right.bind (run row27686Orientation.signs 5 0x213043a732a7a273a371))).map Grid.toRows)
private def box27686_7_gram945_run0 : Option (Grid 12) := box27686_7_gram945_run0Rows.map Grid.ofRows
private theorem box27686_7_gram945_run0_eq : (box27686_7_gram937_right.bind (run row27686Orientation.signs 5 0x213043a732a7a273a371)) = box27686_7_gram945_run0 := by decide +kernel

private theorem box27686_7_gram945_run : box27686_7_gram937_right.bind (run row27686Orientation.signs 5 0x213043a732a7a273a371) = box27686_7_gram945_run0 :=
  box27686_7_gram945_run0_eq

private def box27686_7_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram945_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram945_left : Option (Grid 12) := box27686_7_gram945_leftRows.map Grid.ofRows
private theorem box27686_7_gram945_left_eq : splitChild? row27686Orientation.signs box27686_7_gram945_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram945_left := by decide +kernel

private def box27686_7_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram945_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram945_right : Option (Grid 12) := box27686_7_gram945_rightRows.map Grid.ofRows
private theorem box27686_7_gram945_right_eq : splitChild? row27686Orientation.signs box27686_7_gram945_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram945_right := by decide +kernel

private def box27686_7_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram945_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598a3a9839783a37286717621a94098402130321021a761a587a3a3729571a271a62184a0213063206120321021a7a0739753a2719541213021a780735471a27140313270213084a732a787a39143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram946_run0 : Option (Grid 12) := box27686_7_gram946_run0Rows.map Grid.ofRows
private theorem box27686_7_gram946_run0_eq : (box27686_7_gram945_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598a3a9839783a37286717621a94098402130321021a761a587a3a3729571a271a62184a0213063206120321021a7a0739753a2719541213021a780735471a27140313270213084a732a787a39143a072607275a1a471a37143717031)) = box27686_7_gram946_run0 := by decide +kernel

private def box27686_7_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram946_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b69675637598a3a9839783a37286717621a94098402130321021a761a587a3a372))).map Grid.toRows)
private def box27686_7_gram946_run32 : Option (Grid 12) := box27686_7_gram946_run32Rows.map Grid.ofRows
private theorem box27686_7_gram946_run32_eq : (box27686_7_gram946_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b69675637598a3a9839783a37286717621a94098402130321021a761a587a3a372)) = box27686_7_gram946_run32 := by decide +kernel

private theorem box27686_7_gram946_run : box27686_7_gram945_left.bind (run row27686Orientation.signs 52 0x63b996b8b39898b69675637598a3a9839783a37286717621a94098402130321021a761a587a3a3729571a271a62184a0213063206120321021a7a0739753a2719541213021a780735471a27140313270213084a732a787a39143a072607275a1a471a37143717031) = box27686_7_gram946_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b69675637598a3a9839783a37286717621a94098402130321021a761a587a3a3729571a271a62184a0213063206120321021a7a0739753a2719541213021a780735471a27140313270213084a732a787a39143a072607275a1a471a37143717031 box27686_7_gram946_run0_eq (box27686_7_gram946_run32_eq)

def box27686_7_gram946 : Tree 12 := .close 52 0x63b996b8b39898b69675637598a3a9839783a37286717621a94098402130321021a761a587a3a3729571a271a62184a0213063206120321021a7a0739753a2719541213021a780735471a27140313270213084a732a787a39143a072607275a1a471a37143717031
private theorem box27686_7_gram946_checked : box27686_7_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram946_run (by decide +kernel)

private def box27686_7_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram945_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_7_gram947_run0 : Option (Grid 12) := box27686_7_gram947_run0Rows.map Grid.ofRows
private theorem box27686_7_gram947_run0_eq : (box27686_7_gram945_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_7_gram947_run0 := by decide +kernel

private theorem box27686_7_gram947_run : box27686_7_gram945_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_7_gram947_run0 :=
  box27686_7_gram947_run0_eq

def box27686_7_gram947 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_7_gram947_checked : box27686_7_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram945_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram947_run (by decide +kernel)

def box27686_7_gram945 : Tree 12 := .split 5 0x213043a732a7a273a371 1 7 (-29110064266603) box27686_7_gram946 box27686_7_gram947
private theorem box27686_7_gram945_checked : box27686_7_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram937_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram945_run box27686_7_gram945_left_eq box27686_7_gram945_right_eq box27686_7_gram946_checked box27686_7_gram947_checked

def box27686_7_gram937 : Tree 12 := .split 2 0x54a1a471 3 7 (96699644592924) box27686_7_gram938 box27686_7_gram945
private theorem box27686_7_gram937_checked : box27686_7_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram936_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram937_run box27686_7_gram937_left_eq box27686_7_gram937_right_eq box27686_7_gram938_checked box27686_7_gram945_checked

private def box27686_7_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram936_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_7_gram948_run0 : Option (Grid 12) := box27686_7_gram948_run0Rows.map Grid.ofRows
private theorem box27686_7_gram948_run0_eq : (box27686_7_gram936_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371)) = box27686_7_gram948_run0 := by decide +kernel

private theorem box27686_7_gram948_run : box27686_7_gram936_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371) = box27686_7_gram948_run0 :=
  box27686_7_gram948_run0_eq

def box27686_7_gram948 : Tree 12 := .close 27 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_7_gram948_checked : box27686_7_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram936_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram948_run (by decide +kernel)

def box27686_7_gram936 : Tree 12 := .split 2 0x32707031 1 10 (134803401766387) box27686_7_gram937 box27686_7_gram948
theorem box27686_7_gram936_checked : box27686_7_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram916_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram936_run box27686_7_gram936_left_eq box27686_7_gram936_right_eq box27686_7_gram937_checked box27686_7_gram948_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
