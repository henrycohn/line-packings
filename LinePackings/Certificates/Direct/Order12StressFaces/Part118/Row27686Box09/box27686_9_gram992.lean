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
private def box27686_9_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram968_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_9_gram992_run0 : Option (Grid 12) := box27686_9_gram992_run0Rows.map Grid.ofRows
private theorem box27686_9_gram992_run0_eq : (box27686_9_gram968_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_9_gram992_run0 := by decide +kernel

private theorem box27686_9_gram992_run : box27686_9_gram968_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_9_gram992_run0 :=
  box27686_9_gram992_run0_eq

private def box27686_9_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram992_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram992_left : Option (Grid 12) := box27686_9_gram992_leftRows.map Grid.ofRows
private theorem box27686_9_gram992_left_eq : splitChild? row27686Orientation.signs box27686_9_gram992_run0 0 0 1 10 (135438415910916) false = box27686_9_gram992_left := by decide +kernel

private def box27686_9_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram992_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram992_right : Option (Grid 12) := box27686_9_gram992_rightRows.map Grid.ofRows
private theorem box27686_9_gram992_right_eq : splitChild? row27686Orientation.signs box27686_9_gram992_run0 0 0 1 10 (135438415910916) true = box27686_9_gram992_right := by decide +kernel

private def box27686_9_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram992_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_9_gram993_run0 : Option (Grid 12) := box27686_9_gram993_run0Rows.map Grid.ofRows
private theorem box27686_9_gram993_run0_eq : (box27686_9_gram992_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_9_gram993_run0 := by decide +kernel

private theorem box27686_9_gram993_run : box27686_9_gram992_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_9_gram993_run0 :=
  box27686_9_gram993_run0_eq

private def box27686_9_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram993_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram993_left : Option (Grid 12) := box27686_9_gram993_leftRows.map Grid.ofRows
private theorem box27686_9_gram993_left_eq : splitChild? row27686Orientation.signs box27686_9_gram993_run0 0 0 3 7 (97315743676151) false = box27686_9_gram993_left := by decide +kernel

private def box27686_9_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram993_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram993_right : Option (Grid 12) := box27686_9_gram993_rightRows.map Grid.ofRows
private theorem box27686_9_gram993_right_eq : splitChild? row27686Orientation.signs box27686_9_gram993_run0 0 0 3 7 (97315743676151) true = box27686_9_gram993_right := by decide +kernel

private def box27686_9_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram993_left.bind (run row27686Orientation.signs 6 0x2130a27332709230a3717031))).map Grid.toRows)
private def box27686_9_gram994_run0 : Option (Grid 12) := box27686_9_gram994_run0Rows.map Grid.ofRows
private theorem box27686_9_gram994_run0_eq : (box27686_9_gram993_left.bind (run row27686Orientation.signs 6 0x2130a27332709230a3717031)) = box27686_9_gram994_run0 := by decide +kernel

private theorem box27686_9_gram994_run : box27686_9_gram993_left.bind (run row27686Orientation.signs 6 0x2130a27332709230a3717031) = box27686_9_gram994_run0 :=
  box27686_9_gram994_run0_eq

private def box27686_9_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram994_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram994_left : Option (Grid 12) := box27686_9_gram994_leftRows.map Grid.ofRows
private theorem box27686_9_gram994_left_eq : splitChild? row27686Orientation.signs box27686_9_gram994_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram994_left := by decide +kernel

private def box27686_9_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram994_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram994_right : Option (Grid 12) := box27686_9_gram994_rightRows.map Grid.ofRows
private theorem box27686_9_gram994_right_eq : splitChild? row27686Orientation.signs box27686_9_gram994_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram994_right := by decide +kernel

private def box27686_9_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram994_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_9_gram995_run0 : Option (Grid 12) := box27686_9_gram995_run0Rows.map Grid.ofRows
private theorem box27686_9_gram995_run0_eq : (box27686_9_gram994_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_9_gram995_run0 := by decide +kernel

private theorem box27686_9_gram995_run : box27686_9_gram994_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_9_gram995_run0 :=
  box27686_9_gram995_run0_eq

private def box27686_9_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram995_run0 0 0 1 10 (123738974783873) false).map Grid.toRows)
private def box27686_9_gram995_left : Option (Grid 12) := box27686_9_gram995_leftRows.map Grid.ofRows
private theorem box27686_9_gram995_left_eq : splitChild? row27686Orientation.signs box27686_9_gram995_run0 0 0 1 10 (123738974783873) false = box27686_9_gram995_left := by decide +kernel

private def box27686_9_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram995_run0 0 0 1 10 (123738974783873) true).map Grid.toRows)
private def box27686_9_gram995_right : Option (Grid 12) := box27686_9_gram995_rightRows.map Grid.ofRows
private theorem box27686_9_gram995_right_eq : splitChild? row27686Orientation.signs box27686_9_gram995_run0 0 0 1 10 (123738974783873) true = box27686_9_gram995_right := by decide +kernel

private def box27686_9_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram995_left.bind (run row27686Orientation.signs 10 0x98405471403184a743a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_9_gram996_run0 : Option (Grid 12) := box27686_9_gram996_run0Rows.map Grid.ofRows
private theorem box27686_9_gram996_run0_eq : (box27686_9_gram995_left.bind (run row27686Orientation.signs 10 0x98405471403184a743a7807387a175a1a471a371)) = box27686_9_gram996_run0 := by decide +kernel

private theorem box27686_9_gram996_run : box27686_9_gram995_left.bind (run row27686Orientation.signs 10 0x98405471403184a743a7807387a175a1a471a371) = box27686_9_gram996_run0 :=
  box27686_9_gram996_run0_eq

private def box27686_9_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram996_run0 0 0 3 7 (91298003731872) false).map Grid.toRows)
private def box27686_9_gram996_left : Option (Grid 12) := box27686_9_gram996_leftRows.map Grid.ofRows
private theorem box27686_9_gram996_left_eq : splitChild? row27686Orientation.signs box27686_9_gram996_run0 0 0 3 7 (91298003731872) false = box27686_9_gram996_left := by decide +kernel

private def box27686_9_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram996_run0 0 0 3 7 (91298003731872) true).map Grid.toRows)
private def box27686_9_gram996_right : Option (Grid 12) := box27686_9_gram996_rightRows.map Grid.ofRows
private theorem box27686_9_gram996_right_eq : splitChild? row27686Orientation.signs box27686_9_gram996_run0 0 0 3 7 (91298003731872) true = box27686_9_gram996_right := by decide +kernel

private def box27686_9_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram996_left.bind (run row27686Orientation.signs 32 0x98b69675978387a18671957195417621984021a761a584938193a273217380739753a653914390437692635287a19541403184a092a032a0a940632043a781939783a2735273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_9_gram997_run0 : Option (Grid 12) := box27686_9_gram997_run0Rows.map Grid.ofRows
private theorem box27686_9_gram997_run0_eq : (box27686_9_gram996_left.bind (run row27686Orientation.signs 32 0x98b69675978387a18671957195417621984021a761a584938193a273217380739753a653914390437692635287a19541403184a092a032a0a940632043a781939783a2735273a07380739143a0726072a3715371437170313270)) = box27686_9_gram997_run0 := by decide +kernel

private def box27686_9_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram997_run0.bind (run row27686Orientation.signs 13 0x98b69675978387a18671957195417621984021a761a584938193))).map Grid.toRows)
private def box27686_9_gram997_run32 : Option (Grid 12) := box27686_9_gram997_run32Rows.map Grid.ofRows
private theorem box27686_9_gram997_run32_eq : (box27686_9_gram997_run0.bind (run row27686Orientation.signs 13 0x98b69675978387a18671957195417621984021a761a584938193)) = box27686_9_gram997_run32 := by decide +kernel

private theorem box27686_9_gram997_run : box27686_9_gram996_left.bind (run row27686Orientation.signs 45 0x98b69675978387a18671957195417621984021a761a584938193a273217380739753a653914390437692635287a19541403184a092a032a0a940632043a781939783a2735273a07380739143a0726072a3715371437170313270) = box27686_9_gram997_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b69675978387a18671957195417621984021a761a584938193a273217380739753a653914390437692635287a19541403184a092a032a0a940632043a781939783a2735273a07380739143a0726072a3715371437170313270 box27686_9_gram997_run0_eq (box27686_9_gram997_run32_eq)

def box27686_9_gram997 : Tree 12 := .close 45 0x98b69675978387a18671957195417621984021a761a584938193a273217380739753a653914390437692635287a19541403184a092a032a0a940632043a781939783a2735273a07380739143a0726072a3715371437170313270
private theorem box27686_9_gram997_checked : box27686_9_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram996_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram997_run (by decide +kernel)

private def box27686_9_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram996_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a195418621762182a0984061a584938193a653914376926352403184a092a032a0a9402130632043a732a721a79783a2735273a0738073a0726072a371537143717031))).map Grid.toRows)
private def box27686_9_gram998_run0 : Option (Grid 12) := box27686_9_gram998_run0Rows.map Grid.ofRows
private theorem box27686_9_gram998_run0_eq : (box27686_9_gram996_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a195418621762182a0984061a584938193a653914376926352403184a092a032a0a9402130632043a732a721a79783a2735273a0738073a0726072a371537143717031)) = box27686_9_gram998_run0 := by decide +kernel

private def box27686_9_gram998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram998_run0.bind (run row27686Orientation.signs 7 0x98b6967586759783857387a19541))).map Grid.toRows)
private def box27686_9_gram998_run32 : Option (Grid 12) := box27686_9_gram998_run32Rows.map Grid.ofRows
private theorem box27686_9_gram998_run32_eq : (box27686_9_gram998_run0.bind (run row27686Orientation.signs 7 0x98b6967586759783857387a19541)) = box27686_9_gram998_run32 := by decide +kernel

private theorem box27686_9_gram998_run : box27686_9_gram996_right.bind (run row27686Orientation.signs 39 0x98b6967586759783857387a195418621762182a0984061a584938193a653914376926352403184a092a032a0a9402130632043a732a721a79783a2735273a0738073a0726072a371537143717031) = box27686_9_gram998_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6967586759783857387a195418621762182a0984061a584938193a653914376926352403184a092a032a0a9402130632043a732a721a79783a2735273a0738073a0726072a371537143717031 box27686_9_gram998_run0_eq (box27686_9_gram998_run32_eq)

def box27686_9_gram998 : Tree 12 := .close 39 0x98b6967586759783857387a195418621762182a0984061a584938193a653914376926352403184a092a032a0a9402130632043a732a721a79783a2735273a0738073a0726072a371537143717031
private theorem box27686_9_gram998_checked : box27686_9_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram996_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram998_run (by decide +kernel)

def box27686_9_gram996 : Tree 12 := .split 10 0x98405471403184a743a7807387a175a1a471a371 3 7 (91298003731872) box27686_9_gram997 box27686_9_gram998
private theorem box27686_9_gram996_checked : box27686_9_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram995_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram996_run box27686_9_gram996_left_eq box27686_9_gram996_right_eq box27686_9_gram997_checked box27686_9_gram998_checked

private def box27686_9_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram995_right.bind (run row27686Orientation.signs 30 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a761a5a271a621213082a732a721a761a587a3a27387a175a1a371))).map Grid.toRows)
private def box27686_9_gram999_run0 : Option (Grid 12) := box27686_9_gram999_run0Rows.map Grid.ofRows
private theorem box27686_9_gram999_run0_eq : (box27686_9_gram995_right.bind (run row27686Orientation.signs 30 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a761a5a271a621213082a732a721a761a587a3a27387a175a1a371)) = box27686_9_gram999_run0 := by decide +kernel

private theorem box27686_9_gram999_run : box27686_9_gram995_right.bind (run row27686Orientation.signs 30 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a761a5a271a621213082a732a721a761a587a3a27387a175a1a371) = box27686_9_gram999_run0 :=
  box27686_9_gram999_run0_eq

def box27686_9_gram999 : Tree 12 := .close 30 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a761a5a271a621213082a732a721a761a587a3a27387a175a1a371
private theorem box27686_9_gram999_checked : box27686_9_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram995_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram999_run (by decide +kernel)

def box27686_9_gram995 : Tree 12 := .split 2 0x32707031 1 10 (123738974783873) box27686_9_gram996 box27686_9_gram999
private theorem box27686_9_gram995_checked : box27686_9_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram994_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram995_run box27686_9_gram995_left_eq box27686_9_gram995_right_eq box27686_9_gram996_checked box27686_9_gram999_checked

private def box27686_9_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram994_right.bind (run row27686Orientation.signs 32 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321084a743a732a721a7a974a273a073a072607287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_9_gram1000_run0 : Option (Grid 12) := box27686_9_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1000_run0_eq : (box27686_9_gram994_right.bind (run row27686Orientation.signs 32 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321084a743a732a721a7a974a273a073a072607287a175a15471a3714371765197417031)) = box27686_9_gram1000_run0 := by decide +kernel

private def box27686_9_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1000_run0.bind (run row27686Orientation.signs 32 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a37295418541))).map Grid.toRows)
private def box27686_9_gram1000_run32 : Option (Grid 12) := box27686_9_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1000_run32_eq : (box27686_9_gram1000_run0.bind (run row27686Orientation.signs 32 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a37295418541)) = box27686_9_gram1000_run32 := by decide +kernel

private def box27686_9_gram1000_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1000_run32.bind (run row27686Orientation.signs 25 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a2738273))).map Grid.toRows)
private def box27686_9_gram1000_run64 : Option (Grid 12) := box27686_9_gram1000_run64Rows.map Grid.ofRows
private theorem box27686_9_gram1000_run64_eq : (box27686_9_gram1000_run32.bind (run row27686Orientation.signs 25 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a2738273)) = box27686_9_gram1000_run64 := by decide +kernel

private theorem box27686_9_gram1000_run : box27686_9_gram994_right.bind (run row27686Orientation.signs 89 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321084a743a732a721a7a974a273a073a072607287a175a15471a3714371765197417031) = box27686_9_gram1000_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321084a743a732a721a7a974a273a073a072607287a175a15471a3714371765197417031 box27686_9_gram1000_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a37295418541 box27686_9_gram1000_run32_eq (box27686_9_gram1000_run64_eq))

def box27686_9_gram1000 : Tree 12 := .close 89 0x90a898b6967580a3a07380a2a382a37286718261762198a0a9402130321096b821a798b696758675617587a38573a27382738173a0738073a372a0728671762198a0a9402130321021a761a587a3a2738073a6537653a372635221306320321021a787a3a2735273a0739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321084a743a732a721a7a974a273a073a072607287a175a15471a3714371765197417031
private theorem box27686_9_gram1000_checked : box27686_9_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1000_run (by decide +kernel)

def box27686_9_gram994 : Tree 12 := .split 6 0x2130a27332709230a3717031 1 7 (-30143445767528) box27686_9_gram995 box27686_9_gram1000
private theorem box27686_9_gram994_checked : box27686_9_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram994_run box27686_9_gram994_left_eq box27686_9_gram994_right_eq box27686_9_gram995_checked box27686_9_gram1000_checked

private def box27686_9_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram993_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031))).map Grid.toRows)
private def box27686_9_gram1001_run0 : Option (Grid 12) := box27686_9_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1001_run0_eq : (box27686_9_gram993_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031)) = box27686_9_gram1001_run0 := by decide +kernel

private theorem box27686_9_gram1001_run : box27686_9_gram993_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031) = box27686_9_gram1001_run0 :=
  box27686_9_gram1001_run0_eq

private def box27686_9_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1001_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram1001_left : Option (Grid 12) := box27686_9_gram1001_leftRows.map Grid.ofRows
private theorem box27686_9_gram1001_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1001_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram1001_left := by decide +kernel

private def box27686_9_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1001_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram1001_right : Option (Grid 12) := box27686_9_gram1001_rightRows.map Grid.ofRows
private theorem box27686_9_gram1001_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1001_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram1001_right := by decide +kernel

private def box27686_9_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1001_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38273a37286717621321021a761a587a376a2a3729571a271a621984021306120321021a7a271954184a09740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a471a371437197317031))).map Grid.toRows)
private def box27686_9_gram1002_run0 : Option (Grid 12) := box27686_9_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1002_run0_eq : (box27686_9_gram1001_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38273a37286717621321021a761a587a376a2a3729571a271a621984021306120321021a7a271954184a09740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a471a371437197317031)) = box27686_9_gram1002_run0 := by decide +kernel

private def box27686_9_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1002_run0.bind (run row27686Orientation.signs 18 0x826186b996b898b69675617582a38273a37286717621321021a761a587a376a2a3729571))).map Grid.toRows)
private def box27686_9_gram1002_run32 : Option (Grid 12) := box27686_9_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1002_run32_eq : (box27686_9_gram1002_run0.bind (run row27686Orientation.signs 18 0x826186b996b898b69675617582a38273a37286717621321021a761a587a376a2a3729571)) = box27686_9_gram1002_run32 := by decide +kernel

private theorem box27686_9_gram1002_run : box27686_9_gram1001_left.bind (run row27686Orientation.signs 50 0x826186b996b898b69675617582a38273a37286717621321021a761a587a376a2a3729571a271a621984021306120321021a7a271954184a09740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a471a371437197317031) = box27686_9_gram1002_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x826186b996b898b69675617582a38273a37286717621321021a761a587a376a2a3729571a271a621984021306120321021a7a271954184a09740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a471a371437197317031 box27686_9_gram1002_run0_eq (box27686_9_gram1002_run32_eq)

def box27686_9_gram1002 : Tree 12 := .close 50 0x826186b996b898b69675617582a38273a37286717621321021a761a587a376a2a3729571a271a621984021306120321021a7a271954184a09740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a471a371437197317031
private theorem box27686_9_gram1002_checked : box27686_9_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1001_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1002_run (by decide +kernel)

private def box27686_9_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1001_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_9_gram1003_run0 : Option (Grid 12) := box27686_9_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1003_run0_eq : (box27686_9_gram1001_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_9_gram1003_run0 := by decide +kernel

private theorem box27686_9_gram1003_run : box27686_9_gram1001_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_9_gram1003_run0 :=
  box27686_9_gram1003_run0_eq

def box27686_9_gram1003 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_9_gram1003_checked : box27686_9_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1001_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1003_run (by decide +kernel)

def box27686_9_gram1001 : Tree 12 := .split 7 0x3270213043a732a7a273a3717031 1 7 (-30143445767528) box27686_9_gram1002 box27686_9_gram1003
private theorem box27686_9_gram1001_checked : box27686_9_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1001_run box27686_9_gram1001_left_eq box27686_9_gram1001_right_eq box27686_9_gram1002_checked box27686_9_gram1003_checked

def box27686_9_gram993 : Tree 12 := .split 2 0x54a1a471 3 7 (97315743676151) box27686_9_gram994 box27686_9_gram1001
private theorem box27686_9_gram993_checked : box27686_9_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram992_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram993_run box27686_9_gram993_left_eq box27686_9_gram993_right_eq box27686_9_gram994_checked box27686_9_gram1001_checked

private def box27686_9_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram992_right.bind (run row27686Orientation.signs 32 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_9_gram1004_run0 : Option (Grid 12) := box27686_9_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1004_run0_eq : (box27686_9_gram992_right.bind (run row27686Orientation.signs 32 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_9_gram1004_run0 := by decide +kernel

private def box27686_9_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1004_run0.bind (run row27686Orientation.signs 1 0x32a7))).map Grid.toRows)
private def box27686_9_gram1004_run32 : Option (Grid 12) := box27686_9_gram1004_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1004_run32_eq : (box27686_9_gram1004_run0.bind (run row27686Orientation.signs 1 0x32a7)) = box27686_9_gram1004_run32 := by decide +kernel

private theorem box27686_9_gram1004_run : box27686_9_gram992_right.bind (run row27686Orientation.signs 33 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a7a273a371) = box27686_9_gram1004_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a7a273a371 box27686_9_gram1004_run0_eq (box27686_9_gram1004_run32_eq)

def box27686_9_gram1004 : Tree 12 := .close 33 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_9_gram1004_checked : box27686_9_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram992_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1004_run (by decide +kernel)

def box27686_9_gram992 : Tree 12 := .split 2 0x32707031 1 10 (135438415910916) box27686_9_gram993 box27686_9_gram1004
theorem box27686_9_gram992_checked : box27686_9_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram968_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram992_run box27686_9_gram992_left_eq box27686_9_gram992_right_eq box27686_9_gram993_checked box27686_9_gram1004_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
