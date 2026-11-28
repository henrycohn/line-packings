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
private def box27686_8_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram934_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_8_gram956_run0 : Option (Grid 12) := box27686_8_gram956_run0Rows.map Grid.ofRows
private theorem box27686_8_gram956_run0_eq : (box27686_8_gram934_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_8_gram956_run0 := by decide +kernel

private theorem box27686_8_gram956_run : box27686_8_gram934_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_8_gram956_run0 :=
  box27686_8_gram956_run0_eq

private def box27686_8_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram956_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram956_left : Option (Grid 12) := box27686_8_gram956_leftRows.map Grid.ofRows
private theorem box27686_8_gram956_left_eq : splitChild? row27686Orientation.signs box27686_8_gram956_run0 0 0 1 10 (135120817922785) false = box27686_8_gram956_left := by decide +kernel

private def box27686_8_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram956_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram956_right : Option (Grid 12) := box27686_8_gram956_rightRows.map Grid.ofRows
private theorem box27686_8_gram956_right_eq : splitChild? row27686Orientation.signs box27686_8_gram956_run0 0 0 1 10 (135120817922785) true = box27686_8_gram956_right := by decide +kernel

private def box27686_8_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram956_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_8_gram957_run0 : Option (Grid 12) := box27686_8_gram957_run0Rows.map Grid.ofRows
private theorem box27686_8_gram957_run0_eq : (box27686_8_gram956_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_8_gram957_run0 := by decide +kernel

private theorem box27686_8_gram957_run : box27686_8_gram956_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_8_gram957_run0 :=
  box27686_8_gram957_run0_eq

private def box27686_8_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram957_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram957_left : Option (Grid 12) := box27686_8_gram957_leftRows.map Grid.ofRows
private theorem box27686_8_gram957_left_eq : splitChild? row27686Orientation.signs box27686_8_gram957_run0 0 0 3 7 (97007395969161) false = box27686_8_gram957_left := by decide +kernel

private def box27686_8_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram957_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram957_right : Option (Grid 12) := box27686_8_gram957_rightRows.map Grid.ofRows
private theorem box27686_8_gram957_right_eq : splitChild? row27686Orientation.signs box27686_8_gram957_run0 0 0 3 7 (97007395969161) true = box27686_8_gram957_right := by decide +kernel

private def box27686_8_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram957_left.bind (run row27686Orientation.signs 6 0x3270923043a7a273a3717031))).map Grid.toRows)
private def box27686_8_gram958_run0 : Option (Grid 12) := box27686_8_gram958_run0Rows.map Grid.ofRows
private theorem box27686_8_gram958_run0_eq : (box27686_8_gram957_left.bind (run row27686Orientation.signs 6 0x3270923043a7a273a3717031)) = box27686_8_gram958_run0 := by decide +kernel

private theorem box27686_8_gram958_run : box27686_8_gram957_left.bind (run row27686Orientation.signs 6 0x3270923043a7a273a3717031) = box27686_8_gram958_run0 :=
  box27686_8_gram958_run0_eq

private def box27686_8_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram958_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram958_left : Option (Grid 12) := box27686_8_gram958_leftRows.map Grid.ofRows
private theorem box27686_8_gram958_left_eq : splitChild? row27686Orientation.signs box27686_8_gram958_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram958_left := by decide +kernel

private def box27686_8_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram958_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram958_right : Option (Grid 12) := box27686_8_gram958_rightRows.map Grid.ofRows
private theorem box27686_8_gram958_right_eq : splitChild? row27686Orientation.signs box27686_8_gram958_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram958_right := by decide +kernel

private def box27686_8_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram958_left.bind (run row27686Orientation.signs 11 0x84a04031327084a787a380a3a073a072a37143717031))).map Grid.toRows)
private def box27686_8_gram959_run0 : Option (Grid 12) := box27686_8_gram959_run0Rows.map Grid.ofRows
private theorem box27686_8_gram959_run0_eq : (box27686_8_gram958_left.bind (run row27686Orientation.signs 11 0x84a04031327084a787a380a3a073a072a37143717031)) = box27686_8_gram959_run0 := by decide +kernel

private theorem box27686_8_gram959_run : box27686_8_gram958_left.bind (run row27686Orientation.signs 11 0x84a04031327084a787a380a3a073a072a37143717031) = box27686_8_gram959_run0 :=
  box27686_8_gram959_run0_eq

private def box27686_8_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram959_run0 0 0 1 10 (123399230123297) false).map Grid.toRows)
private def box27686_8_gram959_left : Option (Grid 12) := box27686_8_gram959_leftRows.map Grid.ofRows
private theorem box27686_8_gram959_left_eq : splitChild? row27686Orientation.signs box27686_8_gram959_run0 0 0 1 10 (123399230123297) false = box27686_8_gram959_left := by decide +kernel

private def box27686_8_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram959_run0 0 0 1 10 (123399230123297) true).map Grid.toRows)
private def box27686_8_gram959_right : Option (Grid 12) := box27686_8_gram959_rightRows.map Grid.ofRows
private theorem box27686_8_gram959_right_eq : splitChild? row27686Orientation.signs box27686_8_gram959_run0 0 0 1 10 (123399230123297) true = box27686_8_gram959_right := by decide +kernel

private def box27686_8_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram959_left.bind (run row27686Orientation.signs 21 0x84a09840807387a1a051705195415031819350739143547153714031984043a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_8_gram960_run0 : Option (Grid 12) := box27686_8_gram960_run0Rows.map Grid.ofRows
private theorem box27686_8_gram960_run0_eq : (box27686_8_gram959_left.bind (run row27686Orientation.signs 21 0x84a09840807387a1a051705195415031819350739143547153714031984043a7807387a175a1a471a371)) = box27686_8_gram960_run0 := by decide +kernel

private theorem box27686_8_gram960_run : box27686_8_gram959_left.bind (run row27686Orientation.signs 21 0x84a09840807387a1a051705195415031819350739143547153714031984043a7807387a175a1a471a371) = box27686_8_gram960_run0 :=
  box27686_8_gram960_run0_eq

private def box27686_8_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram960_run0 0 0 3 7 (90982787705241) false).map Grid.toRows)
private def box27686_8_gram960_left : Option (Grid 12) := box27686_8_gram960_leftRows.map Grid.ofRows
private theorem box27686_8_gram960_left_eq : splitChild? row27686Orientation.signs box27686_8_gram960_run0 0 0 3 7 (90982787705241) false = box27686_8_gram960_left := by decide +kernel

private def box27686_8_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram960_run0 0 0 3 7 (90982787705241) true).map Grid.toRows)
private def box27686_8_gram960_right : Option (Grid 12) := box27686_8_gram960_rightRows.map Grid.ofRows
private theorem box27686_8_gram960_right_eq : splitChild? row27686Orientation.signs box27686_8_gram960_run0 0 0 3 7 (90982787705241) true = box27686_8_gram960_right := by decide +kernel

private def box27686_8_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram960_left.bind (run row27686Orientation.signs 32 0x218661758273618287a1867182618621762186b996b821a786a561a581938573a27382732173a653914376929672635287a192a032a0a9409840632043a732a784938193a9839783a2735273a0738073975395439143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_8_gram961_run0 : Option (Grid 12) := box27686_8_gram961_run0Rows.map Grid.ofRows
private theorem box27686_8_gram961_run0_eq : (box27686_8_gram960_left.bind (run row27686Orientation.signs 32 0x218661758273618287a1867182618621762186b996b821a786a561a581938573a27382732173a653914376929672635287a192a032a0a9409840632043a732a784938193a9839783a2735273a0738073975395439143a0726072a3715371437170313270)) = box27686_8_gram961_run0 := by decide +kernel

private def box27686_8_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram961_run0.bind (run row27686Orientation.signs 18 0x218661758273618287a1867182618621762186b996b821a786a561a581938573a2738273))).map Grid.toRows)
private def box27686_8_gram961_run32 : Option (Grid 12) := box27686_8_gram961_run32Rows.map Grid.ofRows
private theorem box27686_8_gram961_run32_eq : (box27686_8_gram961_run0.bind (run row27686Orientation.signs 18 0x218661758273618287a1867182618621762186b996b821a786a561a581938573a2738273)) = box27686_8_gram961_run32 := by decide +kernel

private theorem box27686_8_gram961_run : box27686_8_gram960_left.bind (run row27686Orientation.signs 50 0x218661758273618287a1867182618621762186b996b821a786a561a581938573a27382732173a653914376929672635287a192a032a0a9409840632043a732a784938193a9839783a2735273a0738073975395439143a0726072a3715371437170313270) = box27686_8_gram961_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x218661758273618287a1867182618621762186b996b821a786a561a581938573a27382732173a653914376929672635287a192a032a0a9409840632043a732a784938193a9839783a2735273a0738073975395439143a0726072a3715371437170313270 box27686_8_gram961_run0_eq (box27686_8_gram961_run32_eq)

def box27686_8_gram961 : Tree 12 := .close 50 0x218661758273618287a1867182618621762186b996b821a786a561a581938573a27382732173a653914376929672635287a192a032a0a9409840632043a732a784938193a9839783a2735273a0738073975395439143a0726072a3715371437170313270
private theorem box27686_8_gram961_checked : box27686_8_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram960_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram961_run (by decide +kernel)

private def box27686_8_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram960_right.bind (run row27686Orientation.signs 31 0x98b6967586759783857387a1762198402130861061a584938193a65391437692635284a092a032a0a940632043a732a721a79783a2735273a0736072a371))).map Grid.toRows)
private def box27686_8_gram962_run0 : Option (Grid 12) := box27686_8_gram962_run0Rows.map Grid.ofRows
private theorem box27686_8_gram962_run0_eq : (box27686_8_gram960_right.bind (run row27686Orientation.signs 31 0x98b6967586759783857387a1762198402130861061a584938193a65391437692635284a092a032a0a940632043a732a721a79783a2735273a0736072a371)) = box27686_8_gram962_run0 := by decide +kernel

private theorem box27686_8_gram962_run : box27686_8_gram960_right.bind (run row27686Orientation.signs 31 0x98b6967586759783857387a1762198402130861061a584938193a65391437692635284a092a032a0a940632043a732a721a79783a2735273a0736072a371) = box27686_8_gram962_run0 :=
  box27686_8_gram962_run0_eq

def box27686_8_gram962 : Tree 12 := .close 31 0x98b6967586759783857387a1762198402130861061a584938193a65391437692635284a092a032a0a940632043a732a721a79783a2735273a0736072a371
private theorem box27686_8_gram962_checked : box27686_8_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram960_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram962_run (by decide +kernel)

def box27686_8_gram960 : Tree 12 := .split 21 0x84a09840807387a1a051705195415031819350739143547153714031984043a7807387a175a1a471a371 3 7 (90982787705241) box27686_8_gram961 box27686_8_gram962
private theorem box27686_8_gram960_checked : box27686_8_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram959_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram960_run box27686_8_gram960_left_eq box27686_8_gram960_right_eq box27686_8_gram961_checked box27686_8_gram962_checked

private def box27686_8_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram959_right.bind (run row27686Orientation.signs 28 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a776a261525371a2715271213032a721a7a27375a1a371))).map Grid.toRows)
private def box27686_8_gram963_run0 : Option (Grid 12) := box27686_8_gram963_run0Rows.map Grid.ofRows
private theorem box27686_8_gram963_run0_eq : (box27686_8_gram959_right.bind (run row27686Orientation.signs 28 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a776a261525371a2715271213032a721a7a27375a1a371)) = box27686_8_gram963_run0 := by decide +kernel

private theorem box27686_8_gram963_run : box27686_8_gram959_right.bind (run row27686Orientation.signs 28 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a776a261525371a2715271213032a721a7a27375a1a371) = box27686_8_gram963_run0 :=
  box27686_8_gram963_run0_eq

def box27686_8_gram963 : Tree 12 := .close 28 0x21868675617587a385a382a3a2738273a37286718571a2717621a3212130321021a776a261525371a2715271213032a721a7a27375a1a371
private theorem box27686_8_gram963_checked : box27686_8_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram959_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram963_run (by decide +kernel)

def box27686_8_gram959 : Tree 12 := .split 11 0x84a04031327084a787a380a3a073a072a37143717031 1 10 (123399230123297) box27686_8_gram960 box27686_8_gram963
private theorem box27686_8_gram959_checked : box27686_8_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram958_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram959_run box27686_8_gram959_left_eq box27686_8_gram959_right_eq box27686_8_gram960_checked box27686_8_gram963_checked

private def box27686_8_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram958_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321043a732a7a97487a3a2732173a0739753a072607287a175a15471a371437176517031))).map Grid.toRows)
private def box27686_8_gram964_run0 : Option (Grid 12) := box27686_8_gram964_run0Rows.map Grid.ofRows
private theorem box27686_8_gram964_run0_eq : (box27686_8_gram958_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321043a732a7a97487a3a2732173a0739753a072607287a175a15471a371437176517031)) = box27686_8_gram964_run0 := by decide +kernel

private def box27686_8_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram964_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a37295418541))).map Grid.toRows)
private def box27686_8_gram964_run32 : Option (Grid 12) := box27686_8_gram964_run32Rows.map Grid.ofRows
private theorem box27686_8_gram964_run32_eq : (box27686_8_gram964_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a37295418541)) = box27686_8_gram964_run32 := by decide +kernel

private def box27686_8_gram964_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram964_run32.bind (run row27686Orientation.signs 23 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a273))).map Grid.toRows)
private def box27686_8_gram964_run64 : Option (Grid 12) := box27686_8_gram964_run64Rows.map Grid.ofRows
private theorem box27686_8_gram964_run64_eq : (box27686_8_gram964_run32.bind (run row27686Orientation.signs 23 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a273)) = box27686_8_gram964_run64 := by decide +kernel

private theorem box27686_8_gram964_run : box27686_8_gram958_right.bind (run row27686Orientation.signs 87 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321043a732a7a97487a3a2732173a0739753a072607287a175a15471a371437176517031) = box27686_8_gram964_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321043a732a7a97487a3a2732173a0739753a072607287a175a15471a371437176517031 box27686_8_gram964_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a37295418541 box27686_8_gram964_run32_eq (box27686_8_gram964_run64_eq))

def box27686_8_gram964 : Tree 12 := .close 87 0x409884a798b6967587a380a3a073a382a37287328671826176212130321096b821a78675617587a382a38573a2738173a3728621762198a0a9402130321021a761a587a382a3a273a0738073a6537653a372a072635221306320321021a787a3a273827352739753a3729541854132a097402130321021a7a2739143a07284715371a271403132a02130321043a732a7a97487a3a2732173a0739753a072607287a175a15471a371437176517031
private theorem box27686_8_gram964_checked : box27686_8_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram958_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram964_run (by decide +kernel)

def box27686_8_gram958 : Tree 12 := .split 6 0x3270923043a7a273a3717031 1 7 (-29626527727398) box27686_8_gram959 box27686_8_gram964
private theorem box27686_8_gram958_checked : box27686_8_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram957_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram958_run box27686_8_gram958_left_eq box27686_8_gram958_right_eq box27686_8_gram959_checked box27686_8_gram964_checked

private def box27686_8_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram957_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031))).map Grid.toRows)
private def box27686_8_gram965_run0 : Option (Grid 12) := box27686_8_gram965_run0Rows.map Grid.ofRows
private theorem box27686_8_gram965_run0_eq : (box27686_8_gram957_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031)) = box27686_8_gram965_run0 := by decide +kernel

private theorem box27686_8_gram965_run : box27686_8_gram957_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031) = box27686_8_gram965_run0 :=
  box27686_8_gram965_run0_eq

private def box27686_8_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram965_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram965_left : Option (Grid 12) := box27686_8_gram965_leftRows.map Grid.ofRows
private theorem box27686_8_gram965_left_eq : splitChild? row27686Orientation.signs box27686_8_gram965_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram965_left := by decide +kernel

private def box27686_8_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram965_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram965_right : Option (Grid 12) := box27686_8_gram965_rightRows.map Grid.ofRows
private theorem box27686_8_gram965_right_eq : splitChild? row27686Orientation.signs box27686_8_gram965_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram965_right := by decide +kernel

private def box27686_8_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram965_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b6967597838073647286716471762161a587a3a3729571a2714231a6216021984021306120321021a784939753a271954198a084a0a940213021a78073765354715371a271403132702130632084a732a787a3a0739143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram966_run0 : Option (Grid 12) := box27686_8_gram966_run0Rows.map Grid.ofRows
private theorem box27686_8_gram966_run0_eq : (box27686_8_gram965_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b6967597838073647286716471762161a587a3a3729571a2714231a6216021984021306120321021a784939753a271954198a084a0a940213021a78073765354715371a271403132702130632084a732a787a3a0739143a072607275a1a471a37143717031)) = box27686_8_gram966_run0 := by decide +kernel

private def box27686_8_gram966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram966_run0.bind (run row27686Orientation.signs 23 0x6490648086b996b898b6967597838073647286716471762161a587a3a3729571a2714231a6216021984021306120))).map Grid.toRows)
private def box27686_8_gram966_run32 : Option (Grid 12) := box27686_8_gram966_run32Rows.map Grid.ofRows
private theorem box27686_8_gram966_run32_eq : (box27686_8_gram966_run0.bind (run row27686Orientation.signs 23 0x6490648086b996b898b6967597838073647286716471762161a587a3a3729571a2714231a6216021984021306120)) = box27686_8_gram966_run32 := by decide +kernel

private theorem box27686_8_gram966_run : box27686_8_gram965_left.bind (run row27686Orientation.signs 55 0x6490648086b996b898b6967597838073647286716471762161a587a3a3729571a2714231a6216021984021306120321021a784939753a271954198a084a0a940213021a78073765354715371a271403132702130632084a732a787a3a0739143a072607275a1a471a37143717031) = box27686_8_gram966_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x6490648086b996b898b6967597838073647286716471762161a587a3a3729571a2714231a6216021984021306120321021a784939753a271954198a084a0a940213021a78073765354715371a271403132702130632084a732a787a3a0739143a072607275a1a471a37143717031 box27686_8_gram966_run0_eq (box27686_8_gram966_run32_eq)

def box27686_8_gram966 : Tree 12 := .close 55 0x6490648086b996b898b6967597838073647286716471762161a587a3a3729571a2714231a6216021984021306120321021a784939753a271954198a084a0a940213021a78073765354715371a271403132702130632084a732a787a3a0739143a072607275a1a471a37143717031
private theorem box27686_8_gram966_checked : box27686_8_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram965_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram966_run (by decide +kernel)

private def box27686_8_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram965_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271))).map Grid.toRows)
private def box27686_8_gram967_run0 : Option (Grid 12) := box27686_8_gram967_run0Rows.map Grid.ofRows
private theorem box27686_8_gram967_run0_eq : (box27686_8_gram965_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271)) = box27686_8_gram967_run0 := by decide +kernel

private theorem box27686_8_gram967_run : box27686_8_gram965_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271) = box27686_8_gram967_run0 :=
  box27686_8_gram967_run0_eq

def box27686_8_gram967 : Tree 12 := .close 8 0x312021a7a271213032a721a7a371a271
private theorem box27686_8_gram967_checked : box27686_8_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram965_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram967_run (by decide +kernel)

def box27686_8_gram965 : Tree 12 := .split 7 0x3270213043a732a7a273a3717031 1 7 (-29626527727398) box27686_8_gram966 box27686_8_gram967
private theorem box27686_8_gram965_checked : box27686_8_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram957_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram965_run box27686_8_gram965_left_eq box27686_8_gram965_right_eq box27686_8_gram966_checked box27686_8_gram967_checked

def box27686_8_gram957 : Tree 12 := .split 2 0x54a1a471 3 7 (97007395969161) box27686_8_gram958 box27686_8_gram965
private theorem box27686_8_gram957_checked : box27686_8_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram956_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram957_run box27686_8_gram957_left_eq box27686_8_gram957_right_eq box27686_8_gram958_checked box27686_8_gram965_checked

private def box27686_8_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram956_right.bind (run row27686Orientation.signs 26 0x312032a721a7a273a372a321321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_8_gram968_run0 : Option (Grid 12) := box27686_8_gram968_run0Rows.map Grid.ofRows
private theorem box27686_8_gram968_run0_eq : (box27686_8_gram956_right.bind (run row27686Orientation.signs 26 0x312032a721a7a273a372a321321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371)) = box27686_8_gram968_run0 := by decide +kernel

private theorem box27686_8_gram968_run : box27686_8_gram956_right.bind (run row27686Orientation.signs 26 0x312032a721a7a273a372a321321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371) = box27686_8_gram968_run0 :=
  box27686_8_gram968_run0_eq

def box27686_8_gram968 : Tree 12 := .close 26 0x312032a721a7a273a372a321321021a7a273a3722130321021a7a273a372321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_8_gram968_checked : box27686_8_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram956_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram968_run (by decide +kernel)

def box27686_8_gram956 : Tree 12 := .split 2 0x32707031 1 10 (135120817922785) box27686_8_gram957 box27686_8_gram968
theorem box27686_8_gram956_checked : box27686_8_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram934_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram956_run box27686_8_gram956_left_eq box27686_8_gram956_right_eq box27686_8_gram957_checked box27686_8_gram968_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
