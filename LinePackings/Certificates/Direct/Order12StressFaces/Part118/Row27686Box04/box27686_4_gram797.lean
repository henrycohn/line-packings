module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram775_right.bind (run row27686Orientation.signs 6 0x213032102173213032102173))).map Grid.toRows)
private def box27686_4_gram797_run0 : Option (Grid 12) := box27686_4_gram797_run0Rows.map Grid.ofRows
private theorem box27686_4_gram797_run0_eq : (box27686_4_gram775_right.bind (run row27686Orientation.signs 6 0x213032102173213032102173)) = box27686_4_gram797_run0 := by decide +kernel

private theorem box27686_4_gram797_run : box27686_4_gram775_right.bind (run row27686Orientation.signs 6 0x213032102173213032102173) = box27686_4_gram797_run0 :=
  box27686_4_gram797_run0_eq

private def box27686_4_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram797_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram797_left : Option (Grid 12) := box27686_4_gram797_leftRows.map Grid.ofRows
private theorem box27686_4_gram797_left_eq : splitChild? row27686Orientation.signs box27686_4_gram797_run0 0 0 1 10 (133852244287610) false = box27686_4_gram797_left := by decide +kernel

private def box27686_4_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram797_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram797_right : Option (Grid 12) := box27686_4_gram797_rightRows.map Grid.ofRows
private theorem box27686_4_gram797_right_eq : splitChild? row27686Orientation.signs box27686_4_gram797_run0 0 0 1 10 (133852244287610) true = box27686_4_gram797_right := by decide +kernel

private def box27686_4_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram797_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_4_gram798_run0 : Option (Grid 12) := box27686_4_gram798_run0Rows.map Grid.ofRows
private theorem box27686_4_gram798_run0_eq : (box27686_4_gram797_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_4_gram798_run0 := by decide +kernel

private theorem box27686_4_gram798_run : box27686_4_gram797_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_4_gram798_run0 :=
  box27686_4_gram798_run0_eq

private def box27686_4_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram798_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram798_left : Option (Grid 12) := box27686_4_gram798_leftRows.map Grid.ofRows
private theorem box27686_4_gram798_left_eq : splitChild? row27686Orientation.signs box27686_4_gram798_run0 0 0 3 7 (71572960896630) false = box27686_4_gram798_left := by decide +kernel

private def box27686_4_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram798_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram798_right : Option (Grid 12) := box27686_4_gram798_rightRows.map Grid.ofRows
private theorem box27686_4_gram798_right_eq : splitChild? row27686Orientation.signs box27686_4_gram798_run0 0 0 3 7 (71572960896630) true = box27686_4_gram798_right := by decide +kernel

private def box27686_4_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram798_left.bind (run row27686Orientation.signs 32 0x61a5a67161a5a67176212130321061a5a671762161a5a62161a576536352a62121303210a2735273615221306320321043a787a3527321736072a37153717031))).map Grid.toRows)
private def box27686_4_gram799_run0 : Option (Grid 12) := box27686_4_gram799_run0Rows.map Grid.ofRows
private theorem box27686_4_gram799_run0_eq : (box27686_4_gram798_left.bind (run row27686Orientation.signs 32 0x61a5a67161a5a67176212130321061a5a671762161a5a62161a576536352a62121303210a2735273615221306320321043a787a3527321736072a37153717031)) = box27686_4_gram799_run0 := by decide +kernel

private theorem box27686_4_gram799_run : box27686_4_gram798_left.bind (run row27686Orientation.signs 32 0x61a5a67161a5a67176212130321061a5a671762161a5a62161a576536352a62121303210a2735273615221306320321043a787a3527321736072a37153717031) = box27686_4_gram799_run0 :=
  box27686_4_gram799_run0_eq

private def box27686_4_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram799_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram799_left : Option (Grid 12) := box27686_4_gram799_leftRows.map Grid.ofRows
private theorem box27686_4_gram799_left_eq : splitChild? row27686Orientation.signs box27686_4_gram799_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram799_left := by decide +kernel

private def box27686_4_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram799_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram799_right : Option (Grid 12) := box27686_4_gram799_rightRows.map Grid.ofRows
private theorem box27686_4_gram799_right_eq : splitChild? row27686Orientation.signs box27686_4_gram799_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram799_right := by decide +kernel

private def box27686_4_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram799_left.bind (run row27686Orientation.signs 14 0x63b996b8b39898b698719671867163719731617587a39143a3714371))).map Grid.toRows)
private def box27686_4_gram800_run0 : Option (Grid 12) := box27686_4_gram800_run0Rows.map Grid.ofRows
private theorem box27686_4_gram800_run0_eq : (box27686_4_gram799_left.bind (run row27686Orientation.signs 14 0x63b996b8b39898b698719671867163719731617587a39143a3714371)) = box27686_4_gram800_run0 := by decide +kernel

private theorem box27686_4_gram800_run : box27686_4_gram799_left.bind (run row27686Orientation.signs 14 0x63b996b8b39898b698719671867163719731617587a39143a3714371) = box27686_4_gram800_run0 :=
  box27686_4_gram800_run0_eq

def box27686_4_gram800 : Tree 12 := .close 14 0x63b996b8b39898b698719671867163719731617587a39143a3714371
private theorem box27686_4_gram800_checked : box27686_4_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram799_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram800_run (by decide +kernel)

private def box27686_4_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram799_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a596756375957485a375a397539543a382a372a6719671857153718271876182619541973176212130321043a782a7617587a3a2732173914375a186715471a371437187617621))).map Grid.toRows)
private def box27686_4_gram801_run0 : Option (Grid 12) := box27686_4_gram801_run0Rows.map Grid.ofRows
private theorem box27686_4_gram801_run0_eq : (box27686_4_gram799_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a596756375957485a375a397539543a382a372a6719671857153718271876182619541973176212130321043a782a7617587a3a2732173914375a186715471a371437187617621)) = box27686_4_gram801_run0 := by decide +kernel

private def box27686_4_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram801_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b686a5967563759574))).map Grid.toRows)
private def box27686_4_gram801_run32 : Option (Grid 12) := box27686_4_gram801_run32Rows.map Grid.ofRows
private theorem box27686_4_gram801_run32_eq : (box27686_4_gram801_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b686a5967563759574)) = box27686_4_gram801_run32 := by decide +kernel

private theorem box27686_4_gram801_run : box27686_4_gram799_right.bind (run row27686Orientation.signs 39 0x63b8b39898b686a596756375957485a375a397539543a382a372a6719671857153718271876182619541973176212130321043a782a7617587a3a2732173914375a186715471a371437187617621) = box27686_4_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b686a596756375957485a375a397539543a382a372a6719671857153718271876182619541973176212130321043a782a7617587a3a2732173914375a186715471a371437187617621 box27686_4_gram801_run0_eq (box27686_4_gram801_run32_eq)

def box27686_4_gram801 : Tree 12 := .close 39 0x63b8b39898b686a596756375957485a375a397539543a382a372a6719671857153718271876182619541973176212130321043a782a7617587a3a2732173914375a186715471a371437187617621
private theorem box27686_4_gram801_checked : box27686_4_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram799_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram801_run (by decide +kernel)

def box27686_4_gram799 : Tree 12 := .split 32 0x61a5a67161a5a67176212130321061a5a671762161a5a62161a576536352a62121303210a2735273615221306320321043a787a3527321736072a37153717031 1 7 (-27563401360259) box27686_4_gram800 box27686_4_gram801
private theorem box27686_4_gram799_checked : box27686_4_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram799_run box27686_4_gram799_left_eq box27686_4_gram799_right_eq box27686_4_gram800_checked box27686_4_gram801_checked

private def box27686_4_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram798_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371))).map Grid.toRows)
private def box27686_4_gram802_run0 : Option (Grid 12) := box27686_4_gram802_run0Rows.map Grid.ofRows
private theorem box27686_4_gram802_run0_eq : (box27686_4_gram798_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371)) = box27686_4_gram802_run0 := by decide +kernel

private theorem box27686_4_gram802_run : box27686_4_gram798_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371) = box27686_4_gram802_run0 :=
  box27686_4_gram802_run0_eq

private def box27686_4_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram802_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram802_left : Option (Grid 12) := box27686_4_gram802_leftRows.map Grid.ofRows
private theorem box27686_4_gram802_left_eq : splitChild? row27686Orientation.signs box27686_4_gram802_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram802_left := by decide +kernel

private def box27686_4_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram802_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram802_right : Option (Grid 12) := box27686_4_gram802_rightRows.map Grid.ofRows
private theorem box27686_4_gram802_right_eq : splitChild? row27686Orientation.signs box27686_4_gram802_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram802_right := by decide +kernel

private def box27686_4_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram802_left.bind (run row27686Orientation.signs 20 0x8193984084a08073a07232a08493a27398719731403187a3a0739143a072a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram803_run0 : Option (Grid 12) := box27686_4_gram803_run0Rows.map Grid.ofRows
private theorem box27686_4_gram803_run0_eq : (box27686_4_gram802_left.bind (run row27686Orientation.signs 20 0x8193984084a08073a07232a08493a27398719731403187a3a0739143a072a471a371537143717031)) = box27686_4_gram803_run0 := by decide +kernel

private theorem box27686_4_gram803_run : box27686_4_gram802_left.bind (run row27686Orientation.signs 20 0x8193984084a08073a07232a08493a27398719731403187a3a0739143a072a471a371537143717031) = box27686_4_gram803_run0 :=
  box27686_4_gram803_run0_eq

private def box27686_4_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram803_run0 0 0 1 10 (122042372851237) false).map Grid.toRows)
private def box27686_4_gram803_left : Option (Grid 12) := box27686_4_gram803_leftRows.map Grid.ofRows
private theorem box27686_4_gram803_left_eq : splitChild? row27686Orientation.signs box27686_4_gram803_run0 0 0 1 10 (122042372851237) false = box27686_4_gram803_left := by decide +kernel

private def box27686_4_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram803_run0 0 0 1 10 (122042372851237) true).map Grid.toRows)
private def box27686_4_gram803_right : Option (Grid 12) := box27686_4_gram803_rightRows.map Grid.ofRows
private theorem box27686_4_gram803_right_eq : splitChild? row27686Orientation.signs box27686_4_gram803_run0 0 0 1 10 (122042372851237) true = box27686_4_gram803_right := by decide +kernel

private def box27686_4_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram803_left.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073975387a1967186719571857184719541762196b886a561a598a38193978385732173a65376539143635287a184a1857154715371403198a032a0a940632084a743a7a983a27352738173a0738073607287a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram804_run0 : Option (Grid 12) := box27686_4_gram804_run0Rows.map Grid.ofRows
private theorem box27686_4_gram804_run0_eq : (box27686_4_gram803_left.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073975387a1967186719571857184719541762196b886a561a598a38193978385732173a65376539143635287a184a1857154715371403198a032a0a940632084a743a7a983a27352738173a0738073607287a175a1a471a371)) = box27686_4_gram804_run0 := by decide +kernel

private def box27686_4_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram804_run0.bind (run row27686Orientation.signs 19 0x409898b696758675978385738073975387a1967186719571857184719541762196b886a561a5))).map Grid.toRows)
private def box27686_4_gram804_run32 : Option (Grid 12) := box27686_4_gram804_run32Rows.map Grid.ofRows
private theorem box27686_4_gram804_run32_eq : (box27686_4_gram804_run0.bind (run row27686Orientation.signs 19 0x409898b696758675978385738073975387a1967186719571857184719541762196b886a561a5)) = box27686_4_gram804_run32 := by decide +kernel

private theorem box27686_4_gram804_run : box27686_4_gram803_left.bind (run row27686Orientation.signs 51 0x409898b696758675978385738073975387a1967186719571857184719541762196b886a561a598a38193978385732173a65376539143635287a184a1857154715371403198a032a0a940632084a743a7a983a27352738173a0738073607287a175a1a471a371) = box27686_4_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409898b696758675978385738073975387a1967186719571857184719541762196b886a561a598a38193978385732173a65376539143635287a184a1857154715371403198a032a0a940632084a743a7a983a27352738173a0738073607287a175a1a471a371 box27686_4_gram804_run0_eq (box27686_4_gram804_run32_eq)

def box27686_4_gram804 : Tree 12 := .close 51 0x409898b696758675978385738073975387a1967186719571857184719541762196b886a561a598a38193978385732173a65376539143635287a184a1857154715371403198a032a0a940632084a743a7a983a27352738173a0738073607287a175a1a471a371
private theorem box27686_4_gram804_checked : box27686_4_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram804_run (by decide +kernel)

private def box27686_4_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram803_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671867195717621984021a761a58173217380739753a65376539543635254715371954132a0632087a3a2735273607287a175a1a371))).map Grid.toRows)
private def box27686_4_gram805_run0 : Option (Grid 12) := box27686_4_gram805_run0Rows.map Grid.ofRows
private theorem box27686_4_gram805_run0_eq : (box27686_4_gram803_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671867195717621984021a761a58173217380739753a65376539543635254715371954132a0632087a3a2735273607287a175a1a371)) = box27686_4_gram805_run0 := by decide +kernel

private def box27686_4_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram805_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_4_gram805_run32 : Option (Grid 12) := box27686_4_gram805_run32Rows.map Grid.ofRows
private theorem box27686_4_gram805_run32_eq : (box27686_4_gram805_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_4_gram805_run32 := by decide +kernel

private theorem box27686_4_gram805_run : box27686_4_gram803_right.bind (run row27686Orientation.signs 33 0x63b996b8b39898b6967563759671867195717621984021a761a58173217380739753a65376539543635254715371954132a0632087a3a2735273607287a175a1a371) = box27686_4_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b6967563759671867195717621984021a761a58173217380739753a65376539543635254715371954132a0632087a3a2735273607287a175a1a371 box27686_4_gram805_run0_eq (box27686_4_gram805_run32_eq)

def box27686_4_gram805 : Tree 12 := .close 33 0x63b996b8b39898b6967563759671867195717621984021a761a58173217380739753a65376539543635254715371954132a0632087a3a2735273607287a175a1a371
private theorem box27686_4_gram805_checked : box27686_4_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram805_run (by decide +kernel)

def box27686_4_gram803 : Tree 12 := .split 20 0x8193984084a08073a07232a08493a27398719731403187a3a0739143a072a471a371537143717031 1 10 (122042372851237) box27686_4_gram804 box27686_4_gram805
private theorem box27686_4_gram803_checked : box27686_4_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram802_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram803_run box27686_4_gram803_left_eq box27686_4_gram803_right_eq box27686_4_gram804_checked box27686_4_gram805_checked

private def box27686_4_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram802_right.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b69675617575a382a3a2738173a382a37287329671867182618621762198a0a9403210617587a3a2738173a07380739753a3729541973176212130321061a5a974a27382739753a65376539143a0726352403121306320321043a787a3a27352732173607287a175a15471a371537143717031))).map Grid.toRows)
private def box27686_4_gram806_run0 : Option (Grid 12) := box27686_4_gram806_run0Rows.map Grid.ofRows
private theorem box27686_4_gram806_run0_eq : (box27686_4_gram802_right.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b69675617575a382a3a2738173a382a37287329671867182618621762198a0a9403210617587a3a2738173a07380739753a3729541973176212130321061a5a974a27382739753a65376539143a0726352403121306320321043a787a3a27352732173607287a175a15471a371537143717031)) = box27686_4_gram806_run0 := by decide +kernel

private def box27686_4_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram806_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b69675617575a382a3a2738173a382a37287329671867182618621762198a0a9403210617587a3a2738173a07380739753a372))).map Grid.toRows)
private def box27686_4_gram806_run32 : Option (Grid 12) := box27686_4_gram806_run32Rows.map Grid.ofRows
private theorem box27686_4_gram806_run32_eq : (box27686_4_gram806_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b69675617575a382a3a2738173a382a37287329671867182618621762198a0a9403210617587a3a2738173a07380739753a372)) = box27686_4_gram806_run32 := by decide +kernel

private theorem box27686_4_gram806_run : box27686_4_gram802_right.bind (run row27686Orientation.signs 64 0x8621213086b996b832a721a798b69675617575a382a3a2738173a382a37287329671867182618621762198a0a9403210617587a3a2738173a07380739753a3729541973176212130321061a5a974a27382739753a65376539143a0726352403121306320321043a787a3a27352732173607287a175a15471a371537143717031) = box27686_4_gram806_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x8621213086b996b832a721a798b69675617575a382a3a2738173a382a37287329671867182618621762198a0a9403210617587a3a2738173a07380739753a3729541973176212130321061a5a974a27382739753a65376539143a0726352403121306320321043a787a3a27352732173607287a175a15471a371537143717031 box27686_4_gram806_run0_eq (box27686_4_gram806_run32_eq)

def box27686_4_gram806 : Tree 12 := .close 64 0x8621213086b996b832a721a798b69675617575a382a3a2738173a382a37287329671867182618621762198a0a9403210617587a3a2738173a07380739753a3729541973176212130321061a5a974a27382739753a65376539143a0726352403121306320321043a787a3a27352732173607287a175a15471a371537143717031
private theorem box27686_4_gram806_checked : box27686_4_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram802_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram806_run (by decide +kernel)

def box27686_4_gram802 : Tree 12 := .split 5 0x2130321043a72173a371 1 7 (-27563401360259) box27686_4_gram803 box27686_4_gram806
private theorem box27686_4_gram802_checked : box27686_4_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram798_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram802_run box27686_4_gram802_left_eq box27686_4_gram802_right_eq box27686_4_gram803_checked box27686_4_gram806_checked

def box27686_4_gram798 : Tree 12 := .split 3 0x75a154a1a471 3 7 (71572960896630) box27686_4_gram799 box27686_4_gram802
private theorem box27686_4_gram798_checked : box27686_4_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram797_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram798_run box27686_4_gram798_left_eq box27686_4_gram798_right_eq box27686_4_gram799_checked box27686_4_gram802_checked

private def box27686_4_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram797_right.bind (run row27686Orientation.signs 32 0x21a7a273a372213032102130321021a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321082a721a7a974a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_4_gram807_run0 : Option (Grid 12) := box27686_4_gram807_run0Rows.map Grid.ofRows
private theorem box27686_4_gram807_run0_eq : (box27686_4_gram797_right.bind (run row27686Orientation.signs 32 0x21a7a273a372213032102130321021a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321082a721a7a974a27387a175a154a1a471a371)) = box27686_4_gram807_run0 := by decide +kernel

private def box27686_4_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram807_run0.bind (run row27686Orientation.signs 5 0x21a7a273a37221303210))).map Grid.toRows)
private def box27686_4_gram807_run32 : Option (Grid 12) := box27686_4_gram807_run32Rows.map Grid.ofRows
private theorem box27686_4_gram807_run32_eq : (box27686_4_gram807_run0.bind (run row27686Orientation.signs 5 0x21a7a273a37221303210)) = box27686_4_gram807_run32 := by decide +kernel

private theorem box27686_4_gram807_run : box27686_4_gram797_right.bind (run row27686Orientation.signs 37 0x21a7a273a372213032102130321021a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321082a721a7a974a27387a175a154a1a471a371) = box27686_4_gram807_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21a7a273a372213032102130321021a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321082a721a7a974a27387a175a154a1a471a371 box27686_4_gram807_run0_eq (box27686_4_gram807_run32_eq)

private def box27686_4_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram807_run32 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram807_left : Option (Grid 12) := box27686_4_gram807_leftRows.map Grid.ofRows
private theorem box27686_4_gram807_left_eq : splitChild? row27686Orientation.signs box27686_4_gram807_run32 0 0 3 7 (71572960896630) false = box27686_4_gram807_left := by decide +kernel

private def box27686_4_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram807_run32 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram807_right : Option (Grid 12) := box27686_4_gram807_rightRows.map Grid.ofRows
private theorem box27686_4_gram807_right_eq : splitChild? row27686Orientation.signs box27686_4_gram807_run32 0 0 3 7 (71572960896630) true = box27686_4_gram807_right := by decide +kernel

private def box27686_4_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram807_left.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a6218621984095402130321084a743a721a761a5957487a382a380a3a273827381738073a372a03150314031a62197402130321043a721a761a587a3a273a372a072a3715371703121303210))).map Grid.toRows)
private def box27686_4_gram808_run0 : Option (Grid 12) := box27686_4_gram808_run0Rows.map Grid.ofRows
private theorem box27686_4_gram808_run0_eq : (box27686_4_gram807_left.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a6218621984095402130321084a743a721a761a5957487a382a380a3a273827381738073a372a03150314031a62197402130321043a721a761a587a3a273a372a072a3715371703121303210)) = box27686_4_gram808_run0 := by decide +kernel

private def box27686_4_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram808_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a62186219840954021303210))).map Grid.toRows)
private def box27686_4_gram808_run32 : Option (Grid 12) := box27686_4_gram808_run32Rows.map Grid.ofRows
private theorem box27686_4_gram808_run32_eq : (box27686_4_gram808_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a62186219840954021303210)) = box27686_4_gram808_run32 := by decide +kernel

private def box27686_4_gram808_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram808_run32.bind (run row27686Orientation.signs 20 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a372873270329671))).map Grid.toRows)
private def box27686_4_gram808_run64 : Option (Grid 12) := box27686_4_gram808_run64Rows.map Grid.ofRows
private theorem box27686_4_gram808_run64_eq : (box27686_4_gram808_run32.bind (run row27686Orientation.signs 20 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a372873270329671)) = box27686_4_gram808_run64 := by decide +kernel

private theorem box27686_4_gram808_run : box27686_4_gram807_left.bind (run row27686Orientation.signs 84 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a6218621984095402130321084a743a721a761a5957487a382a380a3a273827381738073a372a03150314031a62197402130321043a721a761a587a3a273a372a072a3715371703121303210) = box27686_4_gram808_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a6218621984095402130321084a743a721a761a5957487a382a380a3a273827381738073a372a03150314031a62197402130321043a721a761a587a3a273a372a072a3715371703121303210 box27686_4_gram808_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a62186219840954021303210 box27686_4_gram808_run32_eq (box27686_4_gram808_run64_eq))

def box27686_4_gram808 : Tree 12 := .close 84 0x409884a798b6967587a395a375a390a380a3a9839783a0739753954387a2a382a37287327032967186715371826140317621a94098402130321096b884a743a721a761a587a375a382a380a3a273817397539143a37287a1a0314031a6218621984095402130321084a743a721a761a5957487a382a380a3a273827381738073a372a03150314031a62197402130321043a721a761a587a3a273a372a072a3715371703121303210
private theorem box27686_4_gram808_checked : box27686_4_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram808_run (by decide +kernel)

private def box27686_4_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram807_right.bind (run row27686Orientation.signs 10 0x312032a7a3212130321032a721a7a273a372a371))).map Grid.toRows)
private def box27686_4_gram809_run0 : Option (Grid 12) := box27686_4_gram809_run0Rows.map Grid.ofRows
private theorem box27686_4_gram809_run0_eq : (box27686_4_gram807_right.bind (run row27686Orientation.signs 10 0x312032a7a3212130321032a721a7a273a372a371)) = box27686_4_gram809_run0 := by decide +kernel

private theorem box27686_4_gram809_run : box27686_4_gram807_right.bind (run row27686Orientation.signs 10 0x312032a7a3212130321032a721a7a273a372a371) = box27686_4_gram809_run0 :=
  box27686_4_gram809_run0_eq

def box27686_4_gram809 : Tree 12 := .close 10 0x312032a7a3212130321032a721a7a273a372a371
private theorem box27686_4_gram809_checked : box27686_4_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram809_run (by decide +kernel)

def box27686_4_gram807 : Tree 12 := .split 37 0x21a7a273a372213032102130321021a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321082a721a7a974a27387a175a154a1a471a371 3 7 (71572960896630) box27686_4_gram808 box27686_4_gram809
private theorem box27686_4_gram807_checked : box27686_4_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram797_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram807_run box27686_4_gram807_left_eq box27686_4_gram807_right_eq box27686_4_gram808_checked box27686_4_gram809_checked

def box27686_4_gram797 : Tree 12 := .split 6 0x213032102173213032102173 1 10 (133852244287610) box27686_4_gram798 box27686_4_gram807
theorem box27686_4_gram797_checked : box27686_4_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram797_run box27686_4_gram797_left_eq box27686_4_gram797_right_eq box27686_4_gram798_checked box27686_4_gram807_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
