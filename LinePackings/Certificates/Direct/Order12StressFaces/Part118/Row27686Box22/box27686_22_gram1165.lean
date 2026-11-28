module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1149_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
private def box27686_22_gram1165_run0 : Option (Grid 12) := box27686_22_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1165_run0_eq : (box27686_22_gram1149_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_22_gram1165_run0 := by decide +kernel

private theorem box27686_22_gram1165_run : box27686_22_gram1149_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_22_gram1165_run0 :=
  box27686_22_gram1165_run0_eq

private def box27686_22_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1165_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1165_left : Option (Grid 12) := box27686_22_gram1165_leftRows.map Grid.ofRows
private theorem box27686_22_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1165_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1165_left := by decide +kernel

private def box27686_22_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1165_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1165_right : Option (Grid 12) := box27686_22_gram1165_rightRows.map Grid.ofRows
private theorem box27686_22_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1165_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1165_right := by decide +kernel

private def box27686_22_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1165_left.bind (run row27686Orientation.signs 9 0x403191434371327084a743a787a1a4717031))).map Grid.toRows)
private def box27686_22_gram1166_run0 : Option (Grid 12) := box27686_22_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1166_run0_eq : (box27686_22_gram1165_left.bind (run row27686Orientation.signs 9 0x403191434371327084a743a787a1a4717031)) = box27686_22_gram1166_run0 := by decide +kernel

private theorem box27686_22_gram1166_run : box27686_22_gram1165_left.bind (run row27686Orientation.signs 9 0x403191434371327084a743a787a1a4717031) = box27686_22_gram1166_run0 :=
  box27686_22_gram1166_run0_eq

private def box27686_22_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1166_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1166_left : Option (Grid 12) := box27686_22_gram1166_leftRows.map Grid.ofRows
private theorem box27686_22_gram1166_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1166_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1166_left := by decide +kernel

private def box27686_22_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1166_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1166_right : Option (Grid 12) := box27686_22_gram1166_rightRows.map Grid.ofRows
private theorem box27686_22_gram1166_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1166_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1166_right := by decide +kernel

private def box27686_22_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1166_left.bind (run row27686Orientation.signs 32 0x8193917497837653637287a18193765363729174978387a18193765391749783637287a181939174978387a181939174978387a1534181935471984084a7807387a175a1a471))).map Grid.toRows)
private def box27686_22_gram1167_run0 : Option (Grid 12) := box27686_22_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1167_run0_eq : (box27686_22_gram1166_left.bind (run row27686Orientation.signs 32 0x8193917497837653637287a18193765363729174978387a18193765391749783637287a181939174978387a181939174978387a1534181935471984084a7807387a175a1a471)) = box27686_22_gram1167_run0 := by decide +kernel

private def box27686_22_gram1167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1167_run0.bind (run row27686Orientation.signs 3 0x819391749783))).map Grid.toRows)
private def box27686_22_gram1167_run32 : Option (Grid 12) := box27686_22_gram1167_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1167_run32_eq : (box27686_22_gram1167_run0.bind (run row27686Orientation.signs 3 0x819391749783)) = box27686_22_gram1167_run32 := by decide +kernel

private theorem box27686_22_gram1167_run : box27686_22_gram1166_left.bind (run row27686Orientation.signs 35 0x8193917497837653637287a18193765363729174978387a18193765391749783637287a181939174978387a181939174978387a1534181935471984084a7807387a175a1a471) = box27686_22_gram1167_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8193917497837653637287a18193765363729174978387a18193765391749783637287a181939174978387a181939174978387a1534181935471984084a7807387a175a1a471 box27686_22_gram1167_run0_eq (box27686_22_gram1167_run32_eq)

private def box27686_22_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1167_run32 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1167_left : Option (Grid 12) := box27686_22_gram1167_leftRows.map Grid.ofRows
private theorem box27686_22_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1167_run32 0 0 3 7 (83602503931771) false = box27686_22_gram1167_left := by decide +kernel

private def box27686_22_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1167_run32 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1167_right : Option (Grid 12) := box27686_22_gram1167_rightRows.map Grid.ofRows
private theorem box27686_22_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1167_run32 0 0 3 7 (83602503931771) true = box27686_22_gram1167_right := by decide +kernel

private def box27686_22_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1167_left.bind (run row27686Orientation.signs 32 0x98b696759783975387a196718671957195417621984096b886756175917481939783917387a18571847186217621984061a5917481939783827321738073a6537653635287a18471854140313270917484938193978352739143637287a184a1a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1168_run0 : Option (Grid 12) := box27686_22_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1168_run0_eq : (box27686_22_gram1167_left.bind (run row27686Orientation.signs 32 0x98b696759783975387a196718671957195417621984096b886756175917481939783917387a18571847186217621984061a5917481939783827321738073a6537653635287a18471854140313270917484938193978352739143637287a184a1a3715371437170313270)) = box27686_22_gram1168_run0 := by decide +kernel

private def box27686_22_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1168_run0.bind (run row27686Orientation.signs 21 0x98b696759783975387a196718671957195417621984096b886756175917481939783917387a185718471))).map Grid.toRows)
private def box27686_22_gram1168_run32 : Option (Grid 12) := box27686_22_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1168_run32_eq : (box27686_22_gram1168_run0.bind (run row27686Orientation.signs 21 0x98b696759783975387a196718671957195417621984096b886756175917481939783917387a185718471)) = box27686_22_gram1168_run32 := by decide +kernel

private theorem box27686_22_gram1168_run : box27686_22_gram1167_left.bind (run row27686Orientation.signs 53 0x98b696759783975387a196718671957195417621984096b886756175917481939783917387a18571847186217621984061a5917481939783827321738073a6537653635287a18471854140313270917484938193978352739143637287a184a1a3715371437170313270) = box27686_22_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b696759783975387a196718671957195417621984096b886756175917481939783917387a18571847186217621984061a5917481939783827321738073a6537653635287a18471854140313270917484938193978352739143637287a184a1a3715371437170313270 box27686_22_gram1168_run0_eq (box27686_22_gram1168_run32_eq)

def box27686_22_gram1168 : Tree 12 := .close 53 0x98b696759783975387a196718671957195417621984096b886756175917481939783917387a18571847186217621984061a5917481939783827321738073a6537653635287a18471854140313270917484938193978352739143637287a184a1a3715371437170313270
private theorem box27686_22_gram1168_checked : box27686_22_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1167_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1168_run (by decide +kernel)

private def box27686_22_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1167_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a18471954192a09174849381939783a27352732173637287a184a03270a94091748193a9839783a0738073765391436372a07287a1a37163715371437170313270))).map Grid.toRows)
private def box27686_22_gram1169_run0 : Option (Grid 12) := box27686_22_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1169_run0_eq : (box27686_22_gram1167_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a18471954192a09174849381939783a27352732173637287a184a03270a94091748193a9839783a0738073765391436372a07287a1a37163715371437170313270)) = box27686_22_gram1169_run0 := by decide +kernel

private def box27686_22_gram1169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1169_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a1))).map Grid.toRows)
private def box27686_22_gram1169_run32 : Option (Grid 12) := box27686_22_gram1169_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1169_run32_eq : (box27686_22_gram1169_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a1)) = box27686_22_gram1169_run32 := by decide +kernel

private def box27686_22_gram1169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1169_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_22_gram1169_run64 : Option (Grid 12) := box27686_22_gram1169_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1169_run64_eq : (box27686_22_gram1169_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_22_gram1169_run64 := by decide +kernel

private theorem box27686_22_gram1169_run : box27686_22_gram1167_right.bind (run row27686Orientation.signs 67 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a18471954192a09174849381939783a27352732173637287a184a03270a94091748193a9839783a0738073765391436372a07287a1a37163715371437170313270) = box27686_22_gram1169_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a18471954192a09174849381939783a27352732173637287a184a03270a94091748193a9839783a0738073765391436372a07287a1a37163715371437170313270 box27686_22_gram1169_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a1 box27686_22_gram1169_run32_eq (box27686_22_gram1169_run64_eq))

def box27686_22_gram1169 : Tree 12 := .close 67 0x63b996b8b39898b69675637596718671957195419731762196b86175917497838673917387a176218193769296b88621984061a5917481939783827380739753a653635287a18471954192a09174849381939783a27352732173637287a184a03270a94091748193a9839783a0738073765391436372a07287a1a37163715371437170313270
private theorem box27686_22_gram1169_checked : box27686_22_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1167_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1169_run (by decide +kernel)

def box27686_22_gram1167 : Tree 12 := .split 35 0x8193917497837653637287a18193765363729174978387a18193765391749783637287a181939174978387a181939174978387a1534181935471984084a7807387a175a1a471 3 7 (83602503931771) box27686_22_gram1168 box27686_22_gram1169
private theorem box27686_22_gram1167_checked : box27686_22_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1166_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1167_run box27686_22_gram1167_left_eq box27686_22_gram1167_right_eq box27686_22_gram1168_checked box27686_22_gram1169_checked

private def box27686_22_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1166_right.bind (run row27686Orientation.signs 12 0x984084a084934031984043a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1170_run0 : Option (Grid 12) := box27686_22_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1170_run0_eq : (box27686_22_gram1166_right.bind (run row27686Orientation.signs 12 0x984084a084934031984043a7a073807387a175a1a471a371)) = box27686_22_gram1170_run0 := by decide +kernel

private theorem box27686_22_gram1170_run : box27686_22_gram1166_right.bind (run row27686Orientation.signs 12 0x984084a084934031984043a7a073807387a175a1a471a371) = box27686_22_gram1170_run0 :=
  box27686_22_gram1170_run0_eq

private def box27686_22_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1170_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1170_left : Option (Grid 12) := box27686_22_gram1170_leftRows.map Grid.ofRows
private theorem box27686_22_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1170_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1170_left := by decide +kernel

private def box27686_22_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1170_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1170_right : Option (Grid 12) := box27686_22_gram1170_rightRows.map Grid.ofRows
private theorem box27686_22_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1170_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1170_right := by decide +kernel

private def box27686_22_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1170_left.bind (run row27686Orientation.signs 32 0x409898b696718671762196b86175847186217621984061a59783a6537653635287a1847184a08493819382735273217380739143637287a197314031327043a78193a073765391436372a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1171_run0 : Option (Grid 12) := box27686_22_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1171_run0_eq : (box27686_22_gram1170_left.bind (run row27686Orientation.signs 32 0x409898b696718671762196b86175847186217621984061a59783a6537653635287a1847184a08493819382735273217380739143637287a197314031327043a78193a073765391436372a072a371537143717031)) = box27686_22_gram1171_run0 := by decide +kernel

private def box27686_22_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1171_run0.bind (run row27686Orientation.signs 10 0x409898b696718671762196b86175847186217621))).map Grid.toRows)
private def box27686_22_gram1171_run32 : Option (Grid 12) := box27686_22_gram1171_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1171_run32_eq : (box27686_22_gram1171_run0.bind (run row27686Orientation.signs 10 0x409898b696718671762196b86175847186217621)) = box27686_22_gram1171_run32 := by decide +kernel

private theorem box27686_22_gram1171_run : box27686_22_gram1170_left.bind (run row27686Orientation.signs 42 0x409898b696718671762196b86175847186217621984061a59783a6537653635287a1847184a08493819382735273217380739143637287a197314031327043a78193a073765391436372a072a371537143717031) = box27686_22_gram1171_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b696718671762196b86175847186217621984061a59783a6537653635287a1847184a08493819382735273217380739143637287a197314031327043a78193a073765391436372a072a371537143717031 box27686_22_gram1171_run0_eq (box27686_22_gram1171_run32_eq)

def box27686_22_gram1171 : Tree 12 := .close 42 0x409898b696718671762196b86175847186217621984061a59783a6537653635287a1847184a08493819382735273217380739143637287a197314031327043a78193a073765391436372a072a371537143717031
private theorem box27686_22_gram1171_checked : box27686_22_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1170_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1171_run (by decide +kernel)

private def box27686_22_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1170_right.bind (run row27686Orientation.signs 10 0x6372765363729840217384a03270a07253717031))).map Grid.toRows)
private def box27686_22_gram1172_run0 : Option (Grid 12) := box27686_22_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1172_run0_eq : (box27686_22_gram1170_right.bind (run row27686Orientation.signs 10 0x6372765363729840217384a03270a07253717031)) = box27686_22_gram1172_run0 := by decide +kernel

private theorem box27686_22_gram1172_run : box27686_22_gram1170_right.bind (run row27686Orientation.signs 10 0x6372765363729840217384a03270a07253717031) = box27686_22_gram1172_run0 :=
  box27686_22_gram1172_run0_eq

private def box27686_22_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1172_run0 0 0 1 10 (111061794934695) false).map Grid.toRows)
private def box27686_22_gram1172_left : Option (Grid 12) := box27686_22_gram1172_leftRows.map Grid.ofRows
private theorem box27686_22_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1172_run0 0 0 1 10 (111061794934695) false = box27686_22_gram1172_left := by decide +kernel

private def box27686_22_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1172_run0 0 0 1 10 (111061794934695) true).map Grid.toRows)
private def box27686_22_gram1172_right : Option (Grid 12) := box27686_22_gram1172_rightRows.map Grid.ofRows
private theorem box27686_22_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1172_run0 0 0 1 10 (111061794934695) true = box27686_22_gram1172_right := by decide +kernel

private def box27686_22_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1172_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a1967186719541762161a598a381939753a65376539143635253719541a940984043a75273a073807375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1173_run0 : Option (Grid 12) := box27686_22_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1173_run0_eq : (box27686_22_gram1172_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a1967186719541762161a598a381939753a65376539143635253719541a940984043a75273a073807375a154a1a471a371)) = box27686_22_gram1173_run0 := by decide +kernel

private theorem box27686_22_gram1173_run : box27686_22_gram1172_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a1967186719541762161a598a381939753a65376539143635253719541a940984043a75273a073807375a154a1a471a371) = box27686_22_gram1173_run0 :=
  box27686_22_gram1173_run0_eq

def box27686_22_gram1173 : Tree 12 := .close 32 0x86b996b898b6967586759783857387a1967186719541762161a598a381939753a65376539143635253719541a940984043a75273a073807375a154a1a471a371
private theorem box27686_22_gram1173_checked : box27686_22_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1172_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1173_run (by decide +kernel)

private def box27686_22_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1172_right.bind (run row27686Orientation.signs 31 0x862186b996b898b696758675617597838573827395418621762161a598a3a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1174_run0 : Option (Grid 12) := box27686_22_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1174_run0_eq : (box27686_22_gram1172_right.bind (run row27686Orientation.signs 31 0x862186b996b898b696758675617597838573827395418621762161a598a3a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371)) = box27686_22_gram1174_run0 := by decide +kernel

private theorem box27686_22_gram1174_run : box27686_22_gram1172_right.bind (run row27686Orientation.signs 31 0x862186b996b898b696758675617597838573827395418621762161a598a3a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371) = box27686_22_gram1174_run0 :=
  box27686_22_gram1174_run0_eq

def box27686_22_gram1174 : Tree 12 := .close 31 0x862186b996b898b696758675617597838573827395418621762161a598a3a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371
private theorem box27686_22_gram1174_checked : box27686_22_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1172_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1174_run (by decide +kernel)

def box27686_22_gram1172 : Tree 12 := .split 10 0x6372765363729840217384a03270a07253717031 1 10 (111061794934695) box27686_22_gram1173 box27686_22_gram1174
private theorem box27686_22_gram1172_checked : box27686_22_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1170_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1172_run box27686_22_gram1172_left_eq box27686_22_gram1172_right_eq box27686_22_gram1173_checked box27686_22_gram1174_checked

def box27686_22_gram1170 : Tree 12 := .split 12 0x984084a084934031984043a7a073807387a175a1a471a371 3 7 (83602503931771) box27686_22_gram1171 box27686_22_gram1172
private theorem box27686_22_gram1170_checked : box27686_22_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1166_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1170_run box27686_22_gram1170_left_eq box27686_22_gram1170_right_eq box27686_22_gram1171_checked box27686_22_gram1172_checked

def box27686_22_gram1166 : Tree 12 := .split 9 0x403191434371327084a743a787a1a4717031 1 10 (105357406632722) box27686_22_gram1167 box27686_22_gram1170
private theorem box27686_22_gram1166_checked : box27686_22_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1165_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1166_run box27686_22_gram1166_left_eq box27686_22_gram1166_right_eq box27686_22_gram1167_checked box27686_22_gram1170_checked

private def box27686_22_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1165_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_22_gram1175_run0 : Option (Grid 12) := box27686_22_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1175_run0_eq : (box27686_22_gram1165_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram1175_run0 := by decide +kernel

private theorem box27686_22_gram1175_run : box27686_22_gram1165_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram1175_run0 :=
  box27686_22_gram1175_run0_eq

private def box27686_22_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1175_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1175_left : Option (Grid 12) := box27686_22_gram1175_leftRows.map Grid.ofRows
private theorem box27686_22_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1175_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1175_left := by decide +kernel

private def box27686_22_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1175_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1175_right : Option (Grid 12) := box27686_22_gram1175_rightRows.map Grid.ofRows
private theorem box27686_22_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1175_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1175_right := by decide +kernel

private def box27686_22_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1175_left.bind (run row27686Orientation.signs 5 0x817387a175a154a1a471))).map Grid.toRows)
private def box27686_22_gram1176_run0 : Option (Grid 12) := box27686_22_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1176_run0_eq : (box27686_22_gram1175_left.bind (run row27686Orientation.signs 5 0x817387a175a154a1a471)) = box27686_22_gram1176_run0 := by decide +kernel

private theorem box27686_22_gram1176_run : box27686_22_gram1175_left.bind (run row27686Orientation.signs 5 0x817387a175a154a1a471) = box27686_22_gram1176_run0 :=
  box27686_22_gram1176_run0_eq

private def box27686_22_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1176_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1176_left : Option (Grid 12) := box27686_22_gram1176_leftRows.map Grid.ofRows
private theorem box27686_22_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1176_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1176_left := by decide +kernel

private def box27686_22_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1176_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1176_right : Option (Grid 12) := box27686_22_gram1176_rightRows.map Grid.ofRows
private theorem box27686_22_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1176_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1176_right := by decide +kernel

private def box27686_22_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1176_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b8617584a186717621983084a76175978381738073975387a19541762161a581732173a65376539143635287a1405132709830632043a75273817380735073607287a1a371537170313270))).map Grid.toRows)
private def box27686_22_gram1177_run0 : Option (Grid 12) := box27686_22_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1177_run0_eq : (box27686_22_gram1176_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b8617584a186717621983084a76175978381738073975387a19541762161a581732173a65376539143635287a1405132709830632043a75273817380735073607287a1a371537170313270)) = box27686_22_gram1177_run0 := by decide +kernel

private def box27686_22_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1177_run0.bind (run row27686Orientation.signs 13 0x86b996b898b6967186717621984096b8617584a1867176219830))).map Grid.toRows)
private def box27686_22_gram1177_run32 : Option (Grid 12) := box27686_22_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1177_run32_eq : (box27686_22_gram1177_run0.bind (run row27686Orientation.signs 13 0x86b996b898b6967186717621984096b8617584a1867176219830)) = box27686_22_gram1177_run32 := by decide +kernel

private theorem box27686_22_gram1177_run : box27686_22_gram1176_left.bind (run row27686Orientation.signs 45 0x86b996b898b6967186717621984096b8617584a186717621983084a76175978381738073975387a19541762161a581732173a65376539143635287a1405132709830632043a75273817380735073607287a1a371537170313270) = box27686_22_gram1177_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b6967186717621984096b8617584a186717621983084a76175978381738073975387a19541762161a581732173a65376539143635287a1405132709830632043a75273817380735073607287a1a371537170313270 box27686_22_gram1177_run0_eq (box27686_22_gram1177_run32_eq)

def box27686_22_gram1177 : Tree 12 := .close 45 0x86b996b898b6967186717621984096b8617584a186717621983084a76175978381738073975387a19541762161a581732173a65376539143635287a1405132709830632043a75273817380735073607287a1a371537170313270
private theorem box27686_22_gram1177_checked : box27686_22_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1177_run (by decide +kernel)

private def box27686_22_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1176_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a653765391436352327063205273607287a1a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1178_run0 : Option (Grid 12) := box27686_22_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1178_run0_eq : (box27686_22_gram1176_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a653765391436352327063205273607287a1a3715371437170313270)) = box27686_22_gram1178_run0 := by decide +kernel

private def box27686_22_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1178_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b66175827396718671))).map Grid.toRows)
private def box27686_22_gram1178_run32 : Option (Grid 12) := box27686_22_gram1178_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1178_run32_eq : (box27686_22_gram1178_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b66175827396718671)) = box27686_22_gram1178_run32 := by decide +kernel

private theorem box27686_22_gram1178_run : box27686_22_gram1176_right.bind (run row27686Orientation.signs 40 0x826186b996b898b66175827396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a653765391436352327063205273607287a1a3715371437170313270) = box27686_22_gram1178_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b898b66175827396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a653765391436352327063205273607287a1a3715371437170313270 box27686_22_gram1178_run0_eq (box27686_22_gram1178_run32_eq)

def box27686_22_gram1178 : Tree 12 := .close 40 0x826186b996b898b66175827396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a653765391436352327063205273607287a1a3715371437170313270
private theorem box27686_22_gram1178_checked : box27686_22_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1176_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1178_run (by decide +kernel)

def box27686_22_gram1176 : Tree 12 := .split 5 0x817387a175a154a1a471 3 7 (83602503931771) box27686_22_gram1177 box27686_22_gram1178
private theorem box27686_22_gram1176_checked : box27686_22_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1175_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1176_run box27686_22_gram1176_left_eq box27686_22_gram1176_right_eq box27686_22_gram1177_checked box27686_22_gram1178_checked

private def box27686_22_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1175_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_22_gram1179_run0 : Option (Grid 12) := box27686_22_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1179_run0_eq : (box27686_22_gram1175_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_22_gram1179_run0 := by decide +kernel

private theorem box27686_22_gram1179_run : box27686_22_gram1175_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_22_gram1179_run0 :=
  box27686_22_gram1179_run0_eq

private def box27686_22_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1179_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1179_left : Option (Grid 12) := box27686_22_gram1179_leftRows.map Grid.ofRows
private theorem box27686_22_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1179_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1179_left := by decide +kernel

private def box27686_22_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1179_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1179_right : Option (Grid 12) := box27686_22_gram1179_rightRows.map Grid.ofRows
private theorem box27686_22_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1179_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1179_right := by decide +kernel

private def box27686_22_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1179_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b8617586717621984061758173975387a184a19541762184a0974061a5817321738073a65376539143635240313270632084a743a787a35273a073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_22_gram1180_run0 : Option (Grid 12) := box27686_22_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1180_run0_eq : (box27686_22_gram1179_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b8617586717621984061758173975387a184a19541762184a0974061a5817321738073a65376539143635240313270632084a743a787a35273a073a072607287a1a371537170313270)) = box27686_22_gram1180_run0 := by decide +kernel

private def box27686_22_gram1180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1180_run0.bind (run row27686Orientation.signs 11 0x86b996b898b696718671762196b86175867176219840))).map Grid.toRows)
private def box27686_22_gram1180_run32 : Option (Grid 12) := box27686_22_gram1180_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1180_run32_eq : (box27686_22_gram1180_run0.bind (run row27686Orientation.signs 11 0x86b996b898b696718671762196b86175867176219840)) = box27686_22_gram1180_run32 := by decide +kernel

private theorem box27686_22_gram1180_run : box27686_22_gram1179_left.bind (run row27686Orientation.signs 43 0x86b996b898b696718671762196b8617586717621984061758173975387a184a19541762184a0974061a5817321738073a65376539143635240313270632084a743a787a35273a073a072607287a1a371537170313270) = box27686_22_gram1180_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b696718671762196b8617586717621984061758173975387a184a19541762184a0974061a5817321738073a65376539143635240313270632084a743a787a35273a073a072607287a1a371537170313270 box27686_22_gram1180_run0_eq (box27686_22_gram1180_run32_eq)

def box27686_22_gram1180 : Tree 12 := .close 43 0x86b996b898b696718671762196b8617586717621984061758173975387a184a19541762184a0974061a5817321738073a65376539143635240313270632084a743a787a35273a073a072607287a1a371537170313270
private theorem box27686_22_gram1180_checked : box27686_22_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1179_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1180_run (by decide +kernel)

private def box27686_22_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1179_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b8617584a186717621984061758173975387a19541762184a061a521738073a65376539143635240313270632084a743a787a352738173a073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_22_gram1181_run0 : Option (Grid 12) := box27686_22_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1181_run0_eq : (box27686_22_gram1179_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b8617584a186717621984061758173975387a19541762184a061a521738073a65376539143635240313270632084a743a787a352738173a073a072607287a1a371537170313270)) = box27686_22_gram1181_run0 := by decide +kernel

private def box27686_22_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1181_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186717621984096b8617584a18671))).map Grid.toRows)
private def box27686_22_gram1181_run32 : Option (Grid 12) := box27686_22_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1181_run32_eq : (box27686_22_gram1181_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186717621984096b8617584a18671)) = box27686_22_gram1181_run32 := by decide +kernel

private theorem box27686_22_gram1181_run : box27686_22_gram1179_right.bind (run row27686Orientation.signs 43 0x86b996b898b6967186717621984096b8617584a186717621984061758173975387a19541762184a061a521738073a65376539143635240313270632084a743a787a352738173a073a072607287a1a371537170313270) = box27686_22_gram1181_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186717621984096b8617584a186717621984061758173975387a19541762184a061a521738073a65376539143635240313270632084a743a787a352738173a073a072607287a1a371537170313270 box27686_22_gram1181_run0_eq (box27686_22_gram1181_run32_eq)

def box27686_22_gram1181 : Tree 12 := .close 43 0x86b996b898b6967186717621984096b8617584a186717621984061758173975387a19541762184a061a521738073a65376539143635240313270632084a743a787a352738173a073a072607287a1a371537170313270
private theorem box27686_22_gram1181_checked : box27686_22_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1179_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1181_run (by decide +kernel)

def box27686_22_gram1179 : Tree 12 := .split 3 0x75a154a1a471 3 7 (83602503931771) box27686_22_gram1180 box27686_22_gram1181
private theorem box27686_22_gram1179_checked : box27686_22_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1175_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1179_run box27686_22_gram1179_left_eq box27686_22_gram1179_right_eq box27686_22_gram1180_checked box27686_22_gram1181_checked

def box27686_22_gram1175 : Tree 12 := .split 1 0x7031 1 10 (105357406632722) box27686_22_gram1176 box27686_22_gram1179
private theorem box27686_22_gram1175_checked : box27686_22_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1165_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1175_run box27686_22_gram1175_left_eq box27686_22_gram1175_right_eq box27686_22_gram1176_checked box27686_22_gram1179_checked

def box27686_22_gram1165 : Tree 12 := .split 5 0x9230327087a3a3717031 1 7 (-36904747009045) box27686_22_gram1166 box27686_22_gram1175
theorem box27686_22_gram1165_checked : box27686_22_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1149_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1165_run box27686_22_gram1165_left_eq box27686_22_gram1165_right_eq box27686_22_gram1166_checked box27686_22_gram1175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
