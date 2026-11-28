module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2071_right.bind (run row27686Orientation.signs 2 0xa27375a1))).map Grid.toRows)
private def box27686_23_gram2089_run0 : Option (Grid 12) := box27686_23_gram2089_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2089_run0_eq : (box27686_23_gram2071_right.bind (run row27686Orientation.signs 2 0xa27375a1)) = box27686_23_gram2089_run0 := by decide +kernel

private theorem box27686_23_gram2089_run : box27686_23_gram2071_right.bind (run row27686Orientation.signs 2 0xa27375a1) = box27686_23_gram2089_run0 :=
  box27686_23_gram2089_run0_eq

private def box27686_23_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2089_run0 0 0 1 7 (-40029183725172) false).map Grid.toRows)
private def box27686_23_gram2089_left : Option (Grid 12) := box27686_23_gram2089_leftRows.map Grid.ofRows
private theorem box27686_23_gram2089_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2089_run0 0 0 1 7 (-40029183725172) false = box27686_23_gram2089_left := by decide +kernel

private def box27686_23_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2089_run0 0 0 1 7 (-40029183725172) true).map Grid.toRows)
private def box27686_23_gram2089_right : Option (Grid 12) := box27686_23_gram2089_rightRows.map Grid.ofRows
private theorem box27686_23_gram2089_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2089_run0 0 0 1 7 (-40029183725172) true = box27686_23_gram2089_right := by decide +kernel

private def box27686_23_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2089_left.bind (run row27686Orientation.signs 13 0x32102130321021303210a0512130504375a1a471547143713271))).map Grid.toRows)
private def box27686_23_gram2090_run0 : Option (Grid 12) := box27686_23_gram2090_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2090_run0_eq : (box27686_23_gram2089_left.bind (run row27686Orientation.signs 13 0x32102130321021303210a0512130504375a1a471547143713271)) = box27686_23_gram2090_run0 := by decide +kernel

private theorem box27686_23_gram2090_run : box27686_23_gram2089_left.bind (run row27686Orientation.signs 13 0x32102130321021303210a0512130504375a1a471547143713271) = box27686_23_gram2090_run0 :=
  box27686_23_gram2090_run0_eq

private def box27686_23_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2090_run0 0 0 3 7 (125367879628442) false).map Grid.toRows)
private def box27686_23_gram2090_left : Option (Grid 12) := box27686_23_gram2090_leftRows.map Grid.ofRows
private theorem box27686_23_gram2090_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2090_run0 0 0 3 7 (125367879628442) false = box27686_23_gram2090_left := by decide +kernel

private def box27686_23_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2090_run0 0 0 3 7 (125367879628442) true).map Grid.toRows)
private def box27686_23_gram2090_right : Option (Grid 12) := box27686_23_gram2090_rightRows.map Grid.ofRows
private theorem box27686_23_gram2090_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2090_run0 0 0 3 7 (125367879628442) true = box27686_23_gram2090_right := by decide +kernel

private def box27686_23_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2090_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram2091_run0 : Option (Grid 12) := box27686_23_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2091_run0_eq : (box27686_23_gram2090_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram2091_run0 := by decide +kernel

private theorem box27686_23_gram2091_run : box27686_23_gram2090_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram2091_run0 :=
  box27686_23_gram2091_run0_eq

private def box27686_23_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2091_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram2091_left : Option (Grid 12) := box27686_23_gram2091_leftRows.map Grid.ofRows
private theorem box27686_23_gram2091_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2091_run0 0 0 1 10 (105745263104631) false = box27686_23_gram2091_left := by decide +kernel

private def box27686_23_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2091_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram2091_right : Option (Grid 12) := box27686_23_gram2091_rightRows.map Grid.ofRows
private theorem box27686_23_gram2091_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2091_run0 0 0 1 10 (105745263104631) true = box27686_23_gram2091_right := by decide +kernel

private def box27686_23_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2091_left.bind (run row27686Orientation.signs 4 0x817387a175a1a051))).map Grid.toRows)
private def box27686_23_gram2092_run0 : Option (Grid 12) := box27686_23_gram2092_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2092_run0_eq : (box27686_23_gram2091_left.bind (run row27686Orientation.signs 4 0x817387a175a1a051)) = box27686_23_gram2092_run0 := by decide +kernel

private theorem box27686_23_gram2092_run : box27686_23_gram2091_left.bind (run row27686Orientation.signs 4 0x817387a175a1a051) = box27686_23_gram2092_run0 :=
  box27686_23_gram2092_run0_eq

private def box27686_23_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2092_run0 0 0 1 7 (-47022863836527) false).map Grid.toRows)
private def box27686_23_gram2092_left : Option (Grid 12) := box27686_23_gram2092_leftRows.map Grid.ofRows
private theorem box27686_23_gram2092_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2092_run0 0 0 1 7 (-47022863836527) false = box27686_23_gram2092_left := by decide +kernel

private def box27686_23_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2092_run0 0 0 1 7 (-47022863836527) true).map Grid.toRows)
private def box27686_23_gram2092_right : Option (Grid 12) := box27686_23_gram2092_rightRows.map Grid.ofRows
private theorem box27686_23_gram2092_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2092_run0 0 0 1 7 (-47022863836527) true = box27686_23_gram2092_right := by decide +kernel

private def box27686_23_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2092_left.bind (run row27686Orientation.signs 32 0x409898b69675867595718571954185419731762184a0849098402130978391839173817380739043615287a152a1408154715271543184a0849032709840213084a743a78173a073807387a175a1a471a3714371327176517051873175317031))).map Grid.toRows)
private def box27686_23_gram2093_run0 : Option (Grid 12) := box27686_23_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2093_run0_eq : (box27686_23_gram2092_left.bind (run row27686Orientation.signs 32 0x409898b69675867595718571954185419731762184a0849098402130978391839173817380739043615287a152a1408154715271543184a0849032709840213084a743a78173a073807387a175a1a471a3714371327176517051873175317031)) = box27686_23_gram2093_run0 := by decide +kernel

private def box27686_23_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2093_run0.bind (run row27686Orientation.signs 16 0x409898b69675867595718571954185419731762184a084909840213097839183))).map Grid.toRows)
private def box27686_23_gram2093_run32 : Option (Grid 12) := box27686_23_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2093_run32_eq : (box27686_23_gram2093_run0.bind (run row27686Orientation.signs 16 0x409898b69675867595718571954185419731762184a084909840213097839183)) = box27686_23_gram2093_run32 := by decide +kernel

private theorem box27686_23_gram2093_run : box27686_23_gram2092_left.bind (run row27686Orientation.signs 48 0x409898b69675867595718571954185419731762184a0849098402130978391839173817380739043615287a152a1408154715271543184a0849032709840213084a743a78173a073807387a175a1a471a3714371327176517051873175317031) = box27686_23_gram2093_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b69675867595718571954185419731762184a0849098402130978391839173817380739043615287a152a1408154715271543184a0849032709840213084a743a78173a073807387a175a1a471a3714371327176517051873175317031 box27686_23_gram2093_run0_eq (box27686_23_gram2093_run32_eq)

def box27686_23_gram2093 : Tree 12 := .close 48 0x409898b69675867595718571954185419731762184a0849098402130978391839173817380739043615287a152a1408154715271543184a0849032709840213084a743a78173a073807387a175a1a471a3714371327176517051873175317031
private theorem box27686_23_gram2093_checked : box27686_23_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2092_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2093_run (by decide +kernel)

private def box27686_23_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2092_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b8967586756175854186217621984061a5978381738073769296729541a62184a092a082a08490a980a94098402130914390436072615287a152a185715471a2715271403184a021a08490327043a7a675a073807375a1a471a3714371a2717651973187317031))).map Grid.toRows)
private def box27686_23_gram2094_run0 : Option (Grid 12) := box27686_23_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2094_run0_eq : (box27686_23_gram2092_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b8967586756175854186217621984061a5978381738073769296729541a62184a092a082a08490a980a94098402130914390436072615287a152a185715471a2715271403184a021a08490327043a7a675a073807375a1a471a3714371a2717651973187317031)) = box27686_23_gram2094_run0 := by decide +kernel

private def box27686_23_gram2094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2094_run0.bind (run row27686Orientation.signs 25 0x76217680618086b960a996b8967586756175854186217621984061a5978381738073769296729541a62184a092a082a08490))).map Grid.toRows)
private def box27686_23_gram2094_run32 : Option (Grid 12) := box27686_23_gram2094_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2094_run32_eq : (box27686_23_gram2094_run0.bind (run row27686Orientation.signs 25 0x76217680618086b960a996b8967586756175854186217621984061a5978381738073769296729541a62184a092a082a08490)) = box27686_23_gram2094_run32 := by decide +kernel

private theorem box27686_23_gram2094_run : box27686_23_gram2092_right.bind (run row27686Orientation.signs 57 0x76217680618086b960a996b8967586756175854186217621984061a5978381738073769296729541a62184a092a082a08490a980a94098402130914390436072615287a152a185715471a2715271403184a021a08490327043a7a675a073807375a1a471a3714371a2717651973187317031) = box27686_23_gram2094_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x76217680618086b960a996b8967586756175854186217621984061a5978381738073769296729541a62184a092a082a08490a980a94098402130914390436072615287a152a185715471a2715271403184a021a08490327043a7a675a073807375a1a471a3714371a2717651973187317031 box27686_23_gram2094_run0_eq (box27686_23_gram2094_run32_eq)

def box27686_23_gram2094 : Tree 12 := .close 57 0x76217680618086b960a996b8967586756175854186217621984061a5978381738073769296729541a62184a092a082a08490a980a94098402130914390436072615287a152a185715471a2715271403184a021a08490327043a7a675a073807375a1a471a3714371a2717651973187317031
private theorem box27686_23_gram2094_checked : box27686_23_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2092_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2094_run (by decide +kernel)

def box27686_23_gram2092 : Tree 12 := .split 4 0x817387a175a1a051 1 7 (-47022863836527) box27686_23_gram2093 box27686_23_gram2094
private theorem box27686_23_gram2092_checked : box27686_23_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2091_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2092_run box27686_23_gram2092_left_eq box27686_23_gram2092_right_eq box27686_23_gram2093_checked box27686_23_gram2094_checked

private def box27686_23_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2091_right.bind (run row27686Orientation.signs 15 0xa05140515031327087a1547153717051543143a787a375a142a1a371a271))).map Grid.toRows)
private def box27686_23_gram2095_run0 : Option (Grid 12) := box27686_23_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2095_run0_eq : (box27686_23_gram2091_right.bind (run row27686Orientation.signs 15 0xa05140515031327087a1547153717051543143a787a375a142a1a371a271)) = box27686_23_gram2095_run0 := by decide +kernel

private theorem box27686_23_gram2095_run : box27686_23_gram2091_right.bind (run row27686Orientation.signs 15 0xa05140515031327087a1547153717051543143a787a375a142a1a371a271) = box27686_23_gram2095_run0 :=
  box27686_23_gram2095_run0_eq

private def box27686_23_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2095_run0 0 0 1 7 (-47022863836527) false).map Grid.toRows)
private def box27686_23_gram2095_left : Option (Grid 12) := box27686_23_gram2095_leftRows.map Grid.ofRows
private theorem box27686_23_gram2095_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2095_run0 0 0 1 7 (-47022863836527) false = box27686_23_gram2095_left := by decide +kernel

private def box27686_23_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2095_run0 0 0 1 7 (-47022863836527) true).map Grid.toRows)
private def box27686_23_gram2095_right : Option (Grid 12) := box27686_23_gram2095_rightRows.map Grid.ofRows
private theorem box27686_23_gram2095_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2095_run0 0 0 1 7 (-47022863836527) true = box27686_23_gram2095_right := by decide +kernel

private def box27686_23_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2095_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843854387a19571435197419541762184a084902130851096b88193984386439143904380436352615254715271435154315031403198a084a03270a9402130632043a76075a0738073645364726372607287a175a1a4715471a37163715371437132717651705175317031))).map Grid.toRows)
private def box27686_23_gram2096_run0 : Option (Grid 12) := box27686_23_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2096_run0_eq : (box27686_23_gram2095_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843854387a19571435197419541762184a084902130851096b88193984386439143904380436352615254715271435154315031403198a084a03270a9402130632043a76075a0738073645364726372607287a175a1a4715471a37163715371437132717651705175317031)) = box27686_23_gram2096_run0 := by decide +kernel

private def box27686_23_gram2096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2096_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b69675867563759843854387a19571435197419541762184a084902130851096b8819398438643914390438043635261525471))).map Grid.toRows)
private def box27686_23_gram2096_run32 : Option (Grid 12) := box27686_23_gram2096_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2096_run32_eq : (box27686_23_gram2096_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b69675867563759843854387a19571435197419541762184a084902130851096b8819398438643914390438043635261525471)) = box27686_23_gram2096_run32 := by decide +kernel

private theorem box27686_23_gram2096_run : box27686_23_gram2095_left.bind (run row27686Orientation.signs 61 0x63b996b8b39898b69675867563759843854387a19571435197419541762184a084902130851096b88193984386439143904380436352615254715271435154315031403198a084a03270a9402130632043a76075a0738073645364726372607287a175a1a4715471a37163715371437132717651705175317031) = box27686_23_gram2096_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b69675867563759843854387a19571435197419541762184a084902130851096b88193984386439143904380436352615254715271435154315031403198a084a03270a9402130632043a76075a0738073645364726372607287a175a1a4715471a37163715371437132717651705175317031 box27686_23_gram2096_run0_eq (box27686_23_gram2096_run32_eq)

def box27686_23_gram2096 : Tree 12 := .close 61 0x63b996b8b39898b69675867563759843854387a19571435197419541762184a084902130851096b88193984386439143904380436352615254715271435154315031403198a084a03270a9402130632043a76075a0738073645364726372607287a175a1a4715471a37163715371437132717651705175317031
private theorem box27686_23_gram2096_checked : box27686_23_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2095_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2096_run (by decide +kernel)

private def box27686_23_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2095_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840213096b861a5975397419541a621862182a08490327098402130a072615252a15471a2715271705184a032702130632032a7a07380739143904375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram2097_run0 : Option (Grid 12) := box27686_23_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2097_run0_eq : (box27686_23_gram2095_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840213096b861a5975397419541a621862182a08490327098402130a072615252a15471a2715271705184a032702130632032a7a07380739143904375a1a471a37143717031)) = box27686_23_gram2097_run0 := by decide +kernel

private def box27686_23_gram2097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2097_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696756375867176219840213096b8))).map Grid.toRows)
private def box27686_23_gram2097_run32 : Option (Grid 12) := box27686_23_gram2097_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2097_run32_eq : (box27686_23_gram2097_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696756375867176219840213096b8)) = box27686_23_gram2097_run32 := by decide +kernel

private theorem box27686_23_gram2097_run : box27686_23_gram2095_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b696756375867176219840213096b861a5975397419541a621862182a08490327098402130a072615252a15471a2715271705184a032702130632032a7a07380739143904375a1a471a37143717031) = box27686_23_gram2097_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b696756375867176219840213096b861a5975397419541a621862182a08490327098402130a072615252a15471a2715271705184a032702130632032a7a07380739143904375a1a471a37143717031 box27686_23_gram2097_run0_eq (box27686_23_gram2097_run32_eq)

def box27686_23_gram2097 : Tree 12 := .close 43 0x63b996b8b39898b696756375867176219840213096b861a5975397419541a621862182a08490327098402130a072615252a15471a2715271705184a032702130632032a7a07380739143904375a1a471a37143717031
private theorem box27686_23_gram2097_checked : box27686_23_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2095_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2097_run (by decide +kernel)

def box27686_23_gram2095 : Tree 12 := .split 15 0xa05140515031327087a1547153717051543143a787a375a142a1a371a271 1 7 (-47022863836527) box27686_23_gram2096 box27686_23_gram2097
private theorem box27686_23_gram2095_checked : box27686_23_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2091_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2095_run box27686_23_gram2095_left_eq box27686_23_gram2095_right_eq box27686_23_gram2096_checked box27686_23_gram2097_checked

def box27686_23_gram2091 : Tree 12 := .split 1 0x7031 1 10 (105745263104631) box27686_23_gram2092 box27686_23_gram2095
private theorem box27686_23_gram2091_checked : box27686_23_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2090_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2091_run box27686_23_gram2091_left_eq box27686_23_gram2091_right_eq box27686_23_gram2092_checked box27686_23_gram2095_checked

private def box27686_23_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2090_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175a2719541973154318621762182a098402130321043a761a581738073904376a287a1a271a621a32184a08490439098402130321084a7a07380739143904387a2615282a1a2715271405154315031213043a782a7a37582735471a37153713271873175317031))).map Grid.toRows)
private def box27686_23_gram2098_run0 : Option (Grid 12) := box27686_23_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2098_run0_eq : (box27686_23_gram2090_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175a2719541973154318621762182a098402130321043a761a581738073904376a287a1a271a621a32184a08490439098402130321084a7a07380739143904387a2615282a1a2715271405154315031213043a782a7a37582735471a37153713271873175317031)) = box27686_23_gram2098_run0 := by decide +kernel

private def box27686_23_gram2098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2098_run0.bind (run row27686Orientation.signs 25 0x862182a086b996b896756175a2719541973154318621762182a098402130321043a761a581738073904376a287a1a271a621))).map Grid.toRows)
private def box27686_23_gram2098_run32 : Option (Grid 12) := box27686_23_gram2098_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2098_run32_eq : (box27686_23_gram2098_run0.bind (run row27686Orientation.signs 25 0x862182a086b996b896756175a2719541973154318621762182a098402130321043a761a581738073904376a287a1a271a621)) = box27686_23_gram2098_run32 := by decide +kernel

private theorem box27686_23_gram2098_run : box27686_23_gram2090_right.bind (run row27686Orientation.signs 57 0x862182a086b996b896756175a2719541973154318621762182a098402130321043a761a581738073904376a287a1a271a621a32184a08490439098402130321084a7a07380739143904387a2615282a1a2715271405154315031213043a782a7a37582735471a37153713271873175317031) = box27686_23_gram2098_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862182a086b996b896756175a2719541973154318621762182a098402130321043a761a581738073904376a287a1a271a621a32184a08490439098402130321084a7a07380739143904387a2615282a1a2715271405154315031213043a782a7a37582735471a37153713271873175317031 box27686_23_gram2098_run0_eq (box27686_23_gram2098_run32_eq)

def box27686_23_gram2098 : Tree 12 := .close 57 0x862182a086b996b896756175a2719541973154318621762182a098402130321043a761a581738073904376a287a1a271a621a32184a08490439098402130321084a7a07380739143904387a2615282a1a2715271405154315031213043a782a7a37582735471a37153713271873175317031
private theorem box27686_23_gram2098_checked : box27686_23_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2090_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2098_run (by decide +kernel)

def box27686_23_gram2090 : Tree 12 := .split 13 0x32102130321021303210a0512130504375a1a471547143713271 3 7 (125367879628442) box27686_23_gram2091 box27686_23_gram2098
private theorem box27686_23_gram2090_checked : box27686_23_gram2090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2089_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2090_run box27686_23_gram2090_left_eq box27686_23_gram2090_right_eq box27686_23_gram2091_checked box27686_23_gram2098_checked

private theorem box27686_23_gram2099_run : box27686_23_gram2089_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2089_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2089_right

private def box27686_23_gram2099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2089_right 0 0 3 7 (125367879628442) false).map Grid.toRows)
private def box27686_23_gram2099_left : Option (Grid 12) := box27686_23_gram2099_leftRows.map Grid.ofRows
private theorem box27686_23_gram2099_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2089_right 0 0 3 7 (125367879628442) false = box27686_23_gram2099_left := by decide +kernel

private def box27686_23_gram2099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2089_right 0 0 3 7 (125367879628442) true).map Grid.toRows)
private def box27686_23_gram2099_right : Option (Grid 12) := box27686_23_gram2099_rightRows.map Grid.ofRows
private theorem box27686_23_gram2099_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2089_right 0 0 3 7 (125367879628442) true = box27686_23_gram2099_right := by decide +kernel

private def box27686_23_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2099_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031))).map Grid.toRows)
private def box27686_23_gram2100_run0 : Option (Grid 12) := box27686_23_gram2100_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2100_run0_eq : (box27686_23_gram2099_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031)) = box27686_23_gram2100_run0 := by decide +kernel

private theorem box27686_23_gram2100_run : box27686_23_gram2099_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031) = box27686_23_gram2100_run0 :=
  box27686_23_gram2100_run0_eq

private def box27686_23_gram2100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2100_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram2100_left : Option (Grid 12) := box27686_23_gram2100_leftRows.map Grid.ofRows
private theorem box27686_23_gram2100_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2100_run0 0 0 1 10 (105745263104631) false = box27686_23_gram2100_left := by decide +kernel

private def box27686_23_gram2100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2100_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram2100_right : Option (Grid 12) := box27686_23_gram2100_rightRows.map Grid.ofRows
private theorem box27686_23_gram2100_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2100_run0 0 0 1 10 (105745263104631) true = box27686_23_gram2100_right := by decide +kernel

private def box27686_23_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2100_left.bind (run row27686Orientation.signs 8 0x43909830403143a7807387a1a471a371))).map Grid.toRows)
private def box27686_23_gram2101_run0 : Option (Grid 12) := box27686_23_gram2101_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2101_run0_eq : (box27686_23_gram2100_left.bind (run row27686Orientation.signs 8 0x43909830403143a7807387a1a471a371)) = box27686_23_gram2101_run0 := by decide +kernel

private theorem box27686_23_gram2101_run : box27686_23_gram2100_left.bind (run row27686Orientation.signs 8 0x43909830403143a7807387a1a471a371) = box27686_23_gram2101_run0 :=
  box27686_23_gram2101_run0_eq

private def box27686_23_gram2101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2101_run0 0 0 1 7 (-33035503613817) false).map Grid.toRows)
private def box27686_23_gram2101_left : Option (Grid 12) := box27686_23_gram2101_leftRows.map Grid.ofRows
private theorem box27686_23_gram2101_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2101_run0 0 0 1 7 (-33035503613817) false = box27686_23_gram2101_left := by decide +kernel

private def box27686_23_gram2101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2101_run0 0 0 1 7 (-33035503613817) true).map Grid.toRows)
private def box27686_23_gram2101_right : Option (Grid 12) := box27686_23_gram2101_rightRows.map Grid.ofRows
private theorem box27686_23_gram2101_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2101_run0 0 0 1 7 (-33035503613817) true = box27686_23_gram2101_right := by decide +kernel

private def box27686_23_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2101_left.bind (run row27686Orientation.signs 32 0x87a19840b08381738073b792769287a184a092a08490a940b3988173615252a1a27152714051974197315031984021309143904354715371403184a084903270983084a743a732a7a983a073807390435043a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram2102_run0 : Option (Grid 12) := box27686_23_gram2102_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2102_run0_eq : (box27686_23_gram2101_left.bind (run row27686Orientation.signs 32 0x87a19840b08381738073b792769287a184a092a08490a940b3988173615252a1a27152714051974197315031984021309143904354715371403184a084903270983084a743a732a7a983a073807390435043a07287a175a1a471a37143717031)) = box27686_23_gram2102_run0 := by decide +kernel

private def box27686_23_gram2102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2102_run0.bind (run row27686Orientation.signs 16 0x87a19840b08381738073b792769287a184a092a08490a940b3988173615252a1))).map Grid.toRows)
private def box27686_23_gram2102_run32 : Option (Grid 12) := box27686_23_gram2102_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2102_run32_eq : (box27686_23_gram2102_run0.bind (run row27686Orientation.signs 16 0x87a19840b08381738073b792769287a184a092a08490a940b3988173615252a1)) = box27686_23_gram2102_run32 := by decide +kernel

private theorem box27686_23_gram2102_run : box27686_23_gram2101_left.bind (run row27686Orientation.signs 48 0x87a19840b08381738073b792769287a184a092a08490a940b3988173615252a1a27152714051974197315031984021309143904354715371403184a084903270983084a743a732a7a983a073807390435043a07287a175a1a471a37143717031) = box27686_23_gram2102_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x87a19840b08381738073b792769287a184a092a08490a940b3988173615252a1a27152714051974197315031984021309143904354715371403184a084903270983084a743a732a7a983a073807390435043a07287a175a1a471a37143717031 box27686_23_gram2102_run0_eq (box27686_23_gram2102_run32_eq)

private def box27686_23_gram2102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2102_run32 0 0 3 7 (119449791457495) false).map Grid.toRows)
private def box27686_23_gram2102_left : Option (Grid 12) := box27686_23_gram2102_leftRows.map Grid.ofRows
private theorem box27686_23_gram2102_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2102_run32 0 0 3 7 (119449791457495) false = box27686_23_gram2102_left := by decide +kernel

private def box27686_23_gram2102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2102_run32 0 0 3 7 (119449791457495) true).map Grid.toRows)
private def box27686_23_gram2102_right : Option (Grid 12) := box27686_23_gram2102_rightRows.map Grid.ofRows
private theorem box27686_23_gram2102_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2102_run32 0 0 3 7 (119449791457495) true = box27686_23_gram2102_right := by decide +kernel

private def box27686_23_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2102_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b281762182a02130b597b197b792615252a1b781a27152719541973192a0b1a021a03270a940b740b09832a7b197a9839783a073807391439043a072a37143717031))).map Grid.toRows)
private def box27686_23_gram2103_run0 : Option (Grid 12) := box27686_23_gram2103_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2103_run0_eq : (box27686_23_gram2102_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b281762182a02130b597b197b792615252a1b781a27152719541973192a0b1a021a03270a940b740b09832a7b197a9839783a073807391439043a072a37143717031)) = box27686_23_gram2103_run0 := by decide +kernel

private def box27686_23_gram2103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2103_run0.bind (run row27686Orientation.signs 5 0x21b66175b265b562b281))).map Grid.toRows)
private def box27686_23_gram2103_run32 : Option (Grid 12) := box27686_23_gram2103_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2103_run32_eq : (box27686_23_gram2103_run0.bind (run row27686Orientation.signs 5 0x21b66175b265b562b281)) = box27686_23_gram2103_run32 := by decide +kernel

private theorem box27686_23_gram2103_run : box27686_23_gram2102_left.bind (run row27686Orientation.signs 37 0x21b66175b265b562b281762182a02130b597b197b792615252a1b781a27152719541973192a0b1a021a03270a940b740b09832a7b197a9839783a073807391439043a072a37143717031) = box27686_23_gram2103_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b66175b265b562b281762182a02130b597b197b792615252a1b781a27152719541973192a0b1a021a03270a940b740b09832a7b197a9839783a073807391439043a072a37143717031 box27686_23_gram2103_run0_eq (box27686_23_gram2103_run32_eq)

def box27686_23_gram2103 : Tree 12 := .close 37 0x21b66175b265b562b281762182a02130b597b197b792615252a1b781a27152719541973192a0b1a021a03270a940b740b09832a7b197a9839783a073807391439043a072a37143717031
private theorem box27686_23_gram2103_checked : box27686_23_gram2103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2102_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2103_run (by decide +kernel)

private def box27686_23_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2102_right.bind (run row27686Orientation.signs 32 0x762176806180213086b996b861b860b8b098b197b1769675617597838673807360739843b792b062635287a152a1b781b2815271954192317621602184a092a082a0b1a03270b74021306320b09843a732a7b1978173a073807376929672a0726072a3716371537197317031))).map Grid.toRows)
private def box27686_23_gram2104_run0 : Option (Grid 12) := box27686_23_gram2104_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2104_run0_eq : (box27686_23_gram2102_right.bind (run row27686Orientation.signs 32 0x762176806180213086b996b861b860b8b098b197b1769675617597838673807360739843b792b062635287a152a1b781b2815271954192317621602184a092a082a0b1a03270b74021306320b09843a732a7b1978173a073807376929672a0726072a3716371537197317031)) = box27686_23_gram2104_run0 := by decide +kernel

private def box27686_23_gram2104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2104_run0.bind (run row27686Orientation.signs 22 0x762176806180213086b996b861b860b8b098b197b1769675617597838673807360739843b792b062635287a1))).map Grid.toRows)
private def box27686_23_gram2104_run32 : Option (Grid 12) := box27686_23_gram2104_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2104_run32_eq : (box27686_23_gram2104_run0.bind (run row27686Orientation.signs 22 0x762176806180213086b996b861b860b8b098b197b1769675617597838673807360739843b792b062635287a1)) = box27686_23_gram2104_run32 := by decide +kernel

private theorem box27686_23_gram2104_run : box27686_23_gram2102_right.bind (run row27686Orientation.signs 54 0x762176806180213086b996b861b860b8b098b197b1769675617597838673807360739843b792b062635287a152a1b781b2815271954192317621602184a092a082a0b1a03270b74021306320b09843a732a7b1978173a073807376929672a0726072a3716371537197317031) = box27686_23_gram2104_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x762176806180213086b996b861b860b8b098b197b1769675617597838673807360739843b792b062635287a152a1b781b2815271954192317621602184a092a082a0b1a03270b74021306320b09843a732a7b1978173a073807376929672a0726072a3716371537197317031 box27686_23_gram2104_run0_eq (box27686_23_gram2104_run32_eq)

def box27686_23_gram2104 : Tree 12 := .close 54 0x762176806180213086b996b861b860b8b098b197b1769675617597838673807360739843b792b062635287a152a1b781b2815271954192317621602184a092a082a0b1a03270b74021306320b09843a732a7b1978173a073807376929672a0726072a3716371537197317031
private theorem box27686_23_gram2104_checked : box27686_23_gram2104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2102_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2104_run (by decide +kernel)

def box27686_23_gram2102 : Tree 12 := .split 48 0x87a19840b08381738073b792769287a184a092a08490a940b3988173615252a1a27152714051974197315031984021309143904354715371403184a084903270983084a743a732a7a983a073807390435043a07287a175a1a471a37143717031 3 7 (119449791457495) box27686_23_gram2103 box27686_23_gram2104
private theorem box27686_23_gram2102_checked : box27686_23_gram2102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2101_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2102_run box27686_23_gram2102_left_eq box27686_23_gram2102_right_eq box27686_23_gram2103_checked box27686_23_gram2104_checked

private def box27686_23_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2101_right.bind (run row27686Orientation.signs 32 0x98b6967586719741762186b996b896758675617586736352762198a021306320321021a7857376929672615252a1a971957185715371a271527197319231602192a021306120321032a721a7a974a983a073807391439043a072607275a1a37163714371a2717651974197317031))).map Grid.toRows)
private def box27686_23_gram2105_run0 : Option (Grid 12) := box27686_23_gram2105_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2105_run0_eq : (box27686_23_gram2101_right.bind (run row27686Orientation.signs 32 0x98b6967586719741762186b996b896758675617586736352762198a021306320321021a7857376929672615252a1a971957185715371a271527197319231602192a021306120321032a721a7a974a983a073807391439043a072607275a1a37163714371a2717651974197317031)) = box27686_23_gram2105_run0 := by decide +kernel

private def box27686_23_gram2105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2105_run0.bind (run row27686Orientation.signs 23 0x98b6967586719741762186b996b896758675617586736352762198a021306320321021a7857376929672615252a1))).map Grid.toRows)
private def box27686_23_gram2105_run32 : Option (Grid 12) := box27686_23_gram2105_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2105_run32_eq : (box27686_23_gram2105_run0.bind (run row27686Orientation.signs 23 0x98b6967586719741762186b996b896758675617586736352762198a021306320321021a7857376929672615252a1)) = box27686_23_gram2105_run32 := by decide +kernel

private theorem box27686_23_gram2105_run : box27686_23_gram2101_right.bind (run row27686Orientation.signs 55 0x98b6967586719741762186b996b896758675617586736352762198a021306320321021a7857376929672615252a1a971957185715371a271527197319231602192a021306120321032a721a7a974a983a073807391439043a072607275a1a37163714371a2717651974197317031) = box27686_23_gram2105_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b6967586719741762186b996b896758675617586736352762198a021306320321021a7857376929672615252a1a971957185715371a271527197319231602192a021306120321032a721a7a974a983a073807391439043a072607275a1a37163714371a2717651974197317031 box27686_23_gram2105_run0_eq (box27686_23_gram2105_run32_eq)

def box27686_23_gram2105 : Tree 12 := .close 55 0x98b6967586719741762186b996b896758675617586736352762198a021306320321021a7857376929672615252a1a971957185715371a271527197319231602192a021306120321032a721a7a974a983a073807391439043a072607275a1a37163714371a2717651974197317031
private theorem box27686_23_gram2105_checked : box27686_23_gram2105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2101_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2105_run (by decide +kernel)

def box27686_23_gram2101 : Tree 12 := .split 8 0x43909830403143a7807387a1a471a371 1 7 (-33035503613817) box27686_23_gram2102 box27686_23_gram2105
private theorem box27686_23_gram2101_checked : box27686_23_gram2101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2100_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2101_run box27686_23_gram2101_left_eq box27686_23_gram2101_right_eq box27686_23_gram2102_checked box27686_23_gram2105_checked

private def box27686_23_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2100_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176212130321032a7617587a39753a3727621a3212130321021a7615252a19571a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram2106_run0 : Option (Grid 12) := box27686_23_gram2106_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2106_run0_eq : (box27686_23_gram2100_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176212130321032a7617587a39753a3727621a3212130321021a7615252a19571a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371)) = box27686_23_gram2106_run0 := by decide +kernel

private def box27686_23_gram2106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2106_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718671762121303210))).map Grid.toRows)
private def box27686_23_gram2106_run32 : Option (Grid 12) := box27686_23_gram2106_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2106_run32_eq : (box27686_23_gram2106_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718671762121303210)) = box27686_23_gram2106_run32 := by decide +kernel

private theorem box27686_23_gram2106_run : box27686_23_gram2100_right.bind (run row27686Orientation.signs 40 0x86b996b898b69671867176212130321032a7617587a39753a3727621a3212130321021a7615252a19571a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371) = box27686_23_gram2106_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69671867176212130321032a7617587a39753a3727621a3212130321021a7615252a19571a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371 box27686_23_gram2106_run0_eq (box27686_23_gram2106_run32_eq)

def box27686_23_gram2106 : Tree 12 := .close 40 0x86b996b898b69671867176212130321032a7617587a39753a3727621a3212130321021a7615252a19571a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371
private theorem box27686_23_gram2106_checked : box27686_23_gram2106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2100_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2106_run (by decide +kernel)

def box27686_23_gram2100 : Tree 12 := .split 6 0x2130327032a787a3a3717031 1 10 (105745263104631) box27686_23_gram2101 box27686_23_gram2106
private theorem box27686_23_gram2100_checked : box27686_23_gram2100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2099_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2100_run box27686_23_gram2100_left_eq box27686_23_gram2100_right_eq box27686_23_gram2101_checked box27686_23_gram2106_checked

private def box27686_23_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2099_right.bind (run row27686Orientation.signs 19 0x213032109741973121303210914321303210213032109043213032a75043a371437187317031))).map Grid.toRows)
private def box27686_23_gram2107_run0 : Option (Grid 12) := box27686_23_gram2107_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2107_run0_eq : (box27686_23_gram2099_right.bind (run row27686Orientation.signs 19 0x213032109741973121303210914321303210213032109043213032a75043a371437187317031)) = box27686_23_gram2107_run0 := by decide +kernel

private theorem box27686_23_gram2107_run : box27686_23_gram2099_right.bind (run row27686Orientation.signs 19 0x213032109741973121303210914321303210213032109043213032a75043a371437187317031) = box27686_23_gram2107_run0 :=
  box27686_23_gram2107_run0_eq

private def box27686_23_gram2107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2107_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram2107_left : Option (Grid 12) := box27686_23_gram2107_leftRows.map Grid.ofRows
private theorem box27686_23_gram2107_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2107_run0 0 0 1 10 (105745263104631) false = box27686_23_gram2107_left := by decide +kernel

private def box27686_23_gram2107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2107_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram2107_right : Option (Grid 12) := box27686_23_gram2107_rightRows.map Grid.ofRows
private theorem box27686_23_gram2107_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2107_run0 0 0 1 10 (105745263104631) true = box27686_23_gram2107_right := by decide +kernel

private def box27686_23_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2107_left.bind (run row27686Orientation.signs 31 0x60826072768160818271826186b996b896758675617585a186717621983061a58573807387a1957153717051a621817376a2615287a175a182a152a1a271))).map Grid.toRows)
private def box27686_23_gram2108_run0 : Option (Grid 12) := box27686_23_gram2108_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2108_run0_eq : (box27686_23_gram2107_left.bind (run row27686Orientation.signs 31 0x60826072768160818271826186b996b896758675617585a186717621983061a58573807387a1957153717051a621817376a2615287a175a182a152a1a271)) = box27686_23_gram2108_run0 := by decide +kernel

private theorem box27686_23_gram2108_run : box27686_23_gram2107_left.bind (run row27686Orientation.signs 31 0x60826072768160818271826186b996b896758675617585a186717621983061a58573807387a1957153717051a621817376a2615287a175a182a152a1a271) = box27686_23_gram2108_run0 :=
  box27686_23_gram2108_run0_eq

def box27686_23_gram2108 : Tree 12 := .close 31 0x60826072768160818271826186b996b896758675617585a186717621983061a58573807387a1957153717051a621817376a2615287a175a182a152a1a271
private theorem box27686_23_gram2108_checked : box27686_23_gram2108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2107_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2108_run (by decide +kernel)

private def box27686_23_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2107_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_23_gram2109_run0 : Option (Grid 12) := box27686_23_gram2109_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2109_run0_eq : (box27686_23_gram2107_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_23_gram2109_run0 := by decide +kernel

private theorem box27686_23_gram2109_run : box27686_23_gram2107_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_23_gram2109_run0 :=
  box27686_23_gram2109_run0_eq

def box27686_23_gram2109 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_23_gram2109_checked : box27686_23_gram2109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2107_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2109_run (by decide +kernel)

def box27686_23_gram2107 : Tree 12 := .split 19 0x213032109741973121303210914321303210213032109043213032a75043a371437187317031 1 10 (105745263104631) box27686_23_gram2108 box27686_23_gram2109
private theorem box27686_23_gram2107_checked : box27686_23_gram2107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2099_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2107_run box27686_23_gram2107_left_eq box27686_23_gram2107_right_eq box27686_23_gram2108_checked box27686_23_gram2109_checked

def box27686_23_gram2099 : Tree 12 := .split 0 0x0 3 7 (125367879628442) box27686_23_gram2100 box27686_23_gram2107
private theorem box27686_23_gram2099_checked : box27686_23_gram2099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2089_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2099_run box27686_23_gram2099_left_eq box27686_23_gram2099_right_eq box27686_23_gram2100_checked box27686_23_gram2107_checked

def box27686_23_gram2089 : Tree 12 := .split 2 0xa27375a1 1 7 (-40029183725172) box27686_23_gram2090 box27686_23_gram2099
theorem box27686_23_gram2089_checked : box27686_23_gram2089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2071_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2089_run box27686_23_gram2089_left_eq box27686_23_gram2089_right_eq box27686_23_gram2090_checked box27686_23_gram2099_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
