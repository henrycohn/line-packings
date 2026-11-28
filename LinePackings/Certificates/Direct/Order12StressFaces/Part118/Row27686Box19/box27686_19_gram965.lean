module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram953_right.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
private def box27686_19_gram965_run0 : Option (Grid 12) := box27686_19_gram965_run0Rows.map Grid.ofRows
private theorem box27686_19_gram965_run0_eq : (box27686_19_gram953_right.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_19_gram965_run0 := by decide +kernel

private theorem box27686_19_gram965_run : box27686_19_gram953_right.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_19_gram965_run0 :=
  box27686_19_gram965_run0_eq

private def box27686_19_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram965_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram965_left : Option (Grid 12) := box27686_19_gram965_leftRows.map Grid.ofRows
private theorem box27686_19_gram965_left_eq : splitChild? row27686Orientation.signs box27686_19_gram965_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram965_left := by decide +kernel

private def box27686_19_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram965_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram965_right : Option (Grid 12) := box27686_19_gram965_rightRows.map Grid.ofRows
private theorem box27686_19_gram965_right_eq : splitChild? row27686Orientation.signs box27686_19_gram965_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram965_right := by decide +kernel

private def box27686_19_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram965_left.bind (run row27686Orientation.signs 20 0x984084a081939840403184a0914343714031327084a743a7a0738073a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram966_run0 : Option (Grid 12) := box27686_19_gram966_run0Rows.map Grid.ofRows
private theorem box27686_19_gram966_run0_eq : (box27686_19_gram965_left.bind (run row27686Orientation.signs 20 0x984084a081939840403184a0914343714031327084a743a7a0738073a07287a1a471a37143717031)) = box27686_19_gram966_run0 := by decide +kernel

private theorem box27686_19_gram966_run : box27686_19_gram965_left.bind (run row27686Orientation.signs 20 0x984084a081939840403184a0914343714031327084a743a7a0738073a07287a1a471a37143717031) = box27686_19_gram966_run0 :=
  box27686_19_gram966_run0_eq

private def box27686_19_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram966_run0 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram966_left : Option (Grid 12) := box27686_19_gram966_leftRows.map Grid.ofRows
private theorem box27686_19_gram966_left_eq : splitChild? row27686Orientation.signs box27686_19_gram966_run0 0 0 1 10 (104195473702612) false = box27686_19_gram966_left := by decide +kernel

private def box27686_19_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram966_run0 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram966_right : Option (Grid 12) := box27686_19_gram966_rightRows.map Grid.ofRows
private theorem box27686_19_gram966_right_eq : splitChild? row27686Orientation.signs box27686_19_gram966_run0 0 0 1 10 (104195473702612) true = box27686_19_gram966_right := by decide +kernel

private def box27686_19_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram966_left.bind (run row27686Orientation.signs 32 0xb1848193917384719031849091749783807387a19031819391739174978387a18193b18391737653b3989174978387a19840b79381939173b39891749783637287a184719840819391738490984091749783807387a184715341819354719174978387a175a184a1a471))).map Grid.toRows)
private def box27686_19_gram967_run0 : Option (Grid 12) := box27686_19_gram967_run0Rows.map Grid.ofRows
private theorem box27686_19_gram967_run0_eq : (box27686_19_gram966_left.bind (run row27686Orientation.signs 32 0xb1848193917384719031849091749783807387a19031819391739174978387a18193b18391737653b3989174978387a19840b79381939173b39891749783637287a184719840819391738490984091749783807387a184715341819354719174978387a175a184a1a471)) = box27686_19_gram967_run0 := by decide +kernel

private def box27686_19_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram967_run0.bind (run row27686Orientation.signs 21 0xb1848193917384719031849091749783807387a19031819391739174978387a18193b18391737653b398))).map Grid.toRows)
private def box27686_19_gram967_run32 : Option (Grid 12) := box27686_19_gram967_run32Rows.map Grid.ofRows
private theorem box27686_19_gram967_run32_eq : (box27686_19_gram967_run0.bind (run row27686Orientation.signs 21 0xb1848193917384719031849091749783807387a19031819391739174978387a18193b18391737653b398)) = box27686_19_gram967_run32 := by decide +kernel

private theorem box27686_19_gram967_run : box27686_19_gram966_left.bind (run row27686Orientation.signs 53 0xb1848193917384719031849091749783807387a19031819391739174978387a18193b18391737653b3989174978387a19840b79381939173b39891749783637287a184719840819391738490984091749783807387a184715341819354719174978387a175a184a1a471) = box27686_19_gram967_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb1848193917384719031849091749783807387a19031819391739174978387a18193b18391737653b3989174978387a19840b79381939173b39891749783637287a184719840819391738490984091749783807387a184715341819354719174978387a175a184a1a471 box27686_19_gram967_run0_eq (box27686_19_gram967_run32_eq)

private def box27686_19_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram967_run32 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram967_left : Option (Grid 12) := box27686_19_gram967_leftRows.map Grid.ofRows
private theorem box27686_19_gram967_left_eq : splitChild? row27686Orientation.signs box27686_19_gram967_run32 0 0 3 7 (82590452853486) false = box27686_19_gram967_left := by decide +kernel

private def box27686_19_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram967_run32 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram967_right : Option (Grid 12) := box27686_19_gram967_rightRows.map Grid.ofRows
private theorem box27686_19_gram967_right_eq : splitChild? row27686Orientation.signs box27686_19_gram967_run32 0 0 3 7 (82590452853486) true = box27686_19_gram967_right := by decide +kernel

private def box27686_19_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram967_left.bind (run row27686Orientation.signs 32 0x52b652868675826585738273763287a1857186b963b996b8b398b597b29796a586a5a97481939173a65376536352b781957185719541973192a032709840b198b197b184a974917484938193a98397838573a273527391738173a0738073637287a1b781a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram968_run0 : Option (Grid 12) := box27686_19_gram968_run0Rows.map Grid.ofRows
private theorem box27686_19_gram968_run0_eq : (box27686_19_gram967_left.bind (run row27686Orientation.signs 32 0x52b652868675826585738273763287a1857186b963b996b8b398b597b29796a586a5a97481939173a65376536352b781957185719541973192a032709840b198b197b184a974917484938193a98397838573a273527391738173a0738073637287a1b781a3715371437170313270)) = box27686_19_gram968_run0 := by decide +kernel

private def box27686_19_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram968_run0.bind (run row27686Orientation.signs 23 0x52b652868675826585738273763287a1857186b963b996b8b398b597b29796a586a5a97481939173a65376536352))).map Grid.toRows)
private def box27686_19_gram968_run32 : Option (Grid 12) := box27686_19_gram968_run32Rows.map Grid.ofRows
private theorem box27686_19_gram968_run32_eq : (box27686_19_gram968_run0.bind (run row27686Orientation.signs 23 0x52b652868675826585738273763287a1857186b963b996b8b398b597b29796a586a5a97481939173a65376536352)) = box27686_19_gram968_run32 := by decide +kernel

private theorem box27686_19_gram968_run : box27686_19_gram967_left.bind (run row27686Orientation.signs 55 0x52b652868675826585738273763287a1857186b963b996b8b398b597b29796a586a5a97481939173a65376536352b781957185719541973192a032709840b198b197b184a974917484938193a98397838573a273527391738173a0738073637287a1b781a3715371437170313270) = box27686_19_gram968_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b652868675826585738273763287a1857186b963b996b8b398b597b29796a586a5a97481939173a65376536352b781957185719541973192a032709840b198b197b184a974917484938193a98397838573a273527391738173a0738073637287a1b781a3715371437170313270 box27686_19_gram968_run0_eq (box27686_19_gram968_run32_eq)

def box27686_19_gram968 : Tree 12 := .close 55 0x52b652868675826585738273763287a1857186b963b996b8b398b597b29796a586a5a97481939173a65376536352b781957185719541973192a032709840b198b197b184a974917484938193a98397838573a273527391738173a0738073637287a1b781a3715371437170313270
private theorem box27686_19_gram968_checked : box27686_19_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram967_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram968_run (by decide +kernel)

private def box27686_19_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram967_right.bind (run row27686Orientation.signs 32 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471954153419731903192a0849032709840b198b197b184a974917484938193a9839783a27391738173a0738073a07287a1b781a371537143719731703132709840))).map Grid.toRows)
private def box27686_19_gram969_run0 : Option (Grid 12) := box27686_19_gram969_run0Rows.map Grid.ofRows
private theorem box27686_19_gram969_run0_eq : (box27686_19_gram967_right.bind (run row27686Orientation.signs 32 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471954153419731903192a0849032709840b198b197b184a974917484938193a9839783a27391738173a0738073a07287a1b781a371537143719731703132709840)) = box27686_19_gram969_run0 := by decide +kernel

private def box27686_19_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram969_run0.bind (run row27686Orientation.signs 32 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471))).map Grid.toRows)
private def box27686_19_gram969_run32 : Option (Grid 12) := box27686_19_gram969_run32Rows.map Grid.ofRows
private theorem box27686_19_gram969_run32_eq : (box27686_19_gram969_run0.bind (run row27686Orientation.signs 32 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471)) = box27686_19_gram969_run32 := by decide +kernel

private def box27686_19_gram969_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram969_run32.bind (run row27686Orientation.signs 13 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265))).map Grid.toRows)
private def box27686_19_gram969_run64 : Option (Grid 12) := box27686_19_gram969_run64Rows.map Grid.ofRows
private theorem box27686_19_gram969_run64_eq : (box27686_19_gram969_run32.bind (run row27686Orientation.signs 13 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265)) = box27686_19_gram969_run64 := by decide +kernel

private theorem box27686_19_gram969_run : box27686_19_gram967_right.bind (run row27686Orientation.signs 77 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471954153419731903192a0849032709840b198b197b184a974917484938193a9839783a27391738173a0738073a07287a1b781a371537143719731703132709840) = box27686_19_gram969_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471954153419731903192a0849032709840b198b197b184a974917484938193a9839783a27391738173a0738073a07287a1b781a371537143719731703132709840 box27686_19_gram969_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471 box27686_19_gram969_run32_eq (box27686_19_gram969_run64_eq))

def box27686_19_gram969 : Tree 12 := .close 77 0x81b2b182b1626152b28182b992b8b297b19752b661a5a685b265917481939783827391738173b79287a1b78185718541973192a084909840b597b297b197917481939783a2735273917381732173807387a1b781408195718471954153419731903192a0849032709840b198b197b184a974917484938193a9839783a27391738173a0738073a07287a1b781a371537143719731703132709840
private theorem box27686_19_gram969_checked : box27686_19_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram967_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram969_run (by decide +kernel)

def box27686_19_gram967 : Tree 12 := .split 53 0xb1848193917384719031849091749783807387a19031819391739174978387a18193b18391737653b3989174978387a19840b79381939173b39891749783637287a184719840819391738490984091749783807387a184715341819354719174978387a175a184a1a471 3 7 (82590452853486) box27686_19_gram968 box27686_19_gram969
private theorem box27686_19_gram967_checked : box27686_19_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram966_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram967_run box27686_19_gram967_left_eq box27686_19_gram967_right_eq box27686_19_gram968_checked box27686_19_gram969_checked

private def box27686_19_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram966_right.bind (run row27686Orientation.signs 6 0x547143a787a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram970_run0 : Option (Grid 12) := box27686_19_gram970_run0Rows.map Grid.ofRows
private theorem box27686_19_gram970_run0_eq : (box27686_19_gram966_right.bind (run row27686Orientation.signs 6 0x547143a787a175a1a471a371)) = box27686_19_gram970_run0 := by decide +kernel

private theorem box27686_19_gram970_run : box27686_19_gram966_right.bind (run row27686Orientation.signs 6 0x547143a787a175a1a471a371) = box27686_19_gram970_run0 :=
  box27686_19_gram970_run0_eq

private def box27686_19_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram970_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram970_left : Option (Grid 12) := box27686_19_gram970_leftRows.map Grid.ofRows
private theorem box27686_19_gram970_left_eq : splitChild? row27686Orientation.signs box27686_19_gram970_run0 0 0 3 7 (82590452853486) false = box27686_19_gram970_left := by decide +kernel

private def box27686_19_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram970_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram970_right : Option (Grid 12) := box27686_19_gram970_rightRows.map Grid.ofRows
private theorem box27686_19_gram970_right_eq : splitChild? row27686Orientation.signs box27686_19_gram970_run0 0 0 3 7 (82590452853486) true = box27686_19_gram970_right := by decide +kernel

private def box27686_19_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram970_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b886756175857387a19671854186217621984061a58493819397838273217380739753a65376539143635287a184719541403184a03270632043a787a381935273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram971_run0 : Option (Grid 12) := box27686_19_gram971_run0Rows.map Grid.ofRows
private theorem box27686_19_gram971_run0_eq : (box27686_19_gram970_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b886756175857387a19671854186217621984061a58493819397838273217380739753a65376539143635287a184719541403184a03270632043a787a381935273a07380739143a0726072a3715371437170313270)) = box27686_19_gram971_run0 := by decide +kernel

private def box27686_19_gram971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram971_run0.bind (run row27686Orientation.signs 20 0x6082807260727681608186718261762186b996b886756175857387a19671854186217621984061a5))).map Grid.toRows)
private def box27686_19_gram971_run32 : Option (Grid 12) := box27686_19_gram971_run32Rows.map Grid.ofRows
private theorem box27686_19_gram971_run32_eq : (box27686_19_gram971_run0.bind (run row27686Orientation.signs 20 0x6082807260727681608186718261762186b996b886756175857387a19671854186217621984061a5)) = box27686_19_gram971_run32 := by decide +kernel

private theorem box27686_19_gram971_run : box27686_19_gram970_left.bind (run row27686Orientation.signs 52 0x6082807260727681608186718261762186b996b886756175857387a19671854186217621984061a58493819397838273217380739753a65376539143635287a184719541403184a03270632043a787a381935273a07380739143a0726072a3715371437170313270) = box27686_19_gram971_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6082807260727681608186718261762186b996b886756175857387a19671854186217621984061a58493819397838273217380739753a65376539143635287a184719541403184a03270632043a787a381935273a07380739143a0726072a3715371437170313270 box27686_19_gram971_run0_eq (box27686_19_gram971_run32_eq)

def box27686_19_gram971 : Tree 12 := .close 52 0x6082807260727681608186718261762186b996b886756175857387a19671854186217621984061a58493819397838273217380739753a65376539143635287a184719541403184a03270632043a787a381935273a07380739143a0726072a3715371437170313270
private theorem box27686_19_gram971_checked : box27686_19_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram970_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram971_run (by decide +kernel)

private def box27686_19_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram970_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375967186717621984096b861a595718471a6218621984061a59783827380739753a6537653635287a1954184a0632084938193a2735273217380739143327043a7a0736072a37153717031))).map Grid.toRows)
private def box27686_19_gram972_run0 : Option (Grid 12) := box27686_19_gram972_run0Rows.map Grid.ofRows
private theorem box27686_19_gram972_run0_eq : (box27686_19_gram970_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375967186717621984096b861a595718471a6218621984061a59783827380739753a6537653635287a1954184a0632084938193a2735273217380739143327043a7a0736072a37153717031)) = box27686_19_gram972_run0 := by decide +kernel

private def box27686_19_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram972_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696756375967186717621984096b8))).map Grid.toRows)
private def box27686_19_gram972_run32 : Option (Grid 12) := box27686_19_gram972_run32Rows.map Grid.ofRows
private theorem box27686_19_gram972_run32_eq : (box27686_19_gram972_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696756375967186717621984096b8)) = box27686_19_gram972_run32 := by decide +kernel

private theorem box27686_19_gram972_run : box27686_19_gram970_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b696756375967186717621984096b861a595718471a6218621984061a59783827380739753a6537653635287a1954184a0632084938193a2735273217380739143327043a7a0736072a37153717031) = box27686_19_gram972_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b696756375967186717621984096b861a595718471a6218621984061a59783827380739753a6537653635287a1954184a0632084938193a2735273217380739143327043a7a0736072a37153717031 box27686_19_gram972_run0_eq (box27686_19_gram972_run32_eq)

def box27686_19_gram972 : Tree 12 := .close 43 0x63b996b8b39898b696756375967186717621984096b861a595718471a6218621984061a59783827380739753a6537653635287a1954184a0632084938193a2735273217380739143327043a7a0736072a37153717031
private theorem box27686_19_gram972_checked : box27686_19_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram970_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram972_run (by decide +kernel)

def box27686_19_gram970 : Tree 12 := .split 6 0x547143a787a175a1a471a371 3 7 (82590452853486) box27686_19_gram971 box27686_19_gram972
private theorem box27686_19_gram970_checked : box27686_19_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram966_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram970_run box27686_19_gram970_left_eq box27686_19_gram970_right_eq box27686_19_gram971_checked box27686_19_gram972_checked

def box27686_19_gram966 : Tree 12 := .split 20 0x984084a081939840403184a0914343714031327084a743a7a0738073a07287a1a471a37143717031 1 10 (104195473702612) box27686_19_gram967 box27686_19_gram970
private theorem box27686_19_gram966_checked : box27686_19_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram965_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram966_run box27686_19_gram966_left_eq box27686_19_gram966_right_eq box27686_19_gram967_checked box27686_19_gram970_checked

private def box27686_19_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram965_right.bind (run row27686Orientation.signs 3 0x327054717031))).map Grid.toRows)
private def box27686_19_gram973_run0 : Option (Grid 12) := box27686_19_gram973_run0Rows.map Grid.ofRows
private theorem box27686_19_gram973_run0_eq : (box27686_19_gram965_right.bind (run row27686Orientation.signs 3 0x327054717031)) = box27686_19_gram973_run0 := by decide +kernel

private theorem box27686_19_gram973_run : box27686_19_gram965_right.bind (run row27686Orientation.signs 3 0x327054717031) = box27686_19_gram973_run0 :=
  box27686_19_gram973_run0_eq

private def box27686_19_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram973_run0 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram973_left : Option (Grid 12) := box27686_19_gram973_leftRows.map Grid.ofRows
private theorem box27686_19_gram973_left_eq : splitChild? row27686Orientation.signs box27686_19_gram973_run0 0 0 1 10 (104195473702612) false = box27686_19_gram973_left := by decide +kernel

private def box27686_19_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram973_run0 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram973_right : Option (Grid 12) := box27686_19_gram973_rightRows.map Grid.ofRows
private theorem box27686_19_gram973_right_eq : splitChild? row27686Orientation.signs box27686_19_gram973_run0 0 0 1 10 (104195473702612) true = box27686_19_gram973_right := by decide +kernel

private def box27686_19_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram973_left.bind (run row27686Orientation.signs 6 0x6320607287a175a154a1a471))).map Grid.toRows)
private def box27686_19_gram974_run0 : Option (Grid 12) := box27686_19_gram974_run0Rows.map Grid.ofRows
private theorem box27686_19_gram974_run0_eq : (box27686_19_gram973_left.bind (run row27686Orientation.signs 6 0x6320607287a175a154a1a471)) = box27686_19_gram974_run0 := by decide +kernel

private theorem box27686_19_gram974_run : box27686_19_gram973_left.bind (run row27686Orientation.signs 6 0x6320607287a175a154a1a471) = box27686_19_gram974_run0 :=
  box27686_19_gram974_run0_eq

private def box27686_19_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram974_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram974_left : Option (Grid 12) := box27686_19_gram974_leftRows.map Grid.ofRows
private theorem box27686_19_gram974_left_eq : splitChild? row27686Orientation.signs box27686_19_gram974_run0 0 0 3 7 (82590452853486) false = box27686_19_gram974_left := by decide +kernel

private def box27686_19_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram974_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram974_right : Option (Grid 12) := box27686_19_gram974_rightRows.map Grid.ofRows
private theorem box27686_19_gram974_right_eq : splitChild? row27686Orientation.signs box27686_19_gram974_run0 0 0 3 7 (82590452853486) true = box27686_19_gram974_right := by decide +kernel

private def box27686_19_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram974_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783967186717621984096b86175975387a184a1867195417621984084a761a5817321738073a65376539143635287a14051327043a7527381735073a37153717031))).map Grid.toRows)
private def box27686_19_gram975_run0 : Option (Grid 12) := box27686_19_gram975_run0Rows.map Grid.ofRows
private theorem box27686_19_gram975_run0_eq : (box27686_19_gram974_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783967186717621984096b86175975387a184a1867195417621984084a761a5817321738073a65376539143635287a14051327043a7527381735073a37153717031)) = box27686_19_gram975_run0 := by decide +kernel

private def box27686_19_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram975_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759783))).map Grid.toRows)
private def box27686_19_gram975_run32 : Option (Grid 12) := box27686_19_gram975_run32Rows.map Grid.ofRows
private theorem box27686_19_gram975_run32_eq : (box27686_19_gram975_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759783)) = box27686_19_gram975_run32 := by decide +kernel

private theorem box27686_19_gram975_run : box27686_19_gram974_left.bind (run row27686Orientation.signs 37 0x86b996b898b696759783967186717621984096b86175975387a184a1867195417621984084a761a5817321738073a65376539143635287a14051327043a7527381735073a37153717031) = box27686_19_gram975_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696759783967186717621984096b86175975387a184a1867195417621984084a761a5817321738073a65376539143635287a14051327043a7527381735073a37153717031 box27686_19_gram975_run0_eq (box27686_19_gram975_run32_eq)

def box27686_19_gram975 : Tree 12 := .close 37 0x86b996b898b696759783967186717621984096b86175975387a184a1867195417621984084a761a5817321738073a65376539143635287a14051327043a7527381735073a37153717031
private theorem box27686_19_gram975_checked : box27686_19_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram974_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram975_run (by decide +kernel)

private def box27686_19_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram974_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783967186717621984096b861758073975387a184a186719541762184a08490983061a5817321738073a65376539143635287a140515031327052738173a0735073a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram976_run0 : Option (Grid 12) := box27686_19_gram976_run0Rows.map Grid.ofRows
private theorem box27686_19_gram976_run0_eq : (box27686_19_gram974_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783967186717621984096b861758073975387a184a186719541762184a08490983061a5817321738073a65376539143635287a140515031327052738173a0735073a072a371537143717031)) = box27686_19_gram976_run0 := by decide +kernel

private def box27686_19_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram976_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696759783967186717621984096b8))).map Grid.toRows)
private def box27686_19_gram976_run32 : Option (Grid 12) := box27686_19_gram976_run32Rows.map Grid.ofRows
private theorem box27686_19_gram976_run32_eq : (box27686_19_gram976_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696759783967186717621984096b8)) = box27686_19_gram976_run32 := by decide +kernel

private theorem box27686_19_gram976_run : box27686_19_gram974_right.bind (run row27686Orientation.signs 42 0x86b996b898b696759783967186717621984096b861758073975387a184a186719541762184a08490983061a5817321738073a65376539143635287a140515031327052738173a0735073a072a371537143717031) = box27686_19_gram976_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696759783967186717621984096b861758073975387a184a186719541762184a08490983061a5817321738073a65376539143635287a140515031327052738173a0735073a072a371537143717031 box27686_19_gram976_run0_eq (box27686_19_gram976_run32_eq)

def box27686_19_gram976 : Tree 12 := .close 42 0x86b996b898b696759783967186717621984096b861758073975387a184a186719541762184a08490983061a5817321738073a65376539143635287a140515031327052738173a0735073a072a371537143717031
private theorem box27686_19_gram976_checked : box27686_19_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram974_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram976_run (by decide +kernel)

def box27686_19_gram974 : Tree 12 := .split 6 0x6320607287a175a154a1a471 3 7 (82590452853486) box27686_19_gram975 box27686_19_gram976
private theorem box27686_19_gram974_checked : box27686_19_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram973_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram974_run box27686_19_gram974_left_eq box27686_19_gram974_right_eq box27686_19_gram975_checked box27686_19_gram976_checked

private def box27686_19_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram973_right.bind (run row27686Orientation.signs 13 0x40515031632081735073607287a15371817387a175a154a1a471))).map Grid.toRows)
private def box27686_19_gram977_run0 : Option (Grid 12) := box27686_19_gram977_run0Rows.map Grid.ofRows
private theorem box27686_19_gram977_run0_eq : (box27686_19_gram973_right.bind (run row27686Orientation.signs 13 0x40515031632081735073607287a15371817387a175a154a1a471)) = box27686_19_gram977_run0 := by decide +kernel

private theorem box27686_19_gram977_run : box27686_19_gram973_right.bind (run row27686Orientation.signs 13 0x40515031632081735073607287a15371817387a175a154a1a471) = box27686_19_gram977_run0 :=
  box27686_19_gram977_run0_eq

private def box27686_19_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram977_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram977_left : Option (Grid 12) := box27686_19_gram977_leftRows.map Grid.ofRows
private theorem box27686_19_gram977_left_eq : splitChild? row27686Orientation.signs box27686_19_gram977_run0 0 0 3 7 (82590452853486) false = box27686_19_gram977_left := by decide +kernel

private def box27686_19_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram977_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram977_right : Option (Grid 12) := box27686_19_gram977_rightRows.map Grid.ofRows
private theorem box27686_19_gram977_right_eq : splitChild? row27686Orientation.signs box27686_19_gram977_run0 0 0 3 7 (82590452853486) true = box27686_19_gram977_right := by decide +kernel

private def box27686_19_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram977_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1967186717621984096b8867561758573817321738073975387a184a1867195418541762132a0984061a5a273817321738073a65376539143a072635287a184a1403184a032a084a743a7a27352738173a0738073a07287a1a371537170313270))).map Grid.toRows)
private def box27686_19_gram978_run0 : Option (Grid 12) := box27686_19_gram978_run0Rows.map Grid.ofRows
private theorem box27686_19_gram978_run0_eq : (box27686_19_gram977_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1967186717621984096b8867561758573817321738073975387a184a1867195418541762132a0984061a5a273817321738073a65376539143a072635287a184a1403184a032a084a743a7a27352738173a0738073a07287a1a371537170313270)) = box27686_19_gram978_run0 := by decide +kernel

private def box27686_19_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram978_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696756375978387a1967186717621984096b8867561758573817321738073975387a184a186719541))).map Grid.toRows)
private def box27686_19_gram978_run32 : Option (Grid 12) := box27686_19_gram978_run32Rows.map Grid.ofRows
private theorem box27686_19_gram978_run32_eq : (box27686_19_gram978_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696756375978387a1967186717621984096b8867561758573817321738073975387a184a186719541)) = box27686_19_gram978_run32 := by decide +kernel

private theorem box27686_19_gram978_run : box27686_19_gram977_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b696756375978387a1967186717621984096b8867561758573817321738073975387a184a1867195418541762132a0984061a5a273817321738073a65376539143a072635287a184a1403184a032a084a743a7a27352738173a0738073a07287a1a371537170313270) = box27686_19_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b696756375978387a1967186717621984096b8867561758573817321738073975387a184a1867195418541762132a0984061a5a273817321738073a65376539143a072635287a184a1403184a032a084a743a7a27352738173a0738073a07287a1a371537170313270 box27686_19_gram978_run0_eq (box27686_19_gram978_run32_eq)

def box27686_19_gram978 : Tree 12 := .close 56 0x63b996b8b39898b696756375978387a1967186717621984096b8867561758573817321738073975387a184a1867195418541762132a0984061a5a273817321738073a65376539143a072635287a184a1403184a032a084a743a7a27352738173a0738073a07287a1a371537170313270
private theorem box27686_19_gram978_checked : box27686_19_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram977_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram978_run (by decide +kernel)

private def box27686_19_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram977_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8867561759783857386217621984061a5217380739753a6537653635287a184a1954184a03270827352738173a07380739143a07287a18471a371537143717031))).map Grid.toRows)
private def box27686_19_gram979_run0 : Option (Grid 12) := box27686_19_gram979_run0Rows.map Grid.ofRows
private theorem box27686_19_gram979_run0_eq : (box27686_19_gram977_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8867561759783857386217621984061a5217380739753a6537653635287a184a1954184a03270827352738173a07380739143a07287a18471a371537143717031)) = box27686_19_gram979_run0 := by decide +kernel

private def box27686_19_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram979_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696758671762196b8))).map Grid.toRows)
private def box27686_19_gram979_run32 : Option (Grid 12) := box27686_19_gram979_run32Rows.map Grid.ofRows
private theorem box27686_19_gram979_run32_eq : (box27686_19_gram979_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696758671762196b8)) = box27686_19_gram979_run32 := by decide +kernel

private theorem box27686_19_gram979_run : box27686_19_gram977_right.bind (run row27686Orientation.signs 39 0x86b996b898b696758671762196b8867561759783857386217621984061a5217380739753a6537653635287a184a1954184a03270827352738173a07380739143a07287a18471a371537143717031) = box27686_19_gram979_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696758671762196b8867561759783857386217621984061a5217380739753a6537653635287a184a1954184a03270827352738173a07380739143a07287a18471a371537143717031 box27686_19_gram979_run0_eq (box27686_19_gram979_run32_eq)

def box27686_19_gram979 : Tree 12 := .close 39 0x86b996b898b696758671762196b8867561759783857386217621984061a5217380739753a6537653635287a184a1954184a03270827352738173a07380739143a07287a18471a371537143717031
private theorem box27686_19_gram979_checked : box27686_19_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram977_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram979_run (by decide +kernel)

def box27686_19_gram977 : Tree 12 := .split 13 0x40515031632081735073607287a15371817387a175a154a1a471 3 7 (82590452853486) box27686_19_gram978 box27686_19_gram979
private theorem box27686_19_gram977_checked : box27686_19_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram973_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram977_run box27686_19_gram977_left_eq box27686_19_gram977_right_eq box27686_19_gram978_checked box27686_19_gram979_checked

def box27686_19_gram973 : Tree 12 := .split 3 0x327054717031 1 10 (104195473702612) box27686_19_gram974 box27686_19_gram977
private theorem box27686_19_gram973_checked : box27686_19_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram965_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram973_run box27686_19_gram973_left_eq box27686_19_gram973_right_eq box27686_19_gram974_checked box27686_19_gram977_checked

def box27686_19_gram965 : Tree 12 := .split 3 0x923087a3a371 1 7 (-35337628032461) box27686_19_gram966 box27686_19_gram973
theorem box27686_19_gram965_checked : box27686_19_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram953_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram965_run box27686_19_gram965_left_eq box27686_19_gram965_right_eq box27686_19_gram966_checked box27686_19_gram973_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
