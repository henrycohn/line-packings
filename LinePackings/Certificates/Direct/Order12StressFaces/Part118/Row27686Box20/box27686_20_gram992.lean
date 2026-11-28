module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram991_left.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27686_20_gram992_run0 : Option (Grid 12) := box27686_20_gram992_run0Rows.map Grid.ofRows
private theorem box27686_20_gram992_run0_eq : (box27686_20_gram991_left.bind (run row27686Orientation.signs 1 0x2130)) = box27686_20_gram992_run0 := by decide +kernel

private theorem box27686_20_gram992_run : box27686_20_gram991_left.bind (run row27686Orientation.signs 1 0x2130) = box27686_20_gram992_run0 :=
  box27686_20_gram992_run0_eq

private def box27686_20_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram992_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram992_left : Option (Grid 12) := box27686_20_gram992_leftRows.map Grid.ofRows
private theorem box27686_20_gram992_left_eq : splitChild? row27686Orientation.signs box27686_20_gram992_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram992_left := by decide +kernel

private def box27686_20_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram992_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram992_right : Option (Grid 12) := box27686_20_gram992_rightRows.map Grid.ofRows
private theorem box27686_20_gram992_right_eq : splitChild? row27686Orientation.signs box27686_20_gram992_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram992_right := by decide +kernel

private def box27686_20_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram992_left.bind (run row27686Orientation.signs 9 0x403163724371327043a7a072a471a3717031))).map Grid.toRows)
private def box27686_20_gram993_run0 : Option (Grid 12) := box27686_20_gram993_run0Rows.map Grid.ofRows
private theorem box27686_20_gram993_run0_eq : (box27686_20_gram992_left.bind (run row27686Orientation.signs 9 0x403163724371327043a7a072a471a3717031)) = box27686_20_gram993_run0 := by decide +kernel

private theorem box27686_20_gram993_run : box27686_20_gram992_left.bind (run row27686Orientation.signs 9 0x403163724371327043a7a072a471a3717031) = box27686_20_gram993_run0 :=
  box27686_20_gram993_run0_eq

private def box27686_20_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram993_run0 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram993_left : Option (Grid 12) := box27686_20_gram993_leftRows.map Grid.ofRows
private theorem box27686_20_gram993_left_eq : splitChild? row27686Orientation.signs box27686_20_gram993_run0 0 0 1 10 (104582511931712) false = box27686_20_gram993_left := by decide +kernel

private def box27686_20_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram993_run0 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram993_right : Option (Grid 12) := box27686_20_gram993_rightRows.map Grid.ofRows
private theorem box27686_20_gram993_right_eq : splitChild? row27686Orientation.signs box27686_20_gram993_run0 0 0 1 10 (104582511931712) true = box27686_20_gram993_right := by decide +kernel

private def box27686_20_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram993_left.bind (run row27686Orientation.signs 32 0x819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a19840527381738073637287a184a15371534184738173765387a175a154a1a471))).map Grid.toRows)
private def box27686_20_gram994_run0 : Option (Grid 12) := box27686_20_gram994_run0Rows.map Grid.ofRows
private theorem box27686_20_gram994_run0_eq : (box27686_20_gram993_left.bind (run row27686Orientation.signs 32 0x819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a19840527381738073637287a184a15371534184738173765387a175a154a1a471)) = box27686_20_gram994_run0 := by decide +kernel

private def box27686_20_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram994_run0.bind (run row27686Orientation.signs 4 0x8193917391749783))).map Grid.toRows)
private def box27686_20_gram994_run32 : Option (Grid 12) := box27686_20_gram994_run32Rows.map Grid.ofRows
private theorem box27686_20_gram994_run32_eq : (box27686_20_gram994_run0.bind (run row27686Orientation.signs 4 0x8193917391749783)) = box27686_20_gram994_run32 := by decide +kernel

private theorem box27686_20_gram994_run : box27686_20_gram993_left.bind (run row27686Orientation.signs 36 0x819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a19840527381738073637287a184a15371534184738173765387a175a154a1a471) = box27686_20_gram994_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a19840527381738073637287a184a15371534184738173765387a175a154a1a471 box27686_20_gram994_run0_eq (box27686_20_gram994_run32_eq)

private def box27686_20_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram994_run32 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram994_left : Option (Grid 12) := box27686_20_gram994_leftRows.map Grid.ofRows
private theorem box27686_20_gram994_left_eq : splitChild? row27686Orientation.signs box27686_20_gram994_run32 0 0 3 7 (71047113064894) false = box27686_20_gram994_left := by decide +kernel

private def box27686_20_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram994_run32 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram994_right : Option (Grid 12) := box27686_20_gram994_rightRows.map Grid.ofRows
private theorem box27686_20_gram994_right_eq : splitChild? row27686Orientation.signs box27686_20_gram994_run32 0 0 3 7 (71047113064894) true = box27686_20_gram994_right := by decide +kernel

private def box27686_20_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram994_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8617581939173807387a19671973186217621984061a59174849397838273817321738073a6537653635287a18471a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram995_run0 : Option (Grid 12) := box27686_20_gram995_run0Rows.map Grid.ofRows
private theorem box27686_20_gram995_run0_eq : (box27686_20_gram994_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8617581939173807387a19671973186217621984061a59174849397838273817321738073a6537653635287a18471a3715371437170313270)) = box27686_20_gram995_run0 := by decide +kernel

private def box27686_20_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram995_run0.bind (run row27686Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27686_20_gram995_run32 : Option (Grid 12) := box27686_20_gram995_run32Rows.map Grid.ofRows
private theorem box27686_20_gram995_run32_eq : (box27686_20_gram995_run0.bind (run row27686Orientation.signs 1 0x7062)) = box27686_20_gram995_run32 := by decide +kernel

private theorem box27686_20_gram995_run : box27686_20_gram994_left.bind (run row27686Orientation.signs 33 0x70627681608186b996b8617581939173807387a19671973186217621984061a59174849397838273817321738073a6537653635287a18471a3715371437170313270) = box27686_20_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x70627681608186b996b8617581939173807387a19671973186217621984061a59174849397838273817321738073a6537653635287a18471a3715371437170313270 box27686_20_gram995_run0_eq (box27686_20_gram995_run32_eq)

def box27686_20_gram995 : Tree 12 := .close 33 0x70627681608186b996b8617581939173807387a19671973186217621984061a59174849397838273817321738073a6537653635287a18471a3715371437170313270
private theorem box27686_20_gram995_checked : box27686_20_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram995_run (by decide +kernel)

private def box27686_20_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram994_right.bind (run row27686Orientation.signs 29 0x70627681608186b996b8617581939671973186217621984061a591748493819397838273917321738073a6537653635287a18471a37170313270))).map Grid.toRows)
private def box27686_20_gram996_run0 : Option (Grid 12) := box27686_20_gram996_run0Rows.map Grid.ofRows
private theorem box27686_20_gram996_run0_eq : (box27686_20_gram994_right.bind (run row27686Orientation.signs 29 0x70627681608186b996b8617581939671973186217621984061a591748493819397838273917321738073a6537653635287a18471a37170313270)) = box27686_20_gram996_run0 := by decide +kernel

private theorem box27686_20_gram996_run : box27686_20_gram994_right.bind (run row27686Orientation.signs 29 0x70627681608186b996b8617581939671973186217621984061a591748493819397838273917321738073a6537653635287a18471a37170313270) = box27686_20_gram996_run0 :=
  box27686_20_gram996_run0_eq

def box27686_20_gram996 : Tree 12 := .close 29 0x70627681608186b996b8617581939671973186217621984061a591748493819397838273917321738073a6537653635287a18471a37170313270
private theorem box27686_20_gram996_checked : box27686_20_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram996_run (by decide +kernel)

def box27686_20_gram994 : Tree 12 := .split 36 0x819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a19840527381738073637287a184a15371534184738173765387a175a154a1a471 3 7 (71047113064894) box27686_20_gram995 box27686_20_gram996
private theorem box27686_20_gram994_checked : box27686_20_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram994_run box27686_20_gram994_left_eq box27686_20_gram994_right_eq box27686_20_gram995_checked box27686_20_gram996_checked

private def box27686_20_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram993_right.bind (run row27686Orientation.signs 32 0x9840807387a184a181939840807387a1534184a08493527381738073914363725471537153414031984084a743a787a3a0738073765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram997_run0 : Option (Grid 12) := box27686_20_gram997_run0Rows.map Grid.ofRows
private theorem box27686_20_gram997_run0_eq : (box27686_20_gram993_right.bind (run row27686Orientation.signs 32 0x9840807387a184a181939840807387a1534184a08493527381738073914363725471537153414031984084a743a787a3a0738073765387a175a154a1a471a371)) = box27686_20_gram997_run0 := by decide +kernel

private theorem box27686_20_gram997_run : box27686_20_gram993_right.bind (run row27686Orientation.signs 32 0x9840807387a184a181939840807387a1534184a08493527381738073914363725471537153414031984084a743a787a3a0738073765387a175a154a1a471a371) = box27686_20_gram997_run0 :=
  box27686_20_gram997_run0_eq

private def box27686_20_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram997_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram997_left : Option (Grid 12) := box27686_20_gram997_leftRows.map Grid.ofRows
private theorem box27686_20_gram997_left_eq : splitChild? row27686Orientation.signs box27686_20_gram997_run0 0 0 3 7 (71047113064894) false = box27686_20_gram997_left := by decide +kernel

private def box27686_20_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram997_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram997_right : Option (Grid 12) := box27686_20_gram997_rightRows.map Grid.ofRows
private theorem box27686_20_gram997_right_eq : splitChild? row27686Orientation.signs box27686_20_gram997_run0 0 0 3 7 (71047113064894) true = box27686_20_gram997_right := by decide +kernel

private def box27686_20_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram997_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273817387a1967197318621762196b861a598a397838273817321737653914387a1a62186213270a94043a761a58193a983a27382732173a073a6539143a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram998_run0 : Option (Grid 12) := box27686_20_gram998_run0Rows.map Grid.ofRows
private theorem box27686_20_gram998_run0_eq : (box27686_20_gram997_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273817387a1967197318621762196b861a598a397838273817321737653914387a1a62186213270a94043a761a58193a983a27382732173a073a6539143a0726352a3715371437170313270)) = box27686_20_gram998_run0 := by decide +kernel

private def box27686_20_gram998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram998_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b661758273817387a1967197318621))).map Grid.toRows)
private def box27686_20_gram998_run32 : Option (Grid 12) := box27686_20_gram998_run32Rows.map Grid.ofRows
private theorem box27686_20_gram998_run32_eq : (box27686_20_gram998_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b661758273817387a1967197318621)) = box27686_20_gram998_run32 := by decide +kernel

private theorem box27686_20_gram998_run : box27686_20_gram997_left.bind (run row27686Orientation.signs 43 0x826186b996b898b661758273817387a1967197318621762196b861a598a397838273817321737653914387a1a62186213270a94043a761a58193a983a27382732173a073a6539143a0726352a3715371437170313270) = box27686_20_gram998_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b898b661758273817387a1967197318621762196b861a598a397838273817321737653914387a1a62186213270a94043a761a58193a983a27382732173a073a6539143a0726352a3715371437170313270 box27686_20_gram998_run0_eq (box27686_20_gram998_run32_eq)

def box27686_20_gram998 : Tree 12 := .close 43 0x826186b996b898b661758273817387a1967197318621762196b861a598a397838273817321737653914387a1a62186213270a94043a761a58193a983a27382732173a073a6539143a0726352a3715371437170313270
private theorem box27686_20_gram998_checked : box27686_20_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram998_run (by decide +kernel)

private def box27686_20_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram997_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b86175807387a1967186217621984061a584938193978382732173807397537653914387a184a19541a621327043a761a58193a2732173a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram999_run0 : Option (Grid 12) := box27686_20_gram999_run0Rows.map Grid.ofRows
private theorem box27686_20_gram999_run0_eq : (box27686_20_gram997_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b86175807387a1967186217621984061a584938193978382732173807397537653914387a184a19541a621327043a761a58193a2732173a65391436352a3715371437170313270)) = box27686_20_gram999_run0 := by decide +kernel

private def box27686_20_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram999_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b86175807387a1))).map Grid.toRows)
private def box27686_20_gram999_run32 : Option (Grid 12) := box27686_20_gram999_run32Rows.map Grid.ofRows
private theorem box27686_20_gram999_run32_eq : (box27686_20_gram999_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b86175807387a1)) = box27686_20_gram999_run32 := by decide +kernel

private theorem box27686_20_gram999_run : box27686_20_gram997_right.bind (run row27686Orientation.signs 40 0x70627681608186b996b86175807387a1967186217621984061a584938193978382732173807397537653914387a184a19541a621327043a761a58193a2732173a65391436352a3715371437170313270) = box27686_20_gram999_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x70627681608186b996b86175807387a1967186217621984061a584938193978382732173807397537653914387a184a19541a621327043a761a58193a2732173a65391436352a3715371437170313270 box27686_20_gram999_run0_eq (box27686_20_gram999_run32_eq)

def box27686_20_gram999 : Tree 12 := .close 40 0x70627681608186b996b86175807387a1967186217621984061a584938193978382732173807397537653914387a184a19541a621327043a761a58193a2732173a65391436352a3715371437170313270
private theorem box27686_20_gram999_checked : box27686_20_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram997_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram999_run (by decide +kernel)

def box27686_20_gram997 : Tree 12 := .split 32 0x9840807387a184a181939840807387a1534184a08493527381738073914363725471537153414031984084a743a787a3a0738073765387a175a154a1a471a371 3 7 (71047113064894) box27686_20_gram998 box27686_20_gram999
private theorem box27686_20_gram997_checked : box27686_20_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram997_run box27686_20_gram997_left_eq box27686_20_gram997_right_eq box27686_20_gram998_checked box27686_20_gram999_checked

def box27686_20_gram993 : Tree 12 := .split 9 0x403163724371327043a7a072a471a3717031 1 10 (104582511931712) box27686_20_gram994 box27686_20_gram997
private theorem box27686_20_gram993_checked : box27686_20_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram992_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram993_run box27686_20_gram993_left_eq box27686_20_gram993_right_eq box27686_20_gram994_checked box27686_20_gram997_checked

private def box27686_20_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram992_right.bind (run row27686Orientation.signs 32 0x8173217387a132108173217387a132108173217387a13210817321732130321021306320321021735371321087a32173607287a175a15471a3714371703121303210))).map Grid.toRows)
private def box27686_20_gram1000_run0 : Option (Grid 12) := box27686_20_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1000_run0_eq : (box27686_20_gram992_right.bind (run row27686Orientation.signs 32 0x8173217387a132108173217387a132108173217387a13210817321732130321021306320321021735371321087a32173607287a175a15471a3714371703121303210)) = box27686_20_gram1000_run0 := by decide +kernel

private def box27686_20_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1000_run0.bind (run row27686Orientation.signs 1 0x8173))).map Grid.toRows)
private def box27686_20_gram1000_run32 : Option (Grid 12) := box27686_20_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1000_run32_eq : (box27686_20_gram1000_run0.bind (run row27686Orientation.signs 1 0x8173)) = box27686_20_gram1000_run32 := by decide +kernel

private theorem box27686_20_gram1000_run : box27686_20_gram992_right.bind (run row27686Orientation.signs 33 0x8173217387a132108173217387a132108173217387a13210817321732130321021306320321021735371321087a32173607287a175a15471a3714371703121303210) = box27686_20_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8173217387a132108173217387a132108173217387a13210817321732130321021306320321021735371321087a32173607287a175a15471a3714371703121303210 box27686_20_gram1000_run0_eq (box27686_20_gram1000_run32_eq)

private def box27686_20_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1000_run32 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram1000_left : Option (Grid 12) := box27686_20_gram1000_leftRows.map Grid.ofRows
private theorem box27686_20_gram1000_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1000_run32 0 0 1 10 (104582511931712) false = box27686_20_gram1000_left := by decide +kernel

private def box27686_20_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1000_run32 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram1000_right : Option (Grid 12) := box27686_20_gram1000_rightRows.map Grid.ofRows
private theorem box27686_20_gram1000_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1000_run32 0 0 1 10 (104582511931712) true = box27686_20_gram1000_right := by decide +kernel

private def box27686_20_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1000_left.bind (run row27686Orientation.signs 32 0x96b887a184a18671617576216175817387a176219840617581732173807387a184a1405195417621321061a5817321735073a65376539143635287a154715371321084a743a752738173217387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_20_gram1001_run0 : Option (Grid 12) := box27686_20_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1001_run0_eq : (box27686_20_gram1000_left.bind (run row27686Orientation.signs 32 0x96b887a184a18671617576216175817387a176219840617581732173807387a184a1405195417621321061a5817321735073a65376539143635287a154715371321084a743a752738173217387a175a154a1a471a3713210)) = box27686_20_gram1001_run0 := by decide +kernel

private def box27686_20_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1001_run0.bind (run row27686Orientation.signs 12 0x96b887a184a18671617576216175817387a1762198406175))).map Grid.toRows)
private def box27686_20_gram1001_run32 : Option (Grid 12) := box27686_20_gram1001_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1001_run32_eq : (box27686_20_gram1001_run0.bind (run row27686Orientation.signs 12 0x96b887a184a18671617576216175817387a1762198406175)) = box27686_20_gram1001_run32 := by decide +kernel

private theorem box27686_20_gram1001_run : box27686_20_gram1000_left.bind (run row27686Orientation.signs 44 0x96b887a184a18671617576216175817387a176219840617581732173807387a184a1405195417621321061a5817321735073a65376539143635287a154715371321084a743a752738173217387a175a154a1a471a3713210) = box27686_20_gram1001_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x96b887a184a18671617576216175817387a176219840617581732173807387a184a1405195417621321061a5817321735073a65376539143635287a154715371321084a743a752738173217387a175a154a1a471a3713210 box27686_20_gram1001_run0_eq (box27686_20_gram1001_run32_eq)

private def box27686_20_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1001_run32 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1001_left : Option (Grid 12) := box27686_20_gram1001_leftRows.map Grid.ofRows
private theorem box27686_20_gram1001_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1001_run32 0 0 3 7 (71047113064894) false = box27686_20_gram1001_left := by decide +kernel

private def box27686_20_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1001_run32 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1001_right : Option (Grid 12) := box27686_20_gram1001_rightRows.map Grid.ofRows
private theorem box27686_20_gram1001_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1001_run32 0 0 3 7 (71047113064894) true = box27686_20_gram1001_right := by decide +kernel

private def box27686_20_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1001_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375867176219840964096b898b664a561a5617521738073605287a184a1a681608196718671647150314031a621762198402130321043a7a68597838573a27352738173217380739753a37153717031))).map Grid.toRows)
private def box27686_20_gram1002_run0 : Option (Grid 12) := box27686_20_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1002_run0_eq : (box27686_20_gram1001_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375867176219840964096b898b664a561a5617521738073605287a184a1a681608196718671647150314031a621762198402130321043a7a68597838573a27352738173217380739753a37153717031)) = box27686_20_gram1002_run0 := by decide +kernel

private def box27686_20_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1002_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b66375867176219840964096b898b664a5))).map Grid.toRows)
private def box27686_20_gram1002_run32 : Option (Grid 12) := box27686_20_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1002_run32_eq : (box27686_20_gram1002_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b66375867176219840964096b898b664a5)) = box27686_20_gram1002_run32 := by decide +kernel

private theorem box27686_20_gram1002_run : box27686_20_gram1001_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b66375867176219840964096b898b664a561a5617521738073605287a184a1a681608196718671647150314031a621762198402130321043a7a68597838573a27352738173217380739753a37153717031) = box27686_20_gram1002_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b66375867176219840964096b898b664a561a5617521738073605287a184a1a681608196718671647150314031a621762198402130321043a7a68597838573a27352738173217380739753a37153717031 box27686_20_gram1002_run0_eq (box27686_20_gram1002_run32_eq)

def box27686_20_gram1002 : Tree 12 := .close 44 0x63b996b8b39898b66375867176219840964096b898b664a561a5617521738073605287a184a1a681608196718671647150314031a621762198402130321043a7a68597838573a27352738173217380739753a37153717031
private theorem box27686_20_gram1002_checked : box27686_20_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1001_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1002_run (by decide +kernel)

private def box27686_20_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1001_right.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b661a56175827381732173807387a1a68196718671762198403210a6859783857381732173807397539143537143717031))).map Grid.toRows)
private def box27686_20_gram1003_run0 : Option (Grid 12) := box27686_20_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1003_run0_eq : (box27686_20_gram1001_right.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b661a56175827381732173807387a1a68196718671762198403210a6859783857381732173807397539143537143717031)) = box27686_20_gram1003_run0 := by decide +kernel

private def box27686_20_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1003_run0.bind (run row27686Orientation.signs 4 0x6082807260727062))).map Grid.toRows)
private def box27686_20_gram1003_run32 : Option (Grid 12) := box27686_20_gram1003_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1003_run32_eq : (box27686_20_gram1003_run0.bind (run row27686Orientation.signs 4 0x6082807260727062)) = box27686_20_gram1003_run32 := by decide +kernel

private theorem box27686_20_gram1003_run : box27686_20_gram1001_right.bind (run row27686Orientation.signs 36 0x60828072607270627681608186718261762186b996b898b661a56175827381732173807387a1a68196718671762198403210a6859783857381732173807397539143537143717031) = box27686_20_gram1003_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x60828072607270627681608186718261762186b996b898b661a56175827381732173807387a1a68196718671762198403210a6859783857381732173807397539143537143717031 box27686_20_gram1003_run0_eq (box27686_20_gram1003_run32_eq)

def box27686_20_gram1003 : Tree 12 := .close 36 0x60828072607270627681608186718261762186b996b898b661a56175827381732173807387a1a68196718671762198403210a6859783857381732173807397539143537143717031
private theorem box27686_20_gram1003_checked : box27686_20_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1001_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1003_run (by decide +kernel)

def box27686_20_gram1001 : Tree 12 := .split 44 0x96b887a184a18671617576216175817387a176219840617581732173807387a184a1405195417621321061a5817321735073a65376539143635287a154715371321084a743a752738173217387a175a154a1a471a3713210 3 7 (71047113064894) box27686_20_gram1002 box27686_20_gram1003
private theorem box27686_20_gram1001_checked : box27686_20_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1000_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1001_run box27686_20_gram1001_left_eq box27686_20_gram1001_right_eq box27686_20_gram1002_checked box27686_20_gram1003_checked

private def box27686_20_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1000_right.bind (run row27686Orientation.signs 32 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a18671762198406175817321738073975387a184a195417621321084a761a581732173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_20_gram1004_run0 : Option (Grid 12) := box27686_20_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1004_run0_eq : (box27686_20_gram1000_right.bind (run row27686Orientation.signs 32 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a18671762198406175817321738073975387a184a195417621321084a761a581732173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210)) = box27686_20_gram1004_run0 := by decide +kernel

private def box27686_20_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1004_run0.bind (run row27686Orientation.signs 32 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a1867176219840))).map Grid.toRows)
private def box27686_20_gram1004_run32 : Option (Grid 12) := box27686_20_gram1004_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1004_run32_eq : (box27686_20_gram1004_run0.bind (run row27686Orientation.signs 32 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a1867176219840)) = box27686_20_gram1004_run32 := by decide +kernel

private def box27686_20_gram1004_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1004_run32.bind (run row27686Orientation.signs 32 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a19671))).map Grid.toRows)
private def box27686_20_gram1004_run64 : Option (Grid 12) := box27686_20_gram1004_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1004_run64_eq : (box27686_20_gram1004_run32.bind (run row27686Orientation.signs 32 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a19671)) = box27686_20_gram1004_run64 := by decide +kernel

private def box27686_20_gram1004_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1004_run64.bind (run row27686Orientation.signs 19 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a1))).map Grid.toRows)
private def box27686_20_gram1004_run96 : Option (Grid 12) := box27686_20_gram1004_run96Rows.map Grid.ofRows
private theorem box27686_20_gram1004_run96_eq : (box27686_20_gram1004_run64.bind (run row27686Orientation.signs 19 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a1)) = box27686_20_gram1004_run96 := by decide +kernel

private theorem box27686_20_gram1004_run : box27686_20_gram1000_right.bind (run row27686Orientation.signs 115 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a18671762198406175817321738073975387a184a195417621321084a761a581732173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210) = box27686_20_gram1004_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a18671762198406175817321738073975387a184a195417621321084a761a581732173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210 box27686_20_gram1004_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a1867176219840 box27686_20_gram1004_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a19671 box27686_20_gram1004_run64_eq (box27686_20_gram1004_run96_eq)))

private def box27686_20_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1004_run96 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1004_left : Option (Grid 12) := box27686_20_gram1004_leftRows.map Grid.ofRows
private theorem box27686_20_gram1004_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1004_run96 0 0 3 7 (71047113064894) false = box27686_20_gram1004_left := by decide +kernel

private def box27686_20_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1004_run96 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1004_right : Option (Grid 12) := box27686_20_gram1004_rightRows.map Grid.ofRows
private theorem box27686_20_gram1004_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1004_run96 0 0 3 7 (71047113064894) true = box27686_20_gram1004_right := by decide +kernel

private def box27686_20_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1004_left.bind (run row27686Orientation.signs 32 0xa693a6839683a3826372a68176818671826176219840321086b963b996b8b39898b66175a9749783a273827381732173807387a184a1967186714031a621762198402130321096b843a798b69783817321738073975387a184a196718671a371537170319840))).map Grid.toRows)
private def box27686_20_gram1005_run0 : Option (Grid 12) := box27686_20_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1005_run0_eq : (box27686_20_gram1004_left.bind (run row27686Orientation.signs 32 0xa693a6839683a3826372a68176818671826176219840321086b963b996b8b39898b66175a9749783a273827381732173807387a184a1967186714031a621762198402130321096b843a798b69783817321738073975387a184a196718671a371537170319840)) = box27686_20_gram1005_run0 := by decide +kernel

private def box27686_20_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1005_run0.bind (run row27686Orientation.signs 19 0xa693a6839683a3826372a68176818671826176219840321086b963b996b8b39898b66175a974))).map Grid.toRows)
private def box27686_20_gram1005_run32 : Option (Grid 12) := box27686_20_gram1005_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1005_run32_eq : (box27686_20_gram1005_run0.bind (run row27686Orientation.signs 19 0xa693a6839683a3826372a68176818671826176219840321086b963b996b8b39898b66175a974)) = box27686_20_gram1005_run32 := by decide +kernel

private theorem box27686_20_gram1005_run : box27686_20_gram1004_left.bind (run row27686Orientation.signs 51 0xa693a6839683a3826372a68176818671826176219840321086b963b996b8b39898b66175a9749783a273827381732173807387a184a1967186714031a621762198402130321096b843a798b69783817321738073975387a184a196718671a371537170319840) = box27686_20_gram1005_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa693a6839683a3826372a68176818671826176219840321086b963b996b8b39898b66175a9749783a273827381732173807387a184a1967186714031a621762198402130321096b843a798b69783817321738073975387a184a196718671a371537170319840 box27686_20_gram1005_run0_eq (box27686_20_gram1005_run32_eq)

def box27686_20_gram1005 : Tree 12 := .close 51 0xa693a6839683a3826372a68176818671826176219840321086b963b996b8b39898b66175a9749783a273827381732173807387a184a1967186714031a621762198402130321096b843a798b69783817321738073975387a184a196718671a371537170319840
private theorem box27686_20_gram1005_checked : box27686_20_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1004_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1005_run (by decide +kernel)

private def box27686_20_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1004_right.bind (run row27686Orientation.signs 23 0x86416431649086b963b996b8b39898b6967561759671867164719541762198402173807397539143607243717031))).map Grid.toRows)
private def box27686_20_gram1006_run0 : Option (Grid 12) := box27686_20_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1006_run0_eq : (box27686_20_gram1004_right.bind (run row27686Orientation.signs 23 0x86416431649086b963b996b8b39898b6967561759671867164719541762198402173807397539143607243717031)) = box27686_20_gram1006_run0 := by decide +kernel

private theorem box27686_20_gram1006_run : box27686_20_gram1004_right.bind (run row27686Orientation.signs 23 0x86416431649086b963b996b8b39898b6967561759671867164719541762198402173807397539143607243717031) = box27686_20_gram1006_run0 :=
  box27686_20_gram1006_run0_eq

def box27686_20_gram1006 : Tree 12 := .close 23 0x86416431649086b963b996b8b39898b6967561759671867164719541762198402173807397539143607243717031
private theorem box27686_20_gram1006_checked : box27686_20_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1004_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1006_run (by decide +kernel)

def box27686_20_gram1004 : Tree 12 := .split 115 0x96b898b69783817387a184a1967196b898b6978396718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b898b697838173807387a184a196718671984096b8617597838173807387a184a18671762198406175817321738073975387a184a195417621321084a761a581732173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210 3 7 (71047113064894) box27686_20_gram1005 box27686_20_gram1006
private theorem box27686_20_gram1004_checked : box27686_20_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1000_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1004_run box27686_20_gram1004_left_eq box27686_20_gram1004_right_eq box27686_20_gram1005_checked box27686_20_gram1006_checked

def box27686_20_gram1000 : Tree 12 := .split 33 0x8173217387a132108173217387a132108173217387a13210817321732130321021306320321021735371321087a32173607287a175a15471a3714371703121303210 1 10 (104582511931712) box27686_20_gram1001 box27686_20_gram1004
private theorem box27686_20_gram1000_checked : box27686_20_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram992_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1000_run box27686_20_gram1000_left_eq box27686_20_gram1000_right_eq box27686_20_gram1001_checked box27686_20_gram1004_checked

def box27686_20_gram992 : Tree 12 := .split 1 0x2130 1 7 (-35859546445317) box27686_20_gram993 box27686_20_gram1000
theorem box27686_20_gram992_checked : box27686_20_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram991_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram992_run box27686_20_gram992_left_eq box27686_20_gram992_right_eq box27686_20_gram993_checked box27686_20_gram1000_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
