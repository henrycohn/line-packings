module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram967_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_18_gram971_run0 : Option (Grid 12) := box27686_18_gram971_run0Rows.map Grid.ofRows
private theorem box27686_18_gram971_run0_eq : (box27686_18_gram967_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_18_gram971_run0 := by decide +kernel

private theorem box27686_18_gram971_run : box27686_18_gram967_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_18_gram971_run0 :=
  box27686_18_gram971_run0_eq

private def box27686_18_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram971_run0 0 0 1 10 (80811193547057) false).map Grid.toRows)
private def box27686_18_gram971_left : Option (Grid 12) := box27686_18_gram971_leftRows.map Grid.ofRows
private theorem box27686_18_gram971_left_eq : splitChild? row27686Orientation.signs box27686_18_gram971_run0 0 0 1 10 (80811193547057) false = box27686_18_gram971_left := by decide +kernel

private def box27686_18_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram971_run0 0 0 1 10 (80811193547057) true).map Grid.toRows)
private def box27686_18_gram971_right : Option (Grid 12) := box27686_18_gram971_rightRows.map Grid.ofRows
private theorem box27686_18_gram971_right_eq : splitChild? row27686Orientation.signs box27686_18_gram971_run0 0 0 1 10 (80811193547057) true = box27686_18_gram971_right := by decide +kernel

private def box27686_18_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram971_left.bind (run row27686Orientation.signs 10 0x7653637287a1547198308173807387a175a1a471))).map Grid.toRows)
private def box27686_18_gram972_run0 : Option (Grid 12) := box27686_18_gram972_run0Rows.map Grid.ofRows
private theorem box27686_18_gram972_run0_eq : (box27686_18_gram971_left.bind (run row27686Orientation.signs 10 0x7653637287a1547198308173807387a175a1a471)) = box27686_18_gram972_run0 := by decide +kernel

private theorem box27686_18_gram972_run : box27686_18_gram971_left.bind (run row27686Orientation.signs 10 0x7653637287a1547198308173807387a175a1a471) = box27686_18_gram972_run0 :=
  box27686_18_gram972_run0_eq

private def box27686_18_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram972_run0 0 0 3 7 (106072225824534) false).map Grid.toRows)
private def box27686_18_gram972_left : Option (Grid 12) := box27686_18_gram972_leftRows.map Grid.ofRows
private theorem box27686_18_gram972_left_eq : splitChild? row27686Orientation.signs box27686_18_gram972_run0 0 0 3 7 (106072225824534) false = box27686_18_gram972_left := by decide +kernel

private def box27686_18_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram972_run0 0 0 3 7 (106072225824534) true).map Grid.toRows)
private def box27686_18_gram972_right : Option (Grid 12) := box27686_18_gram972_rightRows.map Grid.ofRows
private theorem box27686_18_gram972_right_eq : splitChild? row27686Orientation.signs box27686_18_gram972_run0 0 0 3 7 (106072225824534) true = box27686_18_gram972_right := by decide +kernel

private def box27686_18_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram972_left.bind (run row27686Orientation.signs 26 0x7653637076536370983184906320918381732173765363724051503184a0849032709830a0738073507376536072a37153717031))).map Grid.toRows)
private def box27686_18_gram973_run0 : Option (Grid 12) := box27686_18_gram973_run0Rows.map Grid.ofRows
private theorem box27686_18_gram973_run0_eq : (box27686_18_gram972_left.bind (run row27686Orientation.signs 26 0x7653637076536370983184906320918381732173765363724051503184a0849032709830a0738073507376536072a37153717031)) = box27686_18_gram973_run0 := by decide +kernel

private theorem box27686_18_gram973_run : box27686_18_gram972_left.bind (run row27686Orientation.signs 26 0x7653637076536370983184906320918381732173765363724051503184a0849032709830a0738073507376536072a37153717031) = box27686_18_gram973_run0 :=
  box27686_18_gram973_run0_eq

private def box27686_18_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram973_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram973_left : Option (Grid 12) := box27686_18_gram973_leftRows.map Grid.ofRows
private theorem box27686_18_gram973_left_eq : splitChild? row27686Orientation.signs box27686_18_gram973_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram973_left := by decide +kernel

private def box27686_18_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram973_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram973_right : Option (Grid 12) := box27686_18_gram973_rightRows.map Grid.ofRows
private theorem box27686_18_gram973_right_eq : splitChild? row27686Orientation.signs box27686_18_gram973_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram973_right := by decide +kernel

private def box27686_18_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram973_left.bind (run row27686Orientation.signs 32 0x861086b996b8967586756175608484938193978386738073975364539843763287a184a185715471637153714371405195418541503184a06370327043a7617560849174978391838173a07380735073765364536472607287a175a184a142a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_18_gram974_run0 : Option (Grid 12) := box27686_18_gram974_run0Rows.map Grid.ofRows
private theorem box27686_18_gram974_run0_eq : (box27686_18_gram973_left.bind (run row27686Orientation.signs 32 0x861086b996b8967586756175608484938193978386738073975364539843763287a184a185715471637153714371405195418541503184a06370327043a7617560849174978391838173a07380735073765364536472607287a175a184a142a1a4715471a371637153714371a27170316370)) = box27686_18_gram974_run0 := by decide +kernel

private def box27686_18_gram974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram974_run0.bind (run row27686Orientation.signs 25 0x861086b996b8967586756175608484938193978386738073975364539843763287a184a18571547163715371437140519541))).map Grid.toRows)
private def box27686_18_gram974_run32 : Option (Grid 12) := box27686_18_gram974_run32Rows.map Grid.ofRows
private theorem box27686_18_gram974_run32_eq : (box27686_18_gram974_run0.bind (run row27686Orientation.signs 25 0x861086b996b8967586756175608484938193978386738073975364539843763287a184a18571547163715371437140519541)) = box27686_18_gram974_run32 := by decide +kernel

private theorem box27686_18_gram974_run : box27686_18_gram973_left.bind (run row27686Orientation.signs 57 0x861086b996b8967586756175608484938193978386738073975364539843763287a184a185715471637153714371405195418541503184a06370327043a7617560849174978391838173a07380735073765364536472607287a175a184a142a1a4715471a371637153714371a27170316370) = box27686_18_gram974_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x861086b996b8967586756175608484938193978386738073975364539843763287a184a185715471637153714371405195418541503184a06370327043a7617560849174978391838173a07380735073765364536472607287a175a184a142a1a4715471a371637153714371a27170316370 box27686_18_gram974_run0_eq (box27686_18_gram974_run32_eq)

def box27686_18_gram974 : Tree 12 := .close 57 0x861086b996b8967586756175608484938193978386738073975364539843763287a184a185715471637153714371405195418541503184a06370327043a7617560849174978391838173a07380735073765364536472607287a175a184a142a1a4715471a371637153714371a27170316370
private theorem box27686_18_gram974_checked : box27686_18_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram973_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram974_run (by decide +kernel)

private def box27686_18_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram973_right.bind (run row27686Orientation.signs 32 0x861086b996b898b696758675617560849783857380736453607287a184a18571647140519541983150317621849096b864a561a58173217380735073a653635287a1547153713270864052738173645391436472607287a175a184a1a4715471a371637153714371427170316370))).map Grid.toRows)
private def box27686_18_gram975_run0 : Option (Grid 12) := box27686_18_gram975_run0Rows.map Grid.ofRows
private theorem box27686_18_gram975_run0_eq : (box27686_18_gram973_right.bind (run row27686Orientation.signs 32 0x861086b996b898b696758675617560849783857380736453607287a184a18571647140519541983150317621849096b864a561a58173217380735073a653635287a1547153713270864052738173645391436472607287a175a184a1a4715471a371637153714371427170316370)) = box27686_18_gram975_run0 := by decide +kernel

private def box27686_18_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram975_run0.bind (run row27686Orientation.signs 23 0x861086b996b898b696758675617560849783857380736453607287a184a185716471405195419831503176218490))).map Grid.toRows)
private def box27686_18_gram975_run32 : Option (Grid 12) := box27686_18_gram975_run32Rows.map Grid.ofRows
private theorem box27686_18_gram975_run32_eq : (box27686_18_gram975_run0.bind (run row27686Orientation.signs 23 0x861086b996b898b696758675617560849783857380736453607287a184a185716471405195419831503176218490)) = box27686_18_gram975_run32 := by decide +kernel

private theorem box27686_18_gram975_run : box27686_18_gram973_right.bind (run row27686Orientation.signs 55 0x861086b996b898b696758675617560849783857380736453607287a184a18571647140519541983150317621849096b864a561a58173217380735073a653635287a1547153713270864052738173645391436472607287a175a184a1a4715471a371637153714371427170316370) = box27686_18_gram975_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x861086b996b898b696758675617560849783857380736453607287a184a18571647140519541983150317621849096b864a561a58173217380735073a653635287a1547153713270864052738173645391436472607287a175a184a1a4715471a371637153714371427170316370 box27686_18_gram975_run0_eq (box27686_18_gram975_run32_eq)

def box27686_18_gram975 : Tree 12 := .close 55 0x861086b996b898b696758675617560849783857380736453607287a184a18571647140519541983150317621849096b864a561a58173217380735073a653635287a1547153713270864052738173645391436472607287a175a184a1a4715471a371637153714371427170316370
private theorem box27686_18_gram975_checked : box27686_18_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram973_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram975_run (by decide +kernel)

def box27686_18_gram973 : Tree 12 := .split 26 0x7653637076536370983184906320918381732173765363724051503184a0849032709830a0738073507376536072a37153717031 1 7 (-29066785530429) box27686_18_gram974 box27686_18_gram975
private theorem box27686_18_gram973_checked : box27686_18_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram972_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram973_run box27686_18_gram973_left_eq box27686_18_gram973_right_eq box27686_18_gram974_checked box27686_18_gram975_checked

private def box27686_18_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram972_right.bind (run row27686Orientation.signs 32 0xb197b1806370b7927692967292a096b8a081a971a271983190318640b098b783978391838173217364536472637287a184a140519831503184903270b0a8a983918384738173a0738073507376536072a371637153717031))).map Grid.toRows)
private def box27686_18_gram976_run0 : Option (Grid 12) := box27686_18_gram976_run0Rows.map Grid.ofRows
private theorem box27686_18_gram976_run0_eq : (box27686_18_gram972_right.bind (run row27686Orientation.signs 32 0xb197b1806370b7927692967292a096b8a081a971a271983190318640b098b783978391838173217364536472637287a184a140519831503184903270b0a8a983918384738173a0738073507376536072a371637153717031)) = box27686_18_gram976_run0 := by decide +kernel

private def box27686_18_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram976_run0.bind (run row27686Orientation.signs 12 0xb197b1806370b7927692967292a096b8a081a971a2719831))).map Grid.toRows)
private def box27686_18_gram976_run32 : Option (Grid 12) := box27686_18_gram976_run32Rows.map Grid.ofRows
private theorem box27686_18_gram976_run32_eq : (box27686_18_gram976_run0.bind (run row27686Orientation.signs 12 0xb197b1806370b7927692967292a096b8a081a971a2719831)) = box27686_18_gram976_run32 := by decide +kernel

private theorem box27686_18_gram976_run : box27686_18_gram972_right.bind (run row27686Orientation.signs 44 0xb197b1806370b7927692967292a096b8a081a971a271983190318640b098b783978391838173217364536472637287a184a140519831503184903270b0a8a983918384738173a0738073507376536072a371637153717031) = box27686_18_gram976_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb197b1806370b7927692967292a096b8a081a971a271983190318640b098b783978391838173217364536472637287a184a140519831503184903270b0a8a983918384738173a0738073507376536072a371637153717031 box27686_18_gram976_run0_eq (box27686_18_gram976_run32_eq)

private def box27686_18_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram976_run32 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram976_left : Option (Grid 12) := box27686_18_gram976_leftRows.map Grid.ofRows
private theorem box27686_18_gram976_left_eq : splitChild? row27686Orientation.signs box27686_18_gram976_run32 0 0 1 7 (-29066785530429) false = box27686_18_gram976_left := by decide +kernel

private def box27686_18_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram976_run32 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram976_right : Option (Grid 12) := box27686_18_gram976_rightRows.map Grid.ofRows
private theorem box27686_18_gram976_right_eq : splitChild? row27686Orientation.signs box27686_18_gram976_run32 0 0 1 7 (-29066785530429) true = box27686_18_gram976_right := by decide +kernel

private def box27686_18_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram976_left.bind (run row27686Orientation.signs 32 0x90b880739843b06287a1b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b79264726072b06287a184a142a1b781a4715471a37163715371437197317031))).map Grid.toRows)
private def box27686_18_gram977_run0 : Option (Grid 12) := box27686_18_gram977_run0Rows.map Grid.ofRows
private theorem box27686_18_gram977_run0_eq : (box27686_18_gram976_left.bind (run row27686Orientation.signs 32 0x90b880739843b06287a1b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b79264726072b06287a184a142a1b781a4715471a37163715371437197317031)) = box27686_18_gram977_run0 := by decide +kernel

private def box27686_18_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram977_run0.bind (run row27686Orientation.signs 7 0x90b880739843b06287a1b2818471))).map Grid.toRows)
private def box27686_18_gram977_run32 : Option (Grid 12) := box27686_18_gram977_run32Rows.map Grid.ofRows
private theorem box27686_18_gram977_run32_eq : (box27686_18_gram977_run0.bind (run row27686Orientation.signs 7 0x90b880739843b06287a1b2818471)) = box27686_18_gram977_run32 := by decide +kernel

private theorem box27686_18_gram977_run : box27686_18_gram976_left.bind (run row27686Orientation.signs 39 0x90b880739843b06287a1b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b79264726072b06287a184a142a1b781a4715471a37163715371437197317031) = box27686_18_gram977_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x90b880739843b06287a1b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b79264726072b06287a184a142a1b781a4715471a37163715371437197317031 box27686_18_gram977_run0_eq (box27686_18_gram977_run32_eq)

def box27686_18_gram977 : Tree 12 := .close 39 0x90b880739843b06287a1b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b79264726072b06287a184a142a1b781a4715471a37163715371437197317031
private theorem box27686_18_gram977_checked : box27686_18_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram976_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram977_run (by decide +kernel)

private def box27686_18_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram976_right.bind (run row27686Orientation.signs 32 0x76217680618086b996b861b7b1976175608480736453b7929672763287a184a1b781547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a1a971a4715471a371637153714371a271407197317031))).map Grid.toRows)
private def box27686_18_gram978_run0 : Option (Grid 12) := box27686_18_gram978_run0Rows.map Grid.ofRows
private theorem box27686_18_gram978_run0_eq : (box27686_18_gram976_right.bind (run row27686Orientation.signs 32 0x76217680618086b996b861b7b1976175608480736453b7929672763287a184a1b781547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a1a971a4715471a371637153714371a271407197317031)) = box27686_18_gram978_run0 := by decide +kernel

private def box27686_18_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram978_run0.bind (run row27686Orientation.signs 26 0x76217680618086b996b861b7b1976175608480736453b7929672763287a184a1b781547163715371405198319731503192a06370))).map Grid.toRows)
private def box27686_18_gram978_run32 : Option (Grid 12) := box27686_18_gram978_run32Rows.map Grid.ofRows
private theorem box27686_18_gram978_run32_eq : (box27686_18_gram978_run0.bind (run row27686Orientation.signs 26 0x76217680618086b996b861b7b1976175608480736453b7929672763287a184a1b781547163715371405198319731503192a06370)) = box27686_18_gram978_run32 := by decide +kernel

private theorem box27686_18_gram978_run : box27686_18_gram976_right.bind (run row27686Orientation.signs 58 0x76217680618086b996b861b7b1976175608480736453b7929672763287a184a1b781547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a1a971a4715471a371637153714371a271407197317031) = box27686_18_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x76217680618086b996b861b7b1976175608480736453b7929672763287a184a1b781547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a1a971a4715471a371637153714371a271407197317031 box27686_18_gram978_run0_eq (box27686_18_gram978_run32_eq)

def box27686_18_gram978 : Tree 12 := .close 58 0x76217680618086b996b861b7b1976175608480736453b7929672763287a184a1b781547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a1a971a4715471a371637153714371a271407197317031
private theorem box27686_18_gram978_checked : box27686_18_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram976_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram978_run (by decide +kernel)

def box27686_18_gram976 : Tree 12 := .split 44 0xb197b1806370b7927692967292a096b8a081a971a271983190318640b098b783978391838173217364536472637287a184a140519831503184903270b0a8a983918384738173a0738073507376536072a371637153717031 1 7 (-29066785530429) box27686_18_gram977 box27686_18_gram978
private theorem box27686_18_gram976_checked : box27686_18_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram972_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram976_run box27686_18_gram976_left_eq box27686_18_gram976_right_eq box27686_18_gram977_checked box27686_18_gram978_checked

def box27686_18_gram972 : Tree 12 := .split 10 0x7653637287a1547198308173807387a175a1a471 3 7 (106072225824534) box27686_18_gram973 box27686_18_gram976
private theorem box27686_18_gram972_checked : box27686_18_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram971_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram972_run box27686_18_gram972_left_eq box27686_18_gram972_right_eq box27686_18_gram973_checked box27686_18_gram976_checked

private def box27686_18_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram971_right.bind (run row27686Orientation.signs 4 0x87a15471403175a1))).map Grid.toRows)
private def box27686_18_gram979_run0 : Option (Grid 12) := box27686_18_gram979_run0Rows.map Grid.ofRows
private theorem box27686_18_gram979_run0_eq : (box27686_18_gram971_right.bind (run row27686Orientation.signs 4 0x87a15471403175a1)) = box27686_18_gram979_run0 := by decide +kernel

private theorem box27686_18_gram979_run : box27686_18_gram971_right.bind (run row27686Orientation.signs 4 0x87a15471403175a1) = box27686_18_gram979_run0 :=
  box27686_18_gram979_run0_eq

private def box27686_18_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram979_run0 0 0 3 7 (106072225824534) false).map Grid.toRows)
private def box27686_18_gram979_left : Option (Grid 12) := box27686_18_gram979_leftRows.map Grid.ofRows
private theorem box27686_18_gram979_left_eq : splitChild? row27686Orientation.signs box27686_18_gram979_run0 0 0 3 7 (106072225824534) false = box27686_18_gram979_left := by decide +kernel

private def box27686_18_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram979_run0 0 0 3 7 (106072225824534) true).map Grid.toRows)
private def box27686_18_gram979_right : Option (Grid 12) := box27686_18_gram979_rightRows.map Grid.ofRows
private theorem box27686_18_gram979_right_eq : splitChild? row27686Orientation.signs box27686_18_gram979_run0 0 0 3 7 (106072225824534) true = box27686_18_gram979_right := by decide +kernel

private def box27686_18_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram979_left.bind (run row27686Orientation.signs 20 0x7653647284a0849098306320427381732173405150313270a07380735073a0726072a37153717031))).map Grid.toRows)
private def box27686_18_gram980_run0 : Option (Grid 12) := box27686_18_gram980_run0Rows.map Grid.ofRows
private theorem box27686_18_gram980_run0_eq : (box27686_18_gram979_left.bind (run row27686Orientation.signs 20 0x7653647284a0849098306320427381732173405150313270a07380735073a0726072a37153717031)) = box27686_18_gram980_run0 := by decide +kernel

private theorem box27686_18_gram980_run : box27686_18_gram979_left.bind (run row27686Orientation.signs 20 0x7653647284a0849098306320427381732173405150313270a07380735073a0726072a37153717031) = box27686_18_gram980_run0 :=
  box27686_18_gram980_run0_eq

private def box27686_18_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram980_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram980_left : Option (Grid 12) := box27686_18_gram980_leftRows.map Grid.ofRows
private theorem box27686_18_gram980_left_eq : splitChild? row27686Orientation.signs box27686_18_gram980_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram980_left := by decide +kernel

private def box27686_18_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram980_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram980_right : Option (Grid 12) := box27686_18_gram980_rightRows.map Grid.ofRows
private theorem box27686_18_gram980_right_eq : splitChild? row27686Orientation.signs box27686_18_gram980_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram980_right := by decide +kernel

private def box27686_18_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram980_left.bind (run row27686Orientation.signs 32 0x218661a5a68586756175762186b996b861a58193857382732173a6539843914396726352437184a092a03270a940864043a7a98397835273a07380736453a072607287a175a184a18571a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_18_gram981_run0 : Option (Grid 12) := box27686_18_gram981_run0Rows.map Grid.ofRows
private theorem box27686_18_gram981_run0_eq : (box27686_18_gram980_left.bind (run row27686Orientation.signs 32 0x218661a5a68586756175762186b996b861a58193857382732173a6539843914396726352437184a092a03270a940864043a7a98397835273a07380736453a072607287a175a184a18571a4715471a371637153714371a2717031)) = box27686_18_gram981_run0 := by decide +kernel

private def box27686_18_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram981_run0.bind (run row27686Orientation.signs 13 0x218661a5a68586756175762186b996b861a58193857382732173))).map Grid.toRows)
private def box27686_18_gram981_run32 : Option (Grid 12) := box27686_18_gram981_run32Rows.map Grid.ofRows
private theorem box27686_18_gram981_run32_eq : (box27686_18_gram981_run0.bind (run row27686Orientation.signs 13 0x218661a5a68586756175762186b996b861a58193857382732173)) = box27686_18_gram981_run32 := by decide +kernel

private theorem box27686_18_gram981_run : box27686_18_gram980_left.bind (run row27686Orientation.signs 45 0x218661a5a68586756175762186b996b861a58193857382732173a6539843914396726352437184a092a03270a940864043a7a98397835273a07380736453a072607287a175a184a18571a4715471a371637153714371a2717031) = box27686_18_gram981_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x218661a5a68586756175762186b996b861a58193857382732173a6539843914396726352437184a092a03270a940864043a7a98397835273a07380736453a072607287a175a184a18571a4715471a371637153714371a2717031 box27686_18_gram981_run0_eq (box27686_18_gram981_run32_eq)

def box27686_18_gram981 : Tree 12 := .close 45 0x218661a5a68586756175762186b996b861a58193857382732173a6539843914396726352437184a092a03270a940864043a7a98397835273a07380736453a072607287a175a184a18571a4715471a371637153714371a2717031
private theorem box27686_18_gram981_checked : box27686_18_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram980_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram981_run (by decide +kernel)

private def box27686_18_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram980_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857395417621983096b861a521738073a653635287a15471537132708640983052738173807364539143607287a175a184a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_18_gram982_run0 : Option (Grid 12) := box27686_18_gram982_run0Rows.map Grid.ofRows
private theorem box27686_18_gram982_run0_eq : (box27686_18_gram980_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857395417621983096b861a521738073a653635287a15471537132708640983052738173807364539143607287a175a184a1a4715471a3716371537143717031)) = box27686_18_gram982_run0 := by decide +kernel

private def box27686_18_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram982_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563759783))).map Grid.toRows)
private def box27686_18_gram982_run32 : Option (Grid 12) := box27686_18_gram982_run32Rows.map Grid.ofRows
private theorem box27686_18_gram982_run32_eq : (box27686_18_gram982_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563759783)) = box27686_18_gram982_run32 := by decide +kernel

private theorem box27686_18_gram982_run : box27686_18_gram980_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b69675867563759783857395417621983096b861a521738073a653635287a15471537132708640983052738173807364539143607287a175a184a1a4715471a3716371537143717031) = box27686_18_gram982_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69675867563759783857395417621983096b861a521738073a653635287a15471537132708640983052738173807364539143607287a175a184a1a4715471a3716371537143717031 box27686_18_gram982_run0_eq (box27686_18_gram982_run32_eq)

def box27686_18_gram982 : Tree 12 := .close 40 0x63b996b8b39898b69675867563759783857395417621983096b861a521738073a653635287a15471537132708640983052738173807364539143607287a175a184a1a4715471a3716371537143717031
private theorem box27686_18_gram982_checked : box27686_18_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram980_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram982_run (by decide +kernel)

def box27686_18_gram980 : Tree 12 := .split 20 0x7653647284a0849098306320427381732173405150313270a07380735073a0726072a37153717031 1 7 (-29066785530429) box27686_18_gram981 box27686_18_gram982
private theorem box27686_18_gram980_checked : box27686_18_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram979_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram980_run box27686_18_gram980_left_eq box27686_18_gram980_right_eq box27686_18_gram981_checked box27686_18_gram982_checked

private def box27686_18_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram979_right.bind (run row27686Orientation.signs 20 0x8173765364724051632042732173503184a0849032709830a07380735073a0726072a37153717031))).map Grid.toRows)
private def box27686_18_gram983_run0 : Option (Grid 12) := box27686_18_gram983_run0Rows.map Grid.ofRows
private theorem box27686_18_gram983_run0_eq : (box27686_18_gram979_right.bind (run row27686Orientation.signs 20 0x8173765364724051632042732173503184a0849032709830a07380735073a0726072a37153717031)) = box27686_18_gram983_run0 := by decide +kernel

private theorem box27686_18_gram983_run : box27686_18_gram979_right.bind (run row27686Orientation.signs 20 0x8173765364724051632042732173503184a0849032709830a07380735073a0726072a37153717031) = box27686_18_gram983_run0 :=
  box27686_18_gram983_run0_eq

private def box27686_18_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram983_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram983_left : Option (Grid 12) := box27686_18_gram983_leftRows.map Grid.ofRows
private theorem box27686_18_gram983_left_eq : splitChild? row27686Orientation.signs box27686_18_gram983_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram983_left := by decide +kernel

private def box27686_18_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram983_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram983_right : Option (Grid 12) := box27686_18_gram983_rightRows.map Grid.ofRows
private theorem box27686_18_gram983_right_eq : splitChild? row27686Orientation.signs box27686_18_gram983_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram983_right := by decide +kernel

private def box27686_18_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram983_left.bind (run row27686Orientation.signs 32 0x6432634142a064906480637086b996b864539843904396725471537143714051973184a092a03270a940864043a742a7a983a0738073507364536472a072607287a175a184a142a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_18_gram984_run0 : Option (Grid 12) := box27686_18_gram984_run0Rows.map Grid.ofRows
private theorem box27686_18_gram984_run0_eq : (box27686_18_gram983_left.bind (run row27686Orientation.signs 32 0x6432634142a064906480637086b996b864539843904396725471537143714051973184a092a03270a940864043a742a7a983a0738073507364536472a072607287a175a184a142a1a4715471a37163714371a2717031)) = box27686_18_gram984_run0 := by decide +kernel

private def box27686_18_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram984_run0.bind (run row27686Orientation.signs 11 0x6432634142a064906480637086b996b8645398439043))).map Grid.toRows)
private def box27686_18_gram984_run32 : Option (Grid 12) := box27686_18_gram984_run32Rows.map Grid.ofRows
private theorem box27686_18_gram984_run32_eq : (box27686_18_gram984_run0.bind (run row27686Orientation.signs 11 0x6432634142a064906480637086b996b8645398439043)) = box27686_18_gram984_run32 := by decide +kernel

private theorem box27686_18_gram984_run : box27686_18_gram983_left.bind (run row27686Orientation.signs 43 0x6432634142a064906480637086b996b864539843904396725471537143714051973184a092a03270a940864043a742a7a983a0738073507364536472a072607287a175a184a142a1a4715471a37163714371a2717031) = box27686_18_gram984_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x6432634142a064906480637086b996b864539843904396725471537143714051973184a092a03270a940864043a742a7a983a0738073507364536472a072607287a175a184a142a1a4715471a37163714371a2717031 box27686_18_gram984_run0_eq (box27686_18_gram984_run32_eq)

def box27686_18_gram984 : Tree 12 := .close 43 0x6432634142a064906480637086b996b864539843904396725471537143714051973184a092a03270a940864043a742a7a983a0738073507364536472a072607287a175a184a142a1a4715471a37163714371a2717031
private theorem box27686_18_gram984_checked : box27686_18_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram983_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram984_run (by decide +kernel)

private def box27686_18_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram983_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978385739541762196b821a761a52173a6539143635287a1857154715371a27121a04390637032708640983032a721a752738173a073807364539043a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_18_gram985_run0 : Option (Grid 12) := box27686_18_gram985_run0Rows.map Grid.ofRows
private theorem box27686_18_gram985_run0_eq : (box27686_18_gram983_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978385739541762196b821a761a52173a6539143635287a1857154715371a27121a04390637032708640983032a721a752738173a073807364539043a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_18_gram985_run0 := by decide +kernel

private def box27686_18_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram985_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967586756375978385739541762196b821a761a52173a65391436352))).map Grid.toRows)
private def box27686_18_gram985_run32 : Option (Grid 12) := box27686_18_gram985_run32Rows.map Grid.ofRows
private theorem box27686_18_gram985_run32_eq : (box27686_18_gram985_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967586756375978385739541762196b821a761a52173a65391436352)) = box27686_18_gram985_run32 := by decide +kernel

private theorem box27686_18_gram985_run : box27686_18_gram983_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b6967586756375978385739541762196b821a761a52173a6539143635287a1857154715371a27121a04390637032708640983032a721a752738173a073807364539043a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_18_gram985_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b6967586756375978385739541762196b821a761a52173a6539143635287a1857154715371a27121a04390637032708640983032a721a752738173a073807364539043a072607287a175a184a1a4715471a371637153714371a2717031 box27686_18_gram985_run0_eq (box27686_18_gram985_run32_eq)

def box27686_18_gram985 : Tree 12 := .close 50 0x63b996b8b39898b6967586756375978385739541762196b821a761a52173a6539143635287a1857154715371a27121a04390637032708640983032a721a752738173a073807364539043a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_18_gram985_checked : box27686_18_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram983_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram985_run (by decide +kernel)

def box27686_18_gram983 : Tree 12 := .split 20 0x8173765364724051632042732173503184a0849032709830a07380735073a0726072a37153717031 1 7 (-29066785530429) box27686_18_gram984 box27686_18_gram985
private theorem box27686_18_gram983_checked : box27686_18_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram979_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram983_run box27686_18_gram983_left_eq box27686_18_gram983_right_eq box27686_18_gram984_checked box27686_18_gram985_checked

def box27686_18_gram979 : Tree 12 := .split 4 0x87a15471403175a1 3 7 (106072225824534) box27686_18_gram980 box27686_18_gram983
private theorem box27686_18_gram979_checked : box27686_18_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram971_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram979_run box27686_18_gram979_left_eq box27686_18_gram979_right_eq box27686_18_gram980_checked box27686_18_gram983_checked

def box27686_18_gram971 : Tree 12 := .split 2 0x91434371 1 10 (80811193547057) box27686_18_gram972 box27686_18_gram979
theorem box27686_18_gram971_checked : box27686_18_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram967_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram971_run box27686_18_gram971_left_eq box27686_18_gram971_right_eq box27686_18_gram972_checked box27686_18_gram979_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
