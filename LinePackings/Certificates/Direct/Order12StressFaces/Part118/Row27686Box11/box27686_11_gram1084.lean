module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1083_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_11_gram1084_run0 : Option (Grid 12) := box27686_11_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1084_run0_eq : (box27686_11_gram1083_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_11_gram1084_run0 := by decide +kernel

private theorem box27686_11_gram1084_run : box27686_11_gram1083_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_11_gram1084_run0 :=
  box27686_11_gram1084_run0_eq

private def box27686_11_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1084_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram1084_left : Option (Grid 12) := box27686_11_gram1084_leftRows.map Grid.ofRows
private theorem box27686_11_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1084_run0 0 0 3 7 (97934230229851) false = box27686_11_gram1084_left := by decide +kernel

private def box27686_11_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1084_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram1084_right : Option (Grid 12) := box27686_11_gram1084_rightRows.map Grid.ofRows
private theorem box27686_11_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1084_run0 0 0 3 7 (97934230229851) true = box27686_11_gram1084_right := by decide +kernel

private def box27686_11_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1084_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_11_gram1085_run0 : Option (Grid 12) := box27686_11_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1085_run0_eq : (box27686_11_gram1084_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_11_gram1085_run0 := by decide +kernel

private theorem box27686_11_gram1085_run : box27686_11_gram1084_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_11_gram1085_run0 :=
  box27686_11_gram1085_run0_eq

private def box27686_11_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1085_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1085_left : Option (Grid 12) := box27686_11_gram1085_leftRows.map Grid.ofRows
private theorem box27686_11_gram1085_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1085_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1085_left := by decide +kernel

private def box27686_11_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1085_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1085_right : Option (Grid 12) := box27686_11_gram1085_rightRows.map Grid.ofRows
private theorem box27686_11_gram1085_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1085_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1085_right := by decide +kernel

private def box27686_11_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1085_left.bind (run row27686Orientation.signs 32 0xb19884a7b18491749783807387a1b781a4818741903184909840b7938193b183917384719031b39891749783807387a198408193917384a091749783807387a1819391739174978387a1819391739174978387a18493819398a0a94080734031327087a3a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_11_gram1086_run0 : Option (Grid 12) := box27686_11_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1086_run0_eq : (box27686_11_gram1085_left.bind (run row27686Orientation.signs 32 0xb19884a7b18491749783807387a1b781a4818741903184909840b7938193b183917384719031b39891749783807387a198408193917384a091749783807387a1819391739174978387a1819391739174978387a18493819398a0a94080734031327087a3a073914375a1a471a371537143717031)) = box27686_11_gram1086_run0 := by decide +kernel

private def box27686_11_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1086_run0.bind (run row27686Orientation.signs 26 0xb19884a7b18491749783807387a1b781a4818741903184909840b7938193b183917384719031b39891749783807387a198408193))).map Grid.toRows)
private def box27686_11_gram1086_run32 : Option (Grid 12) := box27686_11_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1086_run32_eq : (box27686_11_gram1086_run0.bind (run row27686Orientation.signs 26 0xb19884a7b18491749783807387a1b781a4818741903184909840b7938193b183917384719031b39891749783807387a198408193)) = box27686_11_gram1086_run32 := by decide +kernel

private theorem box27686_11_gram1086_run : box27686_11_gram1085_left.bind (run row27686Orientation.signs 58 0xb19884a7b18491749783807387a1b781a4818741903184909840b7938193b183917384719031b39891749783807387a198408193917384a091749783807387a1819391739174978387a1819391739174978387a18493819398a0a94080734031327087a3a073914375a1a471a371537143717031) = box27686_11_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb19884a7b18491749783807387a1b781a4818741903184909840b7938193b183917384719031b39891749783807387a198408193917384a091749783807387a1819391739174978387a1819391739174978387a18493819398a0a94080734031327087a3a073914375a1a471a371537143717031 box27686_11_gram1086_run0_eq (box27686_11_gram1086_run32_eq)

private def box27686_11_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1086_run32 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1086_left : Option (Grid 12) := box27686_11_gram1086_leftRows.map Grid.ofRows
private theorem box27686_11_gram1086_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1086_run32 0 0 1 10 (124419100516100) false = box27686_11_gram1086_left := by decide +kernel

private def box27686_11_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1086_run32 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1086_right : Option (Grid 12) := box27686_11_gram1086_rightRows.map Grid.ofRows
private theorem box27686_11_gram1086_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1086_run32 0 0 1 10 (124419100516100) true = box27686_11_gram1086_right := by decide +kernel

private def box27686_11_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1086_left.bind (run row27686Orientation.signs 12 0x81a787a4817487a184a1a481a4718471874184a084909840))).map Grid.toRows)
private def box27686_11_gram1087_run0 : Option (Grid 12) := box27686_11_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1087_run0_eq : (box27686_11_gram1086_left.bind (run row27686Orientation.signs 12 0x81a787a4817487a184a1a481a4718471874184a084909840)) = box27686_11_gram1087_run0 := by decide +kernel

private theorem box27686_11_gram1087_run : box27686_11_gram1086_left.bind (run row27686Orientation.signs 12 0x81a787a4817487a184a1a481a4718471874184a084909840) = box27686_11_gram1087_run0 :=
  box27686_11_gram1087_run0_eq

def box27686_11_gram1087 : Tree 12 := .close 12 0x81a787a4817487a184a1a481a4718471874184a084909840
private theorem box27686_11_gram1087_checked : box27686_11_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1086_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1087_run (by decide +kernel)

private def box27686_11_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1086_right.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b571957187419731849021809840b19884a782a7b265b184917481939783827352739173807387a175a1b781a4814081b5718741903184909840))).map Grid.toRows)
private def box27686_11_gram1088_run0 : Option (Grid 12) := box27686_11_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1088_run0_eq : (box27686_11_gram1086_right.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b571957187419731849021809840b19884a782a7b265b184917481939783827352739173807387a175a1b781a4814081b5718741903184909840)) = box27686_11_gram1088_run0 := by decide +kernel

private def box27686_11_gram1088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1088_run0.bind (run row27686Orientation.signs 5 0x97b5b7959783b753b562))).map Grid.toRows)
private def box27686_11_gram1088_run32 : Option (Grid 12) := box27686_11_gram1088_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1088_run32_eq : (box27686_11_gram1088_run0.bind (run row27686Orientation.signs 5 0x97b5b7959783b753b562)) = box27686_11_gram1088_run32 := by decide +kernel

private theorem box27686_11_gram1088_run : box27686_11_gram1086_right.bind (run row27686Orientation.signs 37 0x97b5b7959783b753b56287a1b781b281b571957187419731849021809840b19884a782a7b265b184917481939783827352739173807387a175a1b781a4814081b5718741903184909840) = box27686_11_gram1088_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x97b5b7959783b753b56287a1b781b281b571957187419731849021809840b19884a782a7b265b184917481939783827352739173807387a175a1b781a4814081b5718741903184909840 box27686_11_gram1088_run0_eq (box27686_11_gram1088_run32_eq)

def box27686_11_gram1088 : Tree 12 := .close 37 0x97b5b7959783b753b56287a1b781b281b571957187419731849021809840b19884a782a7b265b184917481939783827352739173807387a175a1b781a4814081b5718741903184909840
private theorem box27686_11_gram1088_checked : box27686_11_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1086_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1088_run (by decide +kernel)

def box27686_11_gram1086 : Tree 12 := .split 58 0xb19884a7b18491749783807387a1b781a4818741903184909840b7938193b183917384719031b39891749783807387a198408193917384a091749783807387a1819391739174978387a1819391739174978387a18493819398a0a94080734031327087a3a073914375a1a471a371537143717031 1 10 (124419100516100) box27686_11_gram1087 box27686_11_gram1088
private theorem box27686_11_gram1086_checked : box27686_11_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1085_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1086_run box27686_11_gram1086_left_eq box27686_11_gram1086_right_eq box27686_11_gram1087_checked box27686_11_gram1088_checked

private def box27686_11_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1085_right.bind (run row27686Orientation.signs 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1089_run0 : Option (Grid 12) := box27686_11_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1089_run0_eq : (box27686_11_gram1085_right.bind (run row27686Orientation.signs 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031)) = box27686_11_gram1089_run0 := by decide +kernel

private theorem box27686_11_gram1089_run : box27686_11_gram1085_right.bind (run row27686Orientation.signs 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031) = box27686_11_gram1089_run0 :=
  box27686_11_gram1089_run0_eq

private def box27686_11_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1089_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1089_left : Option (Grid 12) := box27686_11_gram1089_leftRows.map Grid.ofRows
private theorem box27686_11_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1089_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1089_left := by decide +kernel

private def box27686_11_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1089_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1089_right : Option (Grid 12) := box27686_11_gram1089_rightRows.map Grid.ofRows
private theorem box27686_11_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1089_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1089_right := by decide +kernel

private def box27686_11_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1089_left.bind (run row27686Orientation.signs 32 0xb1626152b2818271218082b992b8b19882a7b29752b6b265b184917497838273807387a1b781873192a084909840b597b297b18481939173b792b781957184719731903192a08490a980a940b1849174b7939783b183807387a1a05190315031b3988193527391735371984091749783a273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_11_gram1090_run0 : Option (Grid 12) := box27686_11_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1090_run0_eq : (box27686_11_gram1089_left.bind (run row27686Orientation.signs 32 0xb1626152b2818271218082b992b8b19882a7b29752b6b265b184917497838273807387a1b781873192a084909840b597b297b18481939173b792b781957184719731903192a08490a980a940b1849174b7939783b183807387a1a05190315031b3988193527391735371984091749783a273807387a175a184a1a471a371)) = box27686_11_gram1090_run0 := by decide +kernel

private def box27686_11_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1090_run0.bind (run row27686Orientation.signs 31 0xb1626152b2818271218082b992b8b19882a7b29752b6b265b184917497838273807387a1b781873192a084909840b597b297b18481939173b792b7819571))).map Grid.toRows)
private def box27686_11_gram1090_run32 : Option (Grid 12) := box27686_11_gram1090_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1090_run32_eq : (box27686_11_gram1090_run0.bind (run row27686Orientation.signs 31 0xb1626152b2818271218082b992b8b19882a7b29752b6b265b184917497838273807387a1b781873192a084909840b597b297b18481939173b792b7819571)) = box27686_11_gram1090_run32 := by decide +kernel

private theorem box27686_11_gram1090_run : box27686_11_gram1089_left.bind (run row27686Orientation.signs 63 0xb1626152b2818271218082b992b8b19882a7b29752b6b265b184917497838273807387a1b781873192a084909840b597b297b18481939173b792b781957184719731903192a08490a980a940b1849174b7939783b183807387a1a05190315031b3988193527391735371984091749783a273807387a175a184a1a471a371) = box27686_11_gram1090_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb1626152b2818271218082b992b8b19882a7b29752b6b265b184917497838273807387a1b781873192a084909840b597b297b18481939173b792b781957184719731903192a08490a980a940b1849174b7939783b183807387a1a05190315031b3988193527391735371984091749783a273807387a175a184a1a471a371 box27686_11_gram1090_run0_eq (box27686_11_gram1090_run32_eq)

def box27686_11_gram1090 : Tree 12 := .close 63 0xb1626152b2818271218082b992b8b19882a7b29752b6b265b184917497838273807387a1b781873192a084909840b597b297b18481939173b792b781957184719731903192a08490a980a940b1849174b7939783b183807387a1a05190315031b3988193527391735371984091749783a273807387a175a184a1a471a371
private theorem box27686_11_gram1090_checked : box27686_11_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1089_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1090_run (by decide +kernel)

private def box27686_11_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1089_right.bind (run row27686Orientation.signs 21 0xb3987692a051503192a0a9409840a273537184a043a732a761a5a9839783a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram1091_run0 : Option (Grid 12) := box27686_11_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1091_run0_eq : (box27686_11_gram1089_right.bind (run row27686Orientation.signs 21 0xb3987692a051503192a0a9409840a273537184a043a732a761a5a9839783a073807387a175a1a471a371)) = box27686_11_gram1091_run0 := by decide +kernel

private theorem box27686_11_gram1091_run : box27686_11_gram1089_right.bind (run row27686Orientation.signs 21 0xb3987692a051503192a0a9409840a273537184a043a732a761a5a9839783a073807387a175a1a471a371) = box27686_11_gram1091_run0 :=
  box27686_11_gram1091_run0_eq

private def box27686_11_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1091_run0 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram1091_left : Option (Grid 12) := box27686_11_gram1091_leftRows.map Grid.ofRows
private theorem box27686_11_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1091_run0 0 0 3 7 (91930326432614) false = box27686_11_gram1091_left := by decide +kernel

private def box27686_11_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1091_run0 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram1091_right : Option (Grid 12) := box27686_11_gram1091_rightRows.map Grid.ofRows
private theorem box27686_11_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1091_run0 0 0 3 7 (91930326432614) true = box27686_11_gram1091_right := by decide +kernel

private def box27686_11_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1091_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b28182618621762182a0213086b996b8b39821a761a5b18484938193b183a273a65398439143967263529731862184a092a082a03270a940213043a782a732a721a78193a983a27352738073914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_11_gram1092_run0 : Option (Grid 12) := box27686_11_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1092_run0_eq : (box27686_11_gram1091_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b28182618621762182a0213086b996b8b39821a761a5b18484938193b183a273a65398439143967263529731862184a092a082a03270a940213043a782a732a721a78193a983a27352738073914390436372a072a3715371437170313270)) = box27686_11_gram1092_run0 := by decide +kernel

private def box27686_11_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1092_run0.bind (run row27686Orientation.signs 24 0x81b6b1766175b7939783b183b792b16287a1b28182618621762182a0213086b996b8b39821a761a5b18484938193b183))).map Grid.toRows)
private def box27686_11_gram1092_run32 : Option (Grid 12) := box27686_11_gram1092_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1092_run32_eq : (box27686_11_gram1092_run0.bind (run row27686Orientation.signs 24 0x81b6b1766175b7939783b183b792b16287a1b28182618621762182a0213086b996b8b39821a761a5b18484938193b183)) = box27686_11_gram1092_run32 := by decide +kernel

private theorem box27686_11_gram1092_run : box27686_11_gram1091_left.bind (run row27686Orientation.signs 56 0x81b6b1766175b7939783b183b792b16287a1b28182618621762182a0213086b996b8b39821a761a5b18484938193b183a273a65398439143967263529731862184a092a082a03270a940213043a782a732a721a78193a983a27352738073914390436372a072a3715371437170313270) = box27686_11_gram1092_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x81b6b1766175b7939783b183b792b16287a1b28182618621762182a0213086b996b8b39821a761a5b18484938193b183a273a65398439143967263529731862184a092a082a03270a940213043a782a732a721a78193a983a27352738073914390436372a072a3715371437170313270 box27686_11_gram1092_run0_eq (box27686_11_gram1092_run32_eq)

def box27686_11_gram1092 : Tree 12 := .close 56 0x81b6b1766175b7939783b183b792b16287a1b28182618621762182a0213086b996b8b39821a761a5b18484938193b183a273a65398439143967263529731862184a092a082a03270a940213043a782a732a721a78193a983a27352738073914390436372a072a3715371437170313270
private theorem box27686_11_gram1092_checked : box27686_11_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1091_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1092_run (by decide +kernel)

private def box27686_11_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1091_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a1957197418621762182a098402130321021a761a584938193a273807391439043769296724031a62184a092a03270213043a732a721a7a072a37197317031))).map Grid.toRows)
private def box27686_11_gram1093_run0 : Option (Grid 12) := box27686_11_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1093_run0_eq : (box27686_11_gram1091_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a1957197418621762182a098402130321021a761a584938193a273807391439043769296724031a62184a092a03270213043a732a721a7a072a37197317031)) = box27686_11_gram1093_run0 := by decide +kernel

private def box27686_11_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1093_run0.bind (run row27686Orientation.signs 5 0x98b69675867597838573))).map Grid.toRows)
private def box27686_11_gram1093_run32 : Option (Grid 12) := box27686_11_gram1093_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1093_run32_eq : (box27686_11_gram1093_run0.bind (run row27686Orientation.signs 5 0x98b69675867597838573)) = box27686_11_gram1093_run32 := by decide +kernel

private theorem box27686_11_gram1093_run : box27686_11_gram1091_right.bind (run row27686Orientation.signs 37 0x98b6967586759783857387a1957197418621762182a098402130321021a761a584938193a273807391439043769296724031a62184a092a03270213043a732a721a7a072a37197317031) = box27686_11_gram1093_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6967586759783857387a1957197418621762182a098402130321021a761a584938193a273807391439043769296724031a62184a092a03270213043a732a721a7a072a37197317031 box27686_11_gram1093_run0_eq (box27686_11_gram1093_run32_eq)

def box27686_11_gram1093 : Tree 12 := .close 37 0x98b6967586759783857387a1957197418621762182a098402130321021a761a584938193a273807391439043769296724031a62184a092a03270213043a732a721a7a072a37197317031
private theorem box27686_11_gram1093_checked : box27686_11_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1091_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1093_run (by decide +kernel)

def box27686_11_gram1091 : Tree 12 := .split 21 0xb3987692a051503192a0a9409840a273537184a043a732a761a5a9839783a073807387a175a1a471a371 3 7 (91930326432614) box27686_11_gram1092 box27686_11_gram1093
private theorem box27686_11_gram1091_checked : box27686_11_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1089_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1091_run box27686_11_gram1091_left_eq box27686_11_gram1091_right_eq box27686_11_gram1092_checked box27686_11_gram1093_checked

def box27686_11_gram1089 : Tree 12 := .split 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031 1 10 (124419100516100) box27686_11_gram1090 box27686_11_gram1091
private theorem box27686_11_gram1089_checked : box27686_11_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1085_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1089_run box27686_11_gram1089_left_eq box27686_11_gram1089_right_eq box27686_11_gram1090_checked box27686_11_gram1091_checked

def box27686_11_gram1085 : Tree 12 := .split 3 0x923043a7a371 1 7 (-54488759318378) box27686_11_gram1086 box27686_11_gram1089
private theorem box27686_11_gram1085_checked : box27686_11_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1084_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1085_run box27686_11_gram1085_left_eq box27686_11_gram1085_right_eq box27686_11_gram1086_checked box27686_11_gram1089_checked

private def box27686_11_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1084_right.bind (run row27686Orientation.signs 4 0x4031923043a7a371))).map Grid.toRows)
private def box27686_11_gram1094_run0 : Option (Grid 12) := box27686_11_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1094_run0_eq : (box27686_11_gram1084_right.bind (run row27686Orientation.signs 4 0x4031923043a7a371)) = box27686_11_gram1094_run0 := by decide +kernel

private theorem box27686_11_gram1094_run : box27686_11_gram1084_right.bind (run row27686Orientation.signs 4 0x4031923043a7a371) = box27686_11_gram1094_run0 :=
  box27686_11_gram1094_run0_eq

private def box27686_11_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1094_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1094_left : Option (Grid 12) := box27686_11_gram1094_leftRows.map Grid.ofRows
private theorem box27686_11_gram1094_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1094_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1094_left := by decide +kernel

private def box27686_11_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1094_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1094_right : Option (Grid 12) := box27686_11_gram1094_rightRows.map Grid.ofRows
private theorem box27686_11_gram1094_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1094_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1094_right := by decide +kernel

private def box27686_11_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1094_left.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a0804384a032708493819380739143537170515031403198a0a94087a3a273a073807375a1a471a371637153714371327175317031))).map Grid.toRows)
private def box27686_11_gram1095_run0 : Option (Grid 12) := box27686_11_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1095_run0_eq : (box27686_11_gram1094_left.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a0804384a032708493819380739143537170515031403198a0a94087a3a273a073807375a1a471a371637153714371327175317031)) = box27686_11_gram1095_run0 := by decide +kernel

private def box27686_11_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1095_run0.bind (run row27686Orientation.signs 2 0x804384a0))).map Grid.toRows)
private def box27686_11_gram1095_run32 : Option (Grid 12) := box27686_11_gram1095_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1095_run32_eq : (box27686_11_gram1095_run0.bind (run row27686Orientation.signs 2 0x804384a0)) = box27686_11_gram1095_run32 := by decide +kernel

private theorem box27686_11_gram1095_run : box27686_11_gram1094_left.bind (run row27686Orientation.signs 34 0x804384a0804384a0804384a0804384a0804384a032708493819380739143537170515031403198a0a94087a3a273a073807375a1a471a371637153714371327175317031) = box27686_11_gram1095_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x804384a0804384a0804384a0804384a0804384a032708493819380739143537170515031403198a0a94087a3a273a073807375a1a471a371637153714371327175317031 box27686_11_gram1095_run0_eq (box27686_11_gram1095_run32_eq)

private def box27686_11_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1095_run32 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1095_left : Option (Grid 12) := box27686_11_gram1095_leftRows.map Grid.ofRows
private theorem box27686_11_gram1095_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1095_run32 0 0 1 10 (124419100516100) false = box27686_11_gram1095_left := by decide +kernel

private def box27686_11_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1095_run32 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1095_right : Option (Grid 12) := box27686_11_gram1095_rightRows.map Grid.ofRows
private theorem box27686_11_gram1095_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1095_run32 0 0 1 10 (124419100516100) true = box27686_11_gram1095_right := by decide +kernel

private def box27686_11_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1095_left.bind (run row27686Orientation.signs 21 0x90849083807370a287a184a0984090a880a4a084819384a08490a940984091749783807387a1a471a051))).map Grid.toRows)
private def box27686_11_gram1096_run0 : Option (Grid 12) := box27686_11_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1096_run0_eq : (box27686_11_gram1095_left.bind (run row27686Orientation.signs 21 0x90849083807370a287a184a0984090a880a4a084819384a08490a940984091749783807387a1a471a051)) = box27686_11_gram1096_run0 := by decide +kernel

private theorem box27686_11_gram1096_run : box27686_11_gram1095_left.bind (run row27686Orientation.signs 21 0x90849083807370a287a184a0984090a880a4a084819384a08490a940984091749783807387a1a471a051) = box27686_11_gram1096_run0 :=
  box27686_11_gram1096_run0_eq

def box27686_11_gram1096 : Tree 12 := .close 21 0x90849083807370a287a184a0984090a880a4a084819384a08490a940984091749783807387a1a471a051
private theorem box27686_11_gram1096_checked : box27686_11_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1095_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1096_run (by decide +kernel)

private def box27686_11_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1095_right.bind (run row27686Orientation.signs 32 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a0a340213043a732a7a6755273a073804375a154a1a471a371a05184a0))).map Grid.toRows)
private def box27686_11_gram1097_run0 : Option (Grid 12) := box27686_11_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1097_run0_eq : (box27686_11_gram1095_right.bind (run row27686Orientation.signs 32 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a0a340213043a732a7a6755273a073804375a154a1a471a371a05184a0)) = box27686_11_gram1097_run0 := by decide +kernel

private def box27686_11_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1097_run0.bind (run row27686Orientation.signs 32 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a9406320))).map Grid.toRows)
private def box27686_11_gram1097_run32 : Option (Grid 12) := box27686_11_gram1097_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1097_run32_eq : (box27686_11_gram1097_run0.bind (run row27686Orientation.signs 32 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a9406320)) = box27686_11_gram1097_run32 := by decide +kernel

private def box27686_11_gram1097_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1097_run32.bind (run row27686Orientation.signs 5 0x21868675617581938573))).map Grid.toRows)
private def box27686_11_gram1097_run64 : Option (Grid 12) := box27686_11_gram1097_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1097_run64_eq : (box27686_11_gram1097_run32.bind (run row27686Orientation.signs 5 0x21868675617581938573)) = box27686_11_gram1097_run64 := by decide +kernel

private theorem box27686_11_gram1097_run : box27686_11_gram1095_right.bind (run row27686Orientation.signs 69 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a0a340213043a732a7a6755273a073804375a154a1a471a371a05184a0) = box27686_11_gram1097_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a0a340213043a732a7a6755273a073804375a154a1a471a371a05184a0 box27686_11_gram1097_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a9406320 box27686_11_gram1097_run32_eq (box27686_11_gram1097_run64_eq))

def box27686_11_gram1097 : Tree 12 := .close 69 0x21868675617581938573914387a187418541762184a082a0213086b996b843a732a761a596a384938193a65376539843914380436352a451a35143515431862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a0a340213043a732a7a6755273a073804375a154a1a471a371a05184a0
private theorem box27686_11_gram1097_checked : box27686_11_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1095_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1097_run (by decide +kernel)

def box27686_11_gram1095 : Tree 12 := .split 34 0x804384a0804384a0804384a0804384a0804384a032708493819380739143537170515031403198a0a94087a3a273a073807375a1a471a371637153714371327175317031 1 10 (124419100516100) box27686_11_gram1096 box27686_11_gram1097
private theorem box27686_11_gram1095_checked : box27686_11_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1094_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1095_run box27686_11_gram1095_left_eq box27686_11_gram1095_right_eq box27686_11_gram1096_checked box27686_11_gram1097_checked

private def box27686_11_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1094_right.bind (run row27686Orientation.signs 7 0x327032a7a273a371437197317031))).map Grid.toRows)
private def box27686_11_gram1098_run0 : Option (Grid 12) := box27686_11_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1098_run0_eq : (box27686_11_gram1094_right.bind (run row27686Orientation.signs 7 0x327032a7a273a371437197317031)) = box27686_11_gram1098_run0 := by decide +kernel

private theorem box27686_11_gram1098_run : box27686_11_gram1094_right.bind (run row27686Orientation.signs 7 0x327032a7a273a371437197317031) = box27686_11_gram1098_run0 :=
  box27686_11_gram1098_run0_eq

private def box27686_11_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1098_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1098_left : Option (Grid 12) := box27686_11_gram1098_leftRows.map Grid.ofRows
private theorem box27686_11_gram1098_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1098_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1098_left := by decide +kernel

private def box27686_11_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1098_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1098_right : Option (Grid 12) := box27686_11_gram1098_rightRows.map Grid.ofRows
private theorem box27686_11_gram1098_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1098_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1098_right := by decide +kernel

private def box27686_11_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1098_left.bind (run row27686Orientation.signs 32 0x819391749783769287a192a08490a9808193984091749783807387a181939174978387a181939174978387a18193a27184a0a940213091749783807387a1a05150318193914353717051403198a0a94043a7a073807375a1a471a051))).map Grid.toRows)
private def box27686_11_gram1099_run0 : Option (Grid 12) := box27686_11_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1099_run0_eq : (box27686_11_gram1098_left.bind (run row27686Orientation.signs 32 0x819391749783769287a192a08490a9808193984091749783807387a181939174978387a181939174978387a18193a27184a0a940213091749783807387a1a05150318193914353717051403198a0a94043a7a073807375a1a471a051)) = box27686_11_gram1099_run0 := by decide +kernel

private def box27686_11_gram1099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1099_run0.bind (run row27686Orientation.signs 14 0x819391749783769287a192a08490a9808193984091749783807387a1))).map Grid.toRows)
private def box27686_11_gram1099_run32 : Option (Grid 12) := box27686_11_gram1099_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1099_run32_eq : (box27686_11_gram1099_run0.bind (run row27686Orientation.signs 14 0x819391749783769287a192a08490a9808193984091749783807387a1)) = box27686_11_gram1099_run32 := by decide +kernel

private theorem box27686_11_gram1099_run : box27686_11_gram1098_left.bind (run row27686Orientation.signs 46 0x819391749783769287a192a08490a9808193984091749783807387a181939174978387a181939174978387a18193a27184a0a940213091749783807387a1a05150318193914353717051403198a0a94043a7a073807375a1a471a051) = box27686_11_gram1099_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x819391749783769287a192a08490a9808193984091749783807387a181939174978387a181939174978387a18193a27184a0a940213091749783807387a1a05150318193914353717051403198a0a94043a7a073807375a1a471a051 box27686_11_gram1099_run0_eq (box27686_11_gram1099_run32_eq)

private def box27686_11_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1099_run32 0 0 3 7 (103938134027088) false).map Grid.toRows)
private def box27686_11_gram1099_left : Option (Grid 12) := box27686_11_gram1099_leftRows.map Grid.ofRows
private theorem box27686_11_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1099_run32 0 0 3 7 (103938134027088) false = box27686_11_gram1099_left := by decide +kernel

private def box27686_11_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1099_run32 0 0 3 7 (103938134027088) true).map Grid.toRows)
private def box27686_11_gram1099_right : Option (Grid 12) := box27686_11_gram1099_rightRows.map Grid.ofRows
private theorem box27686_11_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1099_run32 0 0 3 7 (103938134027088) true = box27686_11_gram1099_right := by decide +kernel

private def box27686_11_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1099_left.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143904396726472615287a19731403184a092a042a0a98032709840213043a732a7917481939783a2735273a07380739143a072607287a1a3715371437170313270))).map Grid.toRows)
private def box27686_11_gram1100_run0 : Option (Grid 12) := box27686_11_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1100_run0_eq : (box27686_11_gram1099_left.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143904396726472615287a19731403184a092a042a0a98032709840213043a732a7917481939783a2735273a07380739143a072607287a1a3715371437170313270)) = box27686_11_gram1100_run0 := by decide +kernel

private def box27686_11_gram1100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1100_run0.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143))).map Grid.toRows)
private def box27686_11_gram1100_run32 : Option (Grid 12) := box27686_11_gram1100_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1100_run32_eq : (box27686_11_gram1100_run0.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143)) = box27686_11_gram1100_run32 := by decide +kernel

private def box27686_11_gram1100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1100_run32.bind (run row27686Orientation.signs 12 0x64a06490a6809680a48064809840a620861086b960a996b8))).map Grid.toRows)
private def box27686_11_gram1100_run64 : Option (Grid 12) := box27686_11_gram1100_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1100_run64_eq : (box27686_11_gram1100_run32.bind (run row27686Orientation.signs 12 0x64a06490a6809680a48064809840a620861086b960a996b8)) = box27686_11_gram1100_run64 := by decide +kernel

private theorem box27686_11_gram1100_run : box27686_11_gram1099_left.bind (run row27686Orientation.signs 76 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143904396726472615287a19731403184a092a042a0a98032709840213043a732a7917481939783a2735273a07380739143a072607287a1a3715371437170313270) = box27686_11_gram1100_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143904396726472615287a19731403184a092a042a0a98032709840213043a732a7917481939783a2735273a07380739143a072607287a1a3715371437170313270 box27686_11_gram1100_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143 box27686_11_gram1100_run32_eq (box27686_11_gram1100_run64_eq))

def box27686_11_gram1100 : Tree 12 := .close 76 0x64a06490a6809680a48064809840a620861086b960a996b8a68561758173807376929672615287a185a152a197319031862184a092a082a0a980a9409840213086b991748493819397838573a27382738173807398439143904396726472615287a19731403184a092a042a0a98032709840213043a732a7917481939783a2735273a07380739143a072607287a1a3715371437170313270
private theorem box27686_11_gram1100_checked : box27686_11_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1099_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1100_run (by decide +kernel)

private def box27686_11_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1099_right.bind (run row27686Orientation.signs 32 0xb1766175b765b183b573b763b753b792b562b162635252a1b281762192a02130b398b19761a5b2a3b79381939783b18382735273a65398439143b792635287a152a1a271973184a0a98032702130b39843a732a79174978352738173a0738073637287a1a37163715371873170319840))).map Grid.toRows)
private def box27686_11_gram1101_run0 : Option (Grid 12) := box27686_11_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1101_run0_eq : (box27686_11_gram1099_right.bind (run row27686Orientation.signs 32 0xb1766175b765b183b573b763b753b792b562b162635252a1b281762192a02130b398b19761a5b2a3b79381939783b18382735273a65398439143b792635287a152a1a271973184a0a98032702130b39843a732a79174978352738173a0738073637287a1a37163715371873170319840)) = box27686_11_gram1101_run0 := by decide +kernel

private def box27686_11_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1101_run0.bind (run row27686Orientation.signs 24 0xb1766175b765b183b573b763b753b792b562b162635252a1b281762192a02130b398b19761a5b2a3b79381939783b183))).map Grid.toRows)
private def box27686_11_gram1101_run32 : Option (Grid 12) := box27686_11_gram1101_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1101_run32_eq : (box27686_11_gram1101_run0.bind (run row27686Orientation.signs 24 0xb1766175b765b183b573b763b753b792b562b162635252a1b281762192a02130b398b19761a5b2a3b79381939783b183)) = box27686_11_gram1101_run32 := by decide +kernel

private theorem box27686_11_gram1101_run : box27686_11_gram1099_right.bind (run row27686Orientation.signs 56 0xb1766175b765b183b573b763b753b792b562b162635252a1b281762192a02130b398b19761a5b2a3b79381939783b18382735273a65398439143b792635287a152a1a271973184a0a98032702130b39843a732a79174978352738173a0738073637287a1a37163715371873170319840) = box27686_11_gram1101_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb1766175b765b183b573b763b753b792b562b162635252a1b281762192a02130b398b19761a5b2a3b79381939783b18382735273a65398439143b792635287a152a1a271973184a0a98032702130b39843a732a79174978352738173a0738073637287a1a37163715371873170319840 box27686_11_gram1101_run0_eq (box27686_11_gram1101_run32_eq)

def box27686_11_gram1101 : Tree 12 := .close 56 0xb1766175b765b183b573b763b753b792b562b162635252a1b281762192a02130b398b19761a5b2a3b79381939783b18382735273a65398439143b792635287a152a1a271973184a0a98032702130b39843a732a79174978352738173a0738073637287a1a37163715371873170319840
private theorem box27686_11_gram1101_checked : box27686_11_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1099_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1101_run (by decide +kernel)

def box27686_11_gram1099 : Tree 12 := .split 46 0x819391749783769287a192a08490a9808193984091749783807387a181939174978387a181939174978387a18193a27184a0a940213091749783807387a1a05150318193914353717051403198a0a94043a7a073807375a1a471a051 3 7 (103938134027088) box27686_11_gram1100 box27686_11_gram1101
private theorem box27686_11_gram1099_checked : box27686_11_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1098_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1099_run box27686_11_gram1099_left_eq box27686_11_gram1099_right_eq box27686_11_gram1100_checked box27686_11_gram1101_checked

private def box27686_11_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1098_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a9838573a3729671a271a6217621a321a9402130321021a761a587a3a271a0515031a6212130321021a79143615252a15371a2715271403198a0a940213043a732a7a073807375a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram1102_run0 : Option (Grid 12) := box27686_11_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1102_run0_eq : (box27686_11_gram1098_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a9838573a3729671a271a6217621a321a9402130321021a761a587a3a271a0515031a6212130321021a79143615252a15371a2715271403198a0a940213043a732a7a073807375a1a471a371a051)) = box27686_11_gram1102_run0 := by decide +kernel

private def box27686_11_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1102_run0.bind (run row27686Orientation.signs 11 0x98b686a598a385a3a9838573a3729671a271a6217621))).map Grid.toRows)
private def box27686_11_gram1102_run32 : Option (Grid 12) := box27686_11_gram1102_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1102_run32_eq : (box27686_11_gram1102_run0.bind (run row27686Orientation.signs 11 0x98b686a598a385a3a9838573a3729671a271a6217621)) = box27686_11_gram1102_run32 := by decide +kernel

private theorem box27686_11_gram1102_run : box27686_11_gram1098_right.bind (run row27686Orientation.signs 43 0x98b686a598a385a3a9838573a3729671a271a6217621a321a9402130321021a761a587a3a271a0515031a6212130321021a79143615252a15371a2715271403198a0a940213043a732a7a073807375a1a471a371a051) = box27686_11_gram1102_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b686a598a385a3a9838573a3729671a271a6217621a321a9402130321021a761a587a3a271a0515031a6212130321021a79143615252a15371a2715271403198a0a940213043a732a7a073807375a1a471a371a051 box27686_11_gram1102_run0_eq (box27686_11_gram1102_run32_eq)

def box27686_11_gram1102 : Tree 12 := .close 43 0x98b686a598a385a3a9838573a3729671a271a6217621a321a9402130321021a761a587a3a271a0515031a6212130321021a79143615252a15371a2715271403198a0a940213043a732a7a073807375a1a471a371a051
private theorem box27686_11_gram1102_checked : box27686_11_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1098_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1102_run (by decide +kernel)

def box27686_11_gram1098 : Tree 12 := .split 7 0x327032a7a273a371437197317031 1 10 (124419100516100) box27686_11_gram1099 box27686_11_gram1102
private theorem box27686_11_gram1098_checked : box27686_11_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1094_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1098_run box27686_11_gram1098_left_eq box27686_11_gram1098_right_eq box27686_11_gram1099_checked box27686_11_gram1102_checked

def box27686_11_gram1094 : Tree 12 := .split 4 0x4031923043a7a371 1 7 (-54488759318378) box27686_11_gram1095 box27686_11_gram1098
private theorem box27686_11_gram1094_checked : box27686_11_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1084_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1094_run box27686_11_gram1094_left_eq box27686_11_gram1094_right_eq box27686_11_gram1095_checked box27686_11_gram1098_checked

def box27686_11_gram1084 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (97934230229851) box27686_11_gram1085 box27686_11_gram1094
theorem box27686_11_gram1084_checked : box27686_11_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1083_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1084_run box27686_11_gram1084_left_eq box27686_11_gram1084_right_eq box27686_11_gram1085_checked box27686_11_gram1094_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
