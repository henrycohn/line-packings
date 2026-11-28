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
private theorem box27686_18_gram1132_run : box27686_18_gram1118_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1118_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1118_right

private def box27686_18_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1118_right 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram1132_left : Option (Grid 12) := box27686_18_gram1132_leftRows.map Grid.ofRows
private theorem box27686_18_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1118_right 0 0 3 7 (52482361949914) false = box27686_18_gram1132_left := by decide +kernel

private def box27686_18_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1118_right 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram1132_right : Option (Grid 12) := box27686_18_gram1132_rightRows.map Grid.ofRows
private theorem box27686_18_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1118_right 0 0 3 7 (52482361949914) true = box27686_18_gram1132_right := by decide +kernel

private def box27686_18_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1132_left.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
private def box27686_18_gram1133_run0 : Option (Grid 12) := box27686_18_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1133_run0_eq : (box27686_18_gram1132_left.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_18_gram1133_run0 := by decide +kernel

private theorem box27686_18_gram1133_run : box27686_18_gram1132_left.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_18_gram1133_run0 :=
  box27686_18_gram1133_run0_eq

private def box27686_18_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1133_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1133_left : Option (Grid 12) := box27686_18_gram1133_leftRows.map Grid.ofRows
private theorem box27686_18_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1133_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1133_left := by decide +kernel

private def box27686_18_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1133_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1133_right : Option (Grid 12) := box27686_18_gram1133_rightRows.map Grid.ofRows
private theorem box27686_18_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1133_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1133_right := by decide +kernel

private def box27686_18_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1133_left.bind (run row27686Orientation.signs 22 0x984084a78793849380739840974084a787a384939273a341403132709810807350739143a471437197317031))).map Grid.toRows)
private def box27686_18_gram1134_run0 : Option (Grid 12) := box27686_18_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1134_run0_eq : (box27686_18_gram1133_left.bind (run row27686Orientation.signs 22 0x984084a78793849380739840974084a787a384939273a341403132709810807350739143a471437197317031)) = box27686_18_gram1134_run0 := by decide +kernel

private theorem box27686_18_gram1134_run : box27686_18_gram1133_left.bind (run row27686Orientation.signs 22 0x984084a78793849380739840974084a787a384939273a341403132709810807350739143a471437197317031) = box27686_18_gram1134_run0 :=
  box27686_18_gram1134_run0_eq

private def box27686_18_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1134_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1134_left : Option (Grid 12) := box27686_18_gram1134_leftRows.map Grid.ofRows
private theorem box27686_18_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1134_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1134_left := by decide +kernel

private def box27686_18_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1134_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1134_right : Option (Grid 12) := box27686_18_gram1134_rightRows.map Grid.ofRows
private theorem box27686_18_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1134_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1134_right := by decide +kernel

private def box27686_18_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1134_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba81b198b265b183b573b792b398b79498a3819397839873a94087a392a390a3a983a27352735371a34192a0a9409140a07375a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1135_run0 : Option (Grid 12) := box27686_18_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1135_run0_eq : (box27686_18_gram1134_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba81b198b265b183b573b792b398b79498a3819397839873a94087a392a390a3a983a27352735371a34192a0a9409140a07375a1a471a051a341)) = box27686_18_gram1135_run0 := by decide +kernel

private def box27686_18_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1135_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_18_gram1135_run32 : Option (Grid 12) := box27686_18_gram1135_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1135_run32_eq : (box27686_18_gram1135_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_18_gram1135_run32 := by decide +kernel

private theorem box27686_18_gram1135_run : box27686_18_gram1134_left.bind (run row27686Orientation.signs 33 0x52b6b2a3b573b792ba81b198b265b183b573b792b398b79498a3819397839873a94087a392a390a3a983a27352735371a34192a0a9409140a07375a1a471a051a341) = box27686_18_gram1135_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573b792ba81b198b265b183b573b792b398b79498a3819397839873a94087a392a390a3a983a27352735371a34192a0a9409140a07375a1a471a051a341 box27686_18_gram1135_run0_eq (box27686_18_gram1135_run32_eq)

def box27686_18_gram1135 : Tree 12 := .close 33 0x52b6b2a3b573b792ba81b198b265b183b573b792b398b79498a3819397839873a94087a392a390a3a983a27352735371a34192a0a9409140a07375a1a471a051a341
private theorem box27686_18_gram1135_checked : box27686_18_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1134_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1135_run (by decide +kernel)

private def box27686_18_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1134_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a59671a651a6217621974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a65391436352527363725371a341403132a0a94043a7a273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1136_run0 : Option (Grid 12) := box27686_18_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1136_run0_eq : (box27686_18_gram1134_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a59671a651a6217621974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a65391436352527363725371a341403132a0a94043a7a273a07375a182a1a471a051a341)) = box27686_18_gram1136_run0 := by decide +kernel

private def box27686_18_gram1136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1136_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b961a59671a651a6217621974061a590a381939873))).map Grid.toRows)
private def box27686_18_gram1136_run32 : Option (Grid 12) := box27686_18_gram1136_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1136_run32_eq : (box27686_18_gram1136_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b961a59671a651a6217621974061a590a381939873)) = box27686_18_gram1136_run32 := by decide +kernel

private theorem box27686_18_gram1136_run : box27686_18_gram1134_right.bind (run row27686Orientation.signs 48 0x96b898b696718621762186b961a59671a651a6217621974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a65391436352527363725371a341403132a0a94043a7a273a07375a182a1a471a051a341) = box27686_18_gram1136_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b696718621762186b961a59671a651a6217621974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a65391436352527363725371a341403132a0a94043a7a273a07375a182a1a471a051a341 box27686_18_gram1136_run0_eq (box27686_18_gram1136_run32_eq)

def box27686_18_gram1136 : Tree 12 := .close 48 0x96b898b696718621762186b961a59671a651a6217621974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a65391436352527363725371a341403132a0a94043a7a273a07375a182a1a471a051a341
private theorem box27686_18_gram1136_checked : box27686_18_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1134_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1136_run (by decide +kernel)

def box27686_18_gram1134 : Tree 12 := .split 22 0x984084a78793849380739840974084a787a384939273a341403132709810807350739143a471437197317031 1 10 (149803737569230) box27686_18_gram1135 box27686_18_gram1136
private theorem box27686_18_gram1134_checked : box27686_18_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1133_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1134_run box27686_18_gram1134_left_eq box27686_18_gram1134_right_eq box27686_18_gram1135_checked box27686_18_gram1136_checked

private def box27686_18_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1133_right.bind (run row27686Orientation.signs 11 0x2173637253715041973140313270914375a143717031))).map Grid.toRows)
private def box27686_18_gram1137_run0 : Option (Grid 12) := box27686_18_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1137_run0_eq : (box27686_18_gram1133_right.bind (run row27686Orientation.signs 11 0x2173637253715041973140313270914375a143717031)) = box27686_18_gram1137_run0 := by decide +kernel

private theorem box27686_18_gram1137_run : box27686_18_gram1133_right.bind (run row27686Orientation.signs 11 0x2173637253715041973140313270914375a143717031) = box27686_18_gram1137_run0 :=
  box27686_18_gram1137_run0_eq

private def box27686_18_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1137_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1137_left : Option (Grid 12) := box27686_18_gram1137_leftRows.map Grid.ofRows
private theorem box27686_18_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1137_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1137_left := by decide +kernel

private def box27686_18_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1137_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1137_right : Option (Grid 12) := box27686_18_gram1137_rightRows.map Grid.ofRows
private theorem box27686_18_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1137_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1137_right := by decide +kernel

private def box27686_18_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1137_left.bind (run row27686Orientation.signs 32 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983a621a940984061a590a38493a983827380738471a621a940984084a761a587a380a3a273a65391436352a051a3415031403143a752735371a34175a182a1a471))).map Grid.toRows)
private def box27686_18_gram1138_run0 : Option (Grid 12) := box27686_18_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1138_run0_eq : (box27686_18_gram1137_left.bind (run row27686Orientation.signs 32 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983a621a940984061a590a38493a983827380738471a621a940984084a761a587a380a3a273a65391436352a051a3415031403143a752735371a34175a182a1a471)) = box27686_18_gram1138_run0 := by decide +kernel

private def box27686_18_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1138_run0.bind (run row27686Orientation.signs 32 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983))).map Grid.toRows)
private def box27686_18_gram1138_run32 : Option (Grid 12) := box27686_18_gram1138_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1138_run32_eq : (box27686_18_gram1138_run0.bind (run row27686Orientation.signs 32 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983)) = box27686_18_gram1138_run32 := by decide +kernel

private def box27686_18_gram1138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1138_run32.bind (run row27686Orientation.signs 14 0x816286919671986197618261762186b996b898b661a59671a6218621))).map Grid.toRows)
private def box27686_18_gram1138_run64 : Option (Grid 12) := box27686_18_gram1138_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1138_run64_eq : (box27686_18_gram1138_run32.bind (run row27686Orientation.signs 14 0x816286919671986197618261762186b996b898b661a59671a6218621)) = box27686_18_gram1138_run64 := by decide +kernel

private theorem box27686_18_gram1138_run : box27686_18_gram1137_left.bind (run row27686Orientation.signs 78 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983a621a940984061a590a38493a983827380738471a621a940984084a761a587a380a3a273a65391436352a051a3415031403143a752735371a34175a182a1a471) = box27686_18_gram1138_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983a621a940984061a590a38493a983827380738471a621a940984084a761a587a380a3a273a65391436352a051a3415031403143a752735371a34175a182a1a471 box27686_18_gram1138_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983 box27686_18_gram1138_run32_eq (box27686_18_gram1138_run64_eq))

def box27686_18_gram1138 : Tree 12 := .close 78 0x816286919671986197618261762186b996b898b661a59671a6218621762186b996b898b661a5819396718261a6218621762186b961a59671a62176219740914061a590a38193987376a2a621a9409740914061a5a62161a590a3a983a621a940984061a590a38493a983827380738471a621a940984084a761a587a380a3a273a65391436352a051a3415031403143a752735371a34175a182a1a471
private theorem box27686_18_gram1138_checked : box27686_18_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1137_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1138_run (by decide +kernel)

private def box27686_18_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1137_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a598739671a651862176219740914086b961a5819398739671974190314031a62176219740914043a761a587a3a3414031a62161a582739143904376a2a621984043a761a587a38493a2738073a6539043635284715371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1139_run0 : Option (Grid 12) := box27686_18_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1139_run0_eq : (box27686_18_gram1137_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a598739671a651862176219740914086b961a5819398739671974190314031a62176219740914043a761a587a3a3414031a62161a582739143904376a2a621984043a761a587a38493a2738073a6539043635284715371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341)) = box27686_18_gram1139_run0 := by decide +kernel

private def box27686_18_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1139_run0.bind (run row27686Orientation.signs 31 0x869186b996b898b661a598739671a651862176219740914086b961a5819398739671974190314031a62176219740914043a761a587a3a3414031a62161a5))).map Grid.toRows)
private def box27686_18_gram1139_run32 : Option (Grid 12) := box27686_18_gram1139_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1139_run32_eq : (box27686_18_gram1139_run0.bind (run row27686Orientation.signs 31 0x869186b996b898b661a598739671a651862176219740914086b961a5819398739671974190314031a62176219740914043a761a587a3a3414031a62161a5)) = box27686_18_gram1139_run32 := by decide +kernel

private theorem box27686_18_gram1139_run : box27686_18_gram1137_right.bind (run row27686Orientation.signs 63 0x869186b996b898b661a598739671a651862176219740914086b961a5819398739671974190314031a62176219740914043a761a587a3a3414031a62161a582739143904376a2a621984043a761a587a38493a2738073a6539043635284715371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341) = box27686_18_gram1139_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x869186b996b898b661a598739671a651862176219740914086b961a5819398739671974190314031a62176219740914043a761a587a3a3414031a62161a582739143904376a2a621984043a761a587a38493a2738073a6539043635284715371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341 box27686_18_gram1139_run0_eq (box27686_18_gram1139_run32_eq)

def box27686_18_gram1139 : Tree 12 := .close 63 0x869186b996b898b661a598739671a651862176219740914086b961a5819398739671974190314031a62176219740914043a761a587a3a3414031a62161a582739143904376a2a621984043a761a587a38493a2738073a6539043635284715371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341
private theorem box27686_18_gram1139_checked : box27686_18_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1137_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1139_run (by decide +kernel)

def box27686_18_gram1137 : Tree 12 := .split 11 0x2173637253715041973140313270914375a143717031 1 10 (149803737569230) box27686_18_gram1138 box27686_18_gram1139
private theorem box27686_18_gram1137_checked : box27686_18_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1133_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1137_run box27686_18_gram1137_left_eq box27686_18_gram1137_right_eq box27686_18_gram1138_checked box27686_18_gram1139_checked

def box27686_18_gram1133 : Tree 12 := .split 3 0x87a3a3414371 1 7 (-80811193547058) box27686_18_gram1134 box27686_18_gram1137
private theorem box27686_18_gram1133_checked : box27686_18_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1132_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1133_run box27686_18_gram1133_left_eq box27686_18_gram1133_right_eq box27686_18_gram1134_checked box27686_18_gram1137_checked

private def box27686_18_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1132_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_18_gram1140_run0 : Option (Grid 12) := box27686_18_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1140_run0_eq : (box27686_18_gram1132_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_18_gram1140_run0 := by decide +kernel

private theorem box27686_18_gram1140_run : box27686_18_gram1132_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_18_gram1140_run0 :=
  box27686_18_gram1140_run0_eq

private def box27686_18_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1140_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1140_left : Option (Grid 12) := box27686_18_gram1140_leftRows.map Grid.ofRows
private theorem box27686_18_gram1140_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1140_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1140_left := by decide +kernel

private def box27686_18_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1140_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1140_right : Option (Grid 12) := box27686_18_gram1140_rightRows.map Grid.ofRows
private theorem box27686_18_gram1140_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1140_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1140_right := by decide +kernel

private def box27686_18_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1140_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437197317031))).map Grid.toRows)
private def box27686_18_gram1141_run0 : Option (Grid 12) := box27686_18_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1141_run0_eq : (box27686_18_gram1140_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437197317031)) = box27686_18_gram1141_run0 := by decide +kernel

private theorem box27686_18_gram1141_run : box27686_18_gram1140_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437197317031) = box27686_18_gram1141_run0 :=
  box27686_18_gram1141_run0_eq

private def box27686_18_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1141_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1141_left : Option (Grid 12) := box27686_18_gram1141_leftRows.map Grid.ofRows
private theorem box27686_18_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1141_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1141_left := by decide +kernel

private def box27686_18_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1141_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1141_right : Option (Grid 12) := box27686_18_gram1141_rightRows.map Grid.ofRows
private theorem box27686_18_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1141_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1141_right := by decide +kernel

private def box27686_18_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1141_left.bind (run row27686Orientation.signs 32 0xa273b3a932a0a9409740b39890a39873a2737692a051503192a032a0a94087a390a3a983a2735371a341a94098409740914084a7a67587a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1142_run0 : Option (Grid 12) := box27686_18_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1142_run0_eq : (box27686_18_gram1141_left.bind (run row27686Orientation.signs 32 0xa273b3a932a0a9409740b39890a39873a2737692a051503192a032a0a94087a390a3a983a2735371a341a94098409740914084a7a67587a380a3a07375a1a471a051a341)) = box27686_18_gram1142_run0 := by decide +kernel

private def box27686_18_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1142_run0.bind (run row27686Orientation.signs 2 0xa273b3a9))).map Grid.toRows)
private def box27686_18_gram1142_run32 : Option (Grid 12) := box27686_18_gram1142_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1142_run32_eq : (box27686_18_gram1142_run0.bind (run row27686Orientation.signs 2 0xa273b3a9)) = box27686_18_gram1142_run32 := by decide +kernel

private theorem box27686_18_gram1142_run : box27686_18_gram1141_left.bind (run row27686Orientation.signs 34 0xa273b3a932a0a9409740b39890a39873a2737692a051503192a032a0a94087a390a3a983a2735371a341a94098409740914084a7a67587a380a3a07375a1a471a051a341) = box27686_18_gram1142_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa273b3a932a0a9409740b39890a39873a2737692a051503192a032a0a94087a390a3a983a2735371a341a94098409740914084a7a67587a380a3a07375a1a471a051a341 box27686_18_gram1142_run0_eq (box27686_18_gram1142_run32_eq)

private def box27686_18_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1142_run32 0 0 3 7 (58436791269316) false).map Grid.toRows)
private def box27686_18_gram1142_left : Option (Grid 12) := box27686_18_gram1142_leftRows.map Grid.ofRows
private theorem box27686_18_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1142_run32 0 0 3 7 (58436791269316) false = box27686_18_gram1142_left := by decide +kernel

private def box27686_18_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1142_run32 0 0 3 7 (58436791269316) true).map Grid.toRows)
private def box27686_18_gram1142_right : Option (Grid 12) := box27686_18_gram1142_rightRows.map Grid.ofRows
private theorem box27686_18_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1142_run32 0 0 3 7 (58436791269316) true = box27686_18_gram1142_right := by decide +kernel

private def box27686_18_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1142_left.bind (run row27686Orientation.signs 32 0xb763b753b7927692b5626352b281826192a0a940974086b9b398b19852b661a5b265b18498a396a3b2a392a382a390a3b7938193ba83a9839783b183b573a2738273527391732173a073a6536352b7818741a341403132a03270a940b39884a798a387a3b79387938493b1938193978398735273a073914363724371703132a0))).map Grid.toRows)
private def box27686_18_gram1143_run0 : Option (Grid 12) := box27686_18_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1143_run0_eq : (box27686_18_gram1142_left.bind (run row27686Orientation.signs 32 0xb763b753b7927692b5626352b281826192a0a940974086b9b398b19852b661a5b265b18498a396a3b2a392a382a390a3b7938193ba83a9839783b183b573a2738273527391732173a073a6536352b7818741a341403132a03270a940b39884a798a387a3b79387938493b1938193978398735273a073914363724371703132a0)) = box27686_18_gram1143_run0 := by decide +kernel

private def box27686_18_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1143_run0.bind (run row27686Orientation.signs 32 0xb763b753b7927692b5626352b281826192a0a940974086b9b398b19852b661a5b265b18498a396a3b2a392a382a390a3b7938193ba83a9839783b183b573a273))).map Grid.toRows)
private def box27686_18_gram1143_run32 : Option (Grid 12) := box27686_18_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1143_run32_eq : (box27686_18_gram1143_run0.bind (run row27686Orientation.signs 32 0xb763b753b7927692b5626352b281826192a0a940974086b9b398b19852b661a5b265b18498a396a3b2a392a382a390a3b7938193ba83a9839783b183b573a273)) = box27686_18_gram1143_run32 := by decide +kernel

private theorem box27686_18_gram1143_run : box27686_18_gram1142_left.bind (run row27686Orientation.signs 64 0xb763b753b7927692b5626352b281826192a0a940974086b9b398b19852b661a5b265b18498a396a3b2a392a382a390a3b7938193ba83a9839783b183b573a2738273527391732173a073a6536352b7818741a341403132a03270a940b39884a798a387a3b79387938493b1938193978398735273a073914363724371703132a0) = box27686_18_gram1143_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb763b753b7927692b5626352b281826192a0a940974086b9b398b19852b661a5b265b18498a396a3b2a392a382a390a3b7938193ba83a9839783b183b573a2738273527391732173a073a6536352b7818741a341403132a03270a940b39884a798a387a3b79387938493b1938193978398735273a073914363724371703132a0 box27686_18_gram1143_run0_eq (box27686_18_gram1143_run32_eq)

def box27686_18_gram1143 : Tree 12 := .close 64 0xb763b753b7927692b5626352b281826192a0a940974086b9b398b19852b661a5b265b18498a396a3b2a392a382a390a3b7938193ba83a9839783b183b573a2738273527391732173a073a6536352b7818741a341403132a03270a940b39884a798a387a3b79387938493b1938193978398735273a073914363724371703132a0
private theorem box27686_18_gram1143_checked : box27686_18_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1142_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1143_run (by decide +kernel)

private def box27686_18_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1142_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b573a273ba92b792b562b781b281a62192a082a032a0b398b19882a752b661a5b265b18498a3b2a390a3b7938193a983b183b573a273527391732173a6536352b7818741a34184a03270a9409740b39898a3b7938493b1938193978398735273a07380739143637253714371327175317031))).map Grid.toRows)
private def box27686_18_gram1144_run0 : Option (Grid 12) := box27686_18_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1144_run0_eq : (box27686_18_gram1142_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b573a273ba92b792b562b781b281a62192a082a032a0b398b19882a752b661a5b265b18498a3b2a390a3b7938193a983b183b573a273527391732173a6536352b7818741a34184a03270a9409740b39898a3b7938493b1938193978398735273a07380739143637253714371327175317031)) = box27686_18_gram1144_run0 := by decide +kernel

private def box27686_18_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1144_run0.bind (run row27686Orientation.signs 30 0x21b6b1a561a5ba65b2a3b573a273ba92b792b562b781b281a62192a082a032a0b398b19882a752b661a5b265b18498a3b2a390a3b7938193a983b183))).map Grid.toRows)
private def box27686_18_gram1144_run32 : Option (Grid 12) := box27686_18_gram1144_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1144_run32_eq : (box27686_18_gram1144_run0.bind (run row27686Orientation.signs 30 0x21b6b1a561a5ba65b2a3b573a273ba92b792b562b781b281a62192a082a032a0b398b19882a752b661a5b265b18498a3b2a390a3b7938193a983b183)) = box27686_18_gram1144_run32 := by decide +kernel

private theorem box27686_18_gram1144_run : box27686_18_gram1142_right.bind (run row27686Orientation.signs 62 0x21b6b1a561a5ba65b2a3b573a273ba92b792b562b781b281a62192a082a032a0b398b19882a752b661a5b265b18498a3b2a390a3b7938193a983b183b573a273527391732173a6536352b7818741a34184a03270a9409740b39898a3b7938493b1938193978398735273a07380739143637253714371327175317031) = box27686_18_gram1144_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x21b6b1a561a5ba65b2a3b573a273ba92b792b562b781b281a62192a082a032a0b398b19882a752b661a5b265b18498a3b2a390a3b7938193a983b183b573a273527391732173a6536352b7818741a34184a03270a9409740b39898a3b7938493b1938193978398735273a07380739143637253714371327175317031 box27686_18_gram1144_run0_eq (box27686_18_gram1144_run32_eq)

def box27686_18_gram1144 : Tree 12 := .close 62 0x21b6b1a561a5ba65b2a3b573a273ba92b792b562b781b281a62192a082a032a0b398b19882a752b661a5b265b18498a3b2a390a3b7938193a983b183b573a273527391732173a6536352b7818741a34184a03270a9409740b39898a3b7938493b1938193978398735273a07380739143637253714371327175317031
private theorem box27686_18_gram1144_checked : box27686_18_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1142_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1144_run (by decide +kernel)

def box27686_18_gram1142 : Tree 12 := .split 34 0xa273b3a932a0a9409740b39890a39873a2737692a051503192a032a0a94087a390a3a983a2735371a341a94098409740914084a7a67587a380a3a07375a1a471a051a341 3 7 (58436791269316) box27686_18_gram1143 box27686_18_gram1144
private theorem box27686_18_gram1142_checked : box27686_18_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1141_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1142_run box27686_18_gram1142_left_eq box27686_18_gram1142_right_eq box27686_18_gram1143_checked box27686_18_gram1144_checked

private def box27686_18_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1141_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a590a381939873827321739671a651a621762132a0a9409740914061a590a38793a273217376a2a62132a0a940974061a587a3a273a051705150314031a62132a0a2732173a073914363725371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1145_run0 : Option (Grid 12) := box27686_18_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1145_run0_eq : (box27686_18_gram1141_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a590a381939873827321739671a651a621762132a0a9409740914061a590a38793a273217376a2a62132a0a940974061a587a3a273a051705150314031a62132a0a2732173a073914363725371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_18_gram1145_run0 := by decide +kernel

private def box27686_18_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1145_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a590a381939873827321739671a651a621762132a0a9409740914061a590a38793a273217376a2a62132a0))).map Grid.toRows)
private def box27686_18_gram1145_run32 : Option (Grid 12) := box27686_18_gram1145_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1145_run32_eq : (box27686_18_gram1145_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a590a381939873827321739671a651a621762132a0a9409740914061a590a38793a273217376a2a62132a0)) = box27686_18_gram1145_run32 := by decide +kernel

private theorem box27686_18_gram1145_run : box27686_18_gram1141_right.bind (run row27686Orientation.signs 64 0x63b8b39898b698739671862176216321974086b961a590a381939873827321739671a651a621762132a0a9409740914061a590a38793a273217376a2a62132a0a940974061a587a3a273a051705150314031a62132a0a2732173a073914363725371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_18_gram1145_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b8b39898b698739671862176216321974086b961a590a381939873827321739671a651a621762132a0a9409740914061a590a38793a273217376a2a62132a0a940974061a587a3a273a051705150314031a62132a0a2732173a073914363725371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341 box27686_18_gram1145_run0_eq (box27686_18_gram1145_run32_eq)

def box27686_18_gram1145 : Tree 12 := .close 64 0x63b8b39898b698739671862176216321974086b961a590a381939873827321739671a651a621762132a0a9409740914061a590a38793a273217376a2a62132a0a940974061a587a3a273a051705150314031a62132a0a2732173a073914363725371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_18_gram1145_checked : box27686_18_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1141_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1145_run (by decide +kernel)

def box27686_18_gram1141 : Tree 12 := .split 8 0x403132705073a4716371437197317031 1 10 (149803737569230) box27686_18_gram1142 box27686_18_gram1145
private theorem box27686_18_gram1141_checked : box27686_18_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1140_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1141_run box27686_18_gram1141_left_eq box27686_18_gram1141_right_eq box27686_18_gram1142_checked box27686_18_gram1145_checked

private def box27686_18_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1140_right.bind (run row27686Orientation.signs 8 0x63727653637232705073437197317031))).map Grid.toRows)
private def box27686_18_gram1146_run0 : Option (Grid 12) := box27686_18_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1146_run0_eq : (box27686_18_gram1140_right.bind (run row27686Orientation.signs 8 0x63727653637232705073437197317031)) = box27686_18_gram1146_run0 := by decide +kernel

private theorem box27686_18_gram1146_run : box27686_18_gram1140_right.bind (run row27686Orientation.signs 8 0x63727653637232705073437197317031) = box27686_18_gram1146_run0 :=
  box27686_18_gram1146_run0_eq

private def box27686_18_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1146_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1146_left : Option (Grid 12) := box27686_18_gram1146_leftRows.map Grid.ofRows
private theorem box27686_18_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1146_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1146_left := by decide +kernel

private def box27686_18_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1146_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1146_right : Option (Grid 12) := box27686_18_gram1146_rightRows.map Grid.ofRows
private theorem box27686_18_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1146_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1146_right := by decide +kernel

private def box27686_18_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1146_left.bind (run row27686Orientation.signs 9 0x807384a787a3a341403175a182a1a471a051))).map Grid.toRows)
private def box27686_18_gram1147_run0 : Option (Grid 12) := box27686_18_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1147_run0_eq : (box27686_18_gram1146_left.bind (run row27686Orientation.signs 9 0x807384a787a3a341403175a182a1a471a051)) = box27686_18_gram1147_run0 := by decide +kernel

private theorem box27686_18_gram1147_run : box27686_18_gram1146_left.bind (run row27686Orientation.signs 9 0x807384a787a3a341403175a182a1a471a051) = box27686_18_gram1147_run0 :=
  box27686_18_gram1147_run0_eq

private def box27686_18_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1147_run0 0 0 3 7 (58436791269316) false).map Grid.toRows)
private def box27686_18_gram1147_left : Option (Grid 12) := box27686_18_gram1147_leftRows.map Grid.ofRows
private theorem box27686_18_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1147_run0 0 0 3 7 (58436791269316) false = box27686_18_gram1147_left := by decide +kernel

private def box27686_18_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1147_run0 0 0 3 7 (58436791269316) true).map Grid.toRows)
private def box27686_18_gram1147_right : Option (Grid 12) := box27686_18_gram1147_rightRows.map Grid.ofRows
private theorem box27686_18_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1147_run0 0 0 3 7 (58436791269316) true = box27686_18_gram1147_right := by decide +kernel

private def box27686_18_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1147_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b896a561a58193a9839873a273827396729571a341a6218621a9409740914043a761a597a387a392a38193a9839873a27382732173a653914390436352a051a341503140313270a9409740914043a787a3a98352739043a37153714371703132709840))).map Grid.toRows)
private def box27686_18_gram1148_run0 : Option (Grid 12) := box27686_18_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1148_run0_eq : (box27686_18_gram1147_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b896a561a58193a9839873a273827396729571a341a6218621a9409740914043a761a597a387a392a38193a9839873a27382732173a653914390436352a051a341503140313270a9409740914043a787a3a98352739043a37153714371703132709840)) = box27686_18_gram1148_run0 := by decide +kernel

private def box27686_18_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1148_run0.bind (run row27686Orientation.signs 22 0x71a3a382826186b996b896a561a58193a9839873a273827396729571a341a6218621a9409740914043a761a5))).map Grid.toRows)
private def box27686_18_gram1148_run32 : Option (Grid 12) := box27686_18_gram1148_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1148_run32_eq : (box27686_18_gram1148_run0.bind (run row27686Orientation.signs 22 0x71a3a382826186b996b896a561a58193a9839873a273827396729571a341a6218621a9409740914043a761a5)) = box27686_18_gram1148_run32 := by decide +kernel

private theorem box27686_18_gram1148_run : box27686_18_gram1147_left.bind (run row27686Orientation.signs 54 0x71a3a382826186b996b896a561a58193a9839873a273827396729571a341a6218621a9409740914043a761a597a387a392a38193a9839873a27382732173a653914390436352a051a341503140313270a9409740914043a787a3a98352739043a37153714371703132709840) = box27686_18_gram1148_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x71a3a382826186b996b896a561a58193a9839873a273827396729571a341a6218621a9409740914043a761a597a387a392a38193a9839873a27382732173a653914390436352a051a341503140313270a9409740914043a787a3a98352739043a37153714371703132709840 box27686_18_gram1148_run0_eq (box27686_18_gram1148_run32_eq)

def box27686_18_gram1148 : Tree 12 := .close 54 0x71a3a382826186b996b896a561a58193a9839873a273827396729571a341a6218621a9409740914043a761a597a387a392a38193a9839873a27382732173a653914390436352a051a341503140313270a9409740914043a787a3a98352739043a37153714371703132709840
private theorem box27686_18_gram1148_checked : box27686_18_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1147_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1148_run (by decide +kernel)

private def box27686_18_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1147_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b896a561a58193a9839873827396729571a341a621862192a0a9409740914043a761a587a38193a9839873a27382732173a653914390436352a051a3415031403132709840974043a787a352738471a371537170313270))).map Grid.toRows)
private def box27686_18_gram1149_run0 : Option (Grid 12) := box27686_18_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1149_run0_eq : (box27686_18_gram1147_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b896a561a58193a9839873827396729571a341a621862192a0a9409740914043a761a587a38193a9839873a27382732173a653914390436352a051a3415031403132709840974043a787a352738471a371537170313270)) = box27686_18_gram1149_run0 := by decide +kernel

private def box27686_18_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1149_run0.bind (run row27686Orientation.signs 17 0xa283a273a382826186b996b896a561a58193a9839873827396729571a341a6218621))).map Grid.toRows)
private def box27686_18_gram1149_run32 : Option (Grid 12) := box27686_18_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1149_run32_eq : (box27686_18_gram1149_run0.bind (run row27686Orientation.signs 17 0xa283a273a382826186b996b896a561a58193a9839873827396729571a341a6218621)) = box27686_18_gram1149_run32 := by decide +kernel

private theorem box27686_18_gram1149_run : box27686_18_gram1147_right.bind (run row27686Orientation.signs 49 0xa283a273a382826186b996b896a561a58193a9839873827396729571a341a621862192a0a9409740914043a761a587a38193a9839873a27382732173a653914390436352a051a3415031403132709840974043a787a352738471a371537170313270) = box27686_18_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa283a273a382826186b996b896a561a58193a9839873827396729571a341a621862192a0a9409740914043a761a587a38193a9839873a27382732173a653914390436352a051a3415031403132709840974043a787a352738471a371537170313270 box27686_18_gram1149_run0_eq (box27686_18_gram1149_run32_eq)

def box27686_18_gram1149 : Tree 12 := .close 49 0xa283a273a382826186b996b896a561a58193a9839873827396729571a341a621862192a0a9409740914043a761a587a38193a9839873a27382732173a653914390436352a051a3415031403132709840974043a787a352738471a371537170313270
private theorem box27686_18_gram1149_checked : box27686_18_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1147_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1149_run (by decide +kernel)

def box27686_18_gram1147 : Tree 12 := .split 9 0x807384a787a3a341403175a182a1a471a051 3 7 (58436791269316) box27686_18_gram1148 box27686_18_gram1149
private theorem box27686_18_gram1147_checked : box27686_18_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1146_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1147_run box27686_18_gram1147_left_eq box27686_18_gram1147_right_eq box27686_18_gram1148_checked box27686_18_gram1149_checked

private def box27686_18_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1146_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a098409740914084a743a761a587a380a38493a2732173a653765390436352a051a34150314031984084a743a7527380735371a34143a7a67587a375a182a1a471a341))).map Grid.toRows)
private def box27686_18_gram1150_run0 : Option (Grid 12) := box27686_18_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1150_run0_eq : (box27686_18_gram1146_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a098409740914084a743a761a587a380a38493a2732173a653765390436352a051a34150314031984084a743a7527380735371a34143a7a67587a375a182a1a471a341)) = box27686_18_gram1150_run0 := by decide +kernel

private def box27686_18_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1150_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a09840))).map Grid.toRows)
private def box27686_18_gram1150_run32 : Option (Grid 12) := box27686_18_gram1150_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1150_run32_eq : (box27686_18_gram1150_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a09840)) = box27686_18_gram1150_run32 := by decide +kernel

private def box27686_18_gram1150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1150_run32.bind (run row27686Orientation.signs 23 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621))).map Grid.toRows)
private def box27686_18_gram1150_run64 : Option (Grid 12) := box27686_18_gram1150_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1150_run64_eq : (box27686_18_gram1150_run32.bind (run row27686Orientation.signs 23 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621)) = box27686_18_gram1150_run64 := by decide +kernel

private theorem box27686_18_gram1150_run : box27686_18_gram1146_right.bind (run row27686Orientation.signs 87 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a098409740914084a743a761a587a380a38493a2732173a653765390436352a051a34150314031984084a743a7527380735371a34143a7a67587a375a182a1a471a341) = box27686_18_gram1150_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a098409740914084a743a761a587a380a38493a2732173a653765390436352a051a34150314031984084a743a7527380735371a34143a7a67587a375a182a1a471a341 box27686_18_gram1150_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a09840 box27686_18_gram1150_run32_eq (box27686_18_gram1150_run64_eq))

def box27686_18_gram1150 : Tree 12 := .close 87 0x8691862186b996b898b661a581939873873296718261a651a6218621762186b998b661a59671a651a62186217621984086b961a58193a2738273217380739671a621762132a0984084a761a5a273217387a19741a62132a0914061a58193a2732173807391434031a62132a098409740914084a743a761a587a380a38493a2732173a653765390436352a051a34150314031984084a743a7527380735371a34143a7a67587a375a182a1a471a341
private theorem box27686_18_gram1150_checked : box27686_18_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1146_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1150_run (by decide +kernel)

def box27686_18_gram1146 : Tree 12 := .split 8 0x63727653637232705073437197317031 1 10 (149803737569230) box27686_18_gram1147 box27686_18_gram1150
private theorem box27686_18_gram1146_checked : box27686_18_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1140_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1146_run box27686_18_gram1146_left_eq box27686_18_gram1146_right_eq box27686_18_gram1147_checked box27686_18_gram1150_checked

def box27686_18_gram1140 : Tree 12 := .split 1 0x9230 1 7 (-80811193547058) box27686_18_gram1141 box27686_18_gram1146
private theorem box27686_18_gram1140_checked : box27686_18_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1132_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1140_run box27686_18_gram1140_left_eq box27686_18_gram1140_right_eq box27686_18_gram1141_checked box27686_18_gram1146_checked

def box27686_18_gram1132 : Tree 12 := .split 0 0x0 3 7 (52482361949914) box27686_18_gram1133 box27686_18_gram1140
theorem box27686_18_gram1132_checked : box27686_18_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1118_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1132_run box27686_18_gram1132_left_eq box27686_18_gram1132_right_eq box27686_18_gram1133_checked box27686_18_gram1140_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
