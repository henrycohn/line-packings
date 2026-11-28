module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram1032_run : box27686_16_gram1020_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1020_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1020_right

private def box27686_16_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1020_right 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1032_left : Option (Grid 12) := box27686_16_gram1032_leftRows.map Grid.ofRows
private theorem box27686_16_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1020_right 0 0 3 7 (51741067376034) false = box27686_16_gram1032_left := by decide +kernel

private def box27686_16_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1020_right 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1032_right : Option (Grid 12) := box27686_16_gram1032_rightRows.map Grid.ofRows
private theorem box27686_16_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1020_right 0 0 3 7 (51741067376034) true = box27686_16_gram1032_right := by decide +kernel

private def box27686_16_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1032_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371))).map Grid.toRows)
private def box27686_16_gram1033_run0 : Option (Grid 12) := box27686_16_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1033_run0_eq : (box27686_16_gram1032_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371)) = box27686_16_gram1033_run0 := by decide +kernel

private theorem box27686_16_gram1033_run : box27686_16_gram1032_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371) = box27686_16_gram1033_run0 :=
  box27686_16_gram1033_run0_eq

private def box27686_16_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1033_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1033_left : Option (Grid 12) := box27686_16_gram1033_leftRows.map Grid.ofRows
private theorem box27686_16_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1033_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram1033_left := by decide +kernel

private def box27686_16_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1033_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1033_right : Option (Grid 12) := box27686_16_gram1033_rightRows.map Grid.ofRows
private theorem box27686_16_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1033_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram1033_right := by decide +kernel

private def box27686_16_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1033_left.bind (run row27686Orientation.signs 23 0x984084a7879384939840974084a787a384939273a34140313270984084a784938073507375a1a471437197417031))).map Grid.toRows)
private def box27686_16_gram1034_run0 : Option (Grid 12) := box27686_16_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1034_run0_eq : (box27686_16_gram1033_left.bind (run row27686Orientation.signs 23 0x984084a7879384939840974084a787a384939273a34140313270984084a784938073507375a1a471437197417031)) = box27686_16_gram1034_run0 := by decide +kernel

private theorem box27686_16_gram1034_run : box27686_16_gram1033_left.bind (run row27686Orientation.signs 23 0x984084a7879384939840974084a787a384939273a34140313270984084a784938073507375a1a471437197417031) = box27686_16_gram1034_run0 :=
  box27686_16_gram1034_run0_eq

private def box27686_16_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1034_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1034_left : Option (Grid 12) := box27686_16_gram1034_leftRows.map Grid.ofRows
private theorem box27686_16_gram1034_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1034_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1034_left := by decide +kernel

private def box27686_16_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1034_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1034_right : Option (Grid 12) := box27686_16_gram1034_rightRows.map Grid.ofRows
private theorem box27686_16_gram1034_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1034_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1034_right := by decide +kernel

private def box27686_16_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1034_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b7929740b398b79498a3987392a0a94097a387a392a390a3a983a2735273a0735371a341a94075a1a471a051))).map Grid.toRows)
private def box27686_16_gram1035_run0 : Option (Grid 12) := box27686_16_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1035_run0_eq : (box27686_16_gram1034_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b7929740b398b79498a3987392a0a94097a387a392a390a3a983a2735273a0735371a341a94075a1a471a051)) = box27686_16_gram1035_run0 := by decide +kernel

private theorem box27686_16_gram1035_run : box27686_16_gram1034_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b7929740b398b79498a3987392a0a94097a387a392a390a3a983a2735273a0735371a341a94075a1a471a051) = box27686_16_gram1035_run0 :=
  box27686_16_gram1035_run0_eq

def box27686_16_gram1035 : Tree 12 := .close 26 0x52b6b2a3ba83b573b7929740b398b79498a3987392a0a94097a387a392a390a3a983a2735273a0735371a341a94075a1a471a051
private theorem box27686_16_gram1035_checked : box27686_16_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1034_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1035_run (by decide +kernel)

private def box27686_16_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1034_right.bind (run row27686Orientation.signs 32 0x926552a3a2839283987395739562967197618261762186b996b898b661a592a39671a651a6218621762192a0974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a6539143635232a0a940a273527363725371a341403132a043a7a675a273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1036_run0 : Option (Grid 12) := box27686_16_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1036_run0_eq : (box27686_16_gram1034_right.bind (run row27686Orientation.signs 32 0x926552a3a2839283987395739562967197618261762186b996b898b661a592a39671a651a6218621762192a0974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a6539143635232a0a940a273527363725371a341403132a043a7a675a273a07375a182a1a471a051a341)) = box27686_16_gram1036_run0 := by decide +kernel

private def box27686_16_gram1036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1036_run0.bind (run row27686Orientation.signs 30 0x926552a3a2839283987395739562967197618261762186b996b898b661a592a39671a651a6218621762192a0974061a590a381939873a27382732173))).map Grid.toRows)
private def box27686_16_gram1036_run32 : Option (Grid 12) := box27686_16_gram1036_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1036_run32_eq : (box27686_16_gram1036_run0.bind (run row27686Orientation.signs 30 0x926552a3a2839283987395739562967197618261762186b996b898b661a592a39671a651a6218621762192a0974061a590a381939873a27382732173)) = box27686_16_gram1036_run32 := by decide +kernel

private theorem box27686_16_gram1036_run : box27686_16_gram1034_right.bind (run row27686Orientation.signs 62 0x926552a3a2839283987395739562967197618261762186b996b898b661a592a39671a651a6218621762192a0974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a6539143635232a0a940a273527363725371a341403132a043a7a675a273a07375a182a1a471a051a341) = box27686_16_gram1036_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x926552a3a2839283987395739562967197618261762186b996b898b661a592a39671a651a6218621762192a0974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a6539143635232a0a940a273527363725371a341403132a043a7a675a273a07375a182a1a471a051a341 box27686_16_gram1036_run0_eq (box27686_16_gram1036_run32_eq)

def box27686_16_gram1036 : Tree 12 := .close 62 0x926552a3a2839283987395739562967197618261762186b996b898b661a592a39671a651a6218621762192a0974061a590a381939873a2738273217376a2a62132a0a9409740914061a587a390a3a2732173a6539143635232a0a940a273527363725371a341403132a043a7a675a273a07375a182a1a471a051a341
private theorem box27686_16_gram1036_checked : box27686_16_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1034_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1036_run (by decide +kernel)

def box27686_16_gram1034 : Tree 12 := .split 23 0x984084a7879384939840974084a787a384939273a34140313270984084a784938073507375a1a471437197417031 1 10 (149210258988269) box27686_16_gram1035 box27686_16_gram1036
private theorem box27686_16_gram1034_checked : box27686_16_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1033_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1034_run box27686_16_gram1034_left_eq box27686_16_gram1034_right_eq box27686_16_gram1035_checked box27686_16_gram1036_checked

private def box27686_16_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1033_right.bind (run row27686Orientation.signs 8 0x217363725371327075a1a47143717031))).map Grid.toRows)
private def box27686_16_gram1037_run0 : Option (Grid 12) := box27686_16_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1037_run0_eq : (box27686_16_gram1033_right.bind (run row27686Orientation.signs 8 0x217363725371327075a1a47143717031)) = box27686_16_gram1037_run0 := by decide +kernel

private theorem box27686_16_gram1037_run : box27686_16_gram1033_right.bind (run row27686Orientation.signs 8 0x217363725371327075a1a47143717031) = box27686_16_gram1037_run0 :=
  box27686_16_gram1037_run0_eq

private def box27686_16_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1037_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1037_left : Option (Grid 12) := box27686_16_gram1037_leftRows.map Grid.ofRows
private theorem box27686_16_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1037_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1037_left := by decide +kernel

private def box27686_16_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1037_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1037_right : Option (Grid 12) := box27686_16_gram1037_rightRows.map Grid.ofRows
private theorem box27686_16_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1037_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1037_right := by decide +kernel

private def box27686_16_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1037_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b961a5819398739671a62176219740914061a5827376a2a62161a597a387a3a983a2739143a3414031a621a940984084a743a761a587a384938073a65363525371a3414031984084a743a787a380a3a2735273a07375a182a1a471a371a341))).map Grid.toRows)
private def box27686_16_gram1038_run0 : Option (Grid 12) := box27686_16_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1038_run0_eq : (box27686_16_gram1037_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b961a5819398739671a62176219740914061a5827376a2a62161a597a387a3a983a2739143a3414031a621a940984084a743a761a587a384938073a65363525371a3414031984084a743a787a380a3a2735273a07375a182a1a471a371a341)) = box27686_16_gram1038_run0 := by decide +kernel

private def box27686_16_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1038_run0.bind (run row27686Orientation.signs 21 0x86b996b898b69671862186b961a5819398739671a62176219740914061a5827376a2a62161a597a387a3))).map Grid.toRows)
private def box27686_16_gram1038_run32 : Option (Grid 12) := box27686_16_gram1038_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1038_run32_eq : (box27686_16_gram1038_run0.bind (run row27686Orientation.signs 21 0x86b996b898b69671862186b961a5819398739671a62176219740914061a5827376a2a62161a597a387a3)) = box27686_16_gram1038_run32 := by decide +kernel

private theorem box27686_16_gram1038_run : box27686_16_gram1037_left.bind (run row27686Orientation.signs 53 0x86b996b898b69671862186b961a5819398739671a62176219740914061a5827376a2a62161a597a387a3a983a2739143a3414031a621a940984084a743a761a587a384938073a65363525371a3414031984084a743a787a380a3a2735273a07375a182a1a471a371a341) = box27686_16_gram1038_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b69671862186b961a5819398739671a62176219740914061a5827376a2a62161a597a387a3a983a2739143a3414031a621a940984084a743a761a587a384938073a65363525371a3414031984084a743a787a380a3a2735273a07375a182a1a471a371a341 box27686_16_gram1038_run0_eq (box27686_16_gram1038_run32_eq)

def box27686_16_gram1038 : Tree 12 := .close 53 0x86b996b898b69671862186b961a5819398739671a62176219740914061a5827376a2a62161a597a387a3a983a2739143a3414031a621a940984084a743a761a587a384938073a65363525371a3414031984084a743a787a380a3a2735273a07375a182a1a471a371a341
private theorem box27686_16_gram1038_checked : box27686_16_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1037_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1038_run (by decide +kernel)

private def box27686_16_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1037_right.bind (run row27686Orientation.signs 32 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341973190314031a6219840914043a761a587a38493a2738073a65391439043635284715371a3414031984084a743a7a67587a380a3527375a182a1a471a341a041))).map Grid.toRows)
private def box27686_16_gram1039_run0 : Option (Grid 12) := box27686_16_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1039_run0_eq : (box27686_16_gram1037_right.bind (run row27686Orientation.signs 32 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341973190314031a6219840914043a761a587a38493a2738073a65391439043635284715371a3414031984084a743a7a67587a380a3527375a182a1a471a341a041)) = box27686_16_gram1039_run0 := by decide +kernel

private def box27686_16_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1039_run0.bind (run row27686Orientation.signs 32 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341))).map Grid.toRows)
private def box27686_16_gram1039_run32 : Option (Grid 12) := box27686_16_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1039_run32_eq : (box27686_16_gram1039_run0.bind (run row27686Orientation.signs 32 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341)) = box27686_16_gram1039_run32 := by decide +kernel

private def box27686_16_gram1039_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1039_run32.bind (run row27686Orientation.signs 9 0x76939783968398636372769186b963b996b8))).map Grid.toRows)
private def box27686_16_gram1039_run64 : Option (Grid 12) := box27686_16_gram1039_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1039_run64_eq : (box27686_16_gram1039_run32.bind (run row27686Orientation.signs 9 0x76939783968398636372769186b963b996b8)) = box27686_16_gram1039_run64 := by decide +kernel

private theorem box27686_16_gram1039_run : box27686_16_gram1037_right.bind (run row27686Orientation.signs 73 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341973190314031a6219840914043a761a587a38493a2738073a65391439043635284715371a3414031984084a743a7a67587a380a3527375a182a1a471a341a041) = box27686_16_gram1039_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341973190314031a6219840914043a761a587a38493a2738073a65391439043635284715371a3414031984084a743a7a67587a380a3527375a182a1a471a341a041 box27686_16_gram1039_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341 box27686_16_gram1039_run32_eq (box27686_16_gram1039_run64_eq))

def box27686_16_gram1039 : Tree 12 := .close 73 0x76939783968398636372769186b963b996b8b39898b661a598739671a6519731a621862176219740914086b961a587a381939873827391439671973190314031a6219740914043a761a5a273914376a2a341973190314031a6219840914043a761a587a38493a2738073a65391439043635284715371a3414031984084a743a7a67587a380a3527375a182a1a471a341a041
private theorem box27686_16_gram1039_checked : box27686_16_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1037_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1039_run (by decide +kernel)

def box27686_16_gram1037 : Tree 12 := .split 8 0x217363725371327075a1a47143717031 1 10 (149210258988269) box27686_16_gram1038 box27686_16_gram1039
private theorem box27686_16_gram1037_checked : box27686_16_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1033_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1037_run box27686_16_gram1037_left_eq box27686_16_gram1037_right_eq box27686_16_gram1038_checked box27686_16_gram1039_checked

def box27686_16_gram1033 : Tree 12 := .split 5 0x914087a3a34140314371 1 7 (-79948863757265) box27686_16_gram1034 box27686_16_gram1037
private theorem box27686_16_gram1033_checked : box27686_16_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1032_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1033_run box27686_16_gram1033_left_eq box27686_16_gram1033_right_eq box27686_16_gram1034_checked box27686_16_gram1037_checked

private theorem box27686_16_gram1040_run : box27686_16_gram1032_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1032_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1032_right

private def box27686_16_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1032_right 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1040_left : Option (Grid 12) := box27686_16_gram1040_leftRows.map Grid.ofRows
private theorem box27686_16_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1032_right 0 0 1 7 (-79948863757265) false = box27686_16_gram1040_left := by decide +kernel

private def box27686_16_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1032_right 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1040_right : Option (Grid 12) := box27686_16_gram1040_rightRows.map Grid.ofRows
private theorem box27686_16_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1032_right 0 0 1 7 (-79948863757265) true = box27686_16_gram1040_right := by decide +kernel

private def box27686_16_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1040_left.bind (run row27686Orientation.signs 8 0x9273403132705073a471437197317031))).map Grid.toRows)
private def box27686_16_gram1041_run0 : Option (Grid 12) := box27686_16_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1041_run0_eq : (box27686_16_gram1040_left.bind (run row27686Orientation.signs 8 0x9273403132705073a471437197317031)) = box27686_16_gram1041_run0 := by decide +kernel

private theorem box27686_16_gram1041_run : box27686_16_gram1040_left.bind (run row27686Orientation.signs 8 0x9273403132705073a471437197317031) = box27686_16_gram1041_run0 :=
  box27686_16_gram1041_run0_eq

private def box27686_16_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1041_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1041_left : Option (Grid 12) := box27686_16_gram1041_leftRows.map Grid.ofRows
private theorem box27686_16_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1041_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1041_left := by decide +kernel

private def box27686_16_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1041_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1041_right : Option (Grid 12) := box27686_16_gram1041_rightRows.map Grid.ofRows
private theorem box27686_16_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1041_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1041_right := by decide +kernel

private def box27686_16_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1041_left.bind (run row27686Orientation.signs 32 0x52b3b573b273b753b792b562b39852b6b26598a3b2a3ba83b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a9409840974084a787a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1042_run0 : Option (Grid 12) := box27686_16_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1042_run0_eq : (box27686_16_gram1041_left.bind (run row27686Orientation.signs 32 0x52b3b573b273b753b792b562b39852b6b26598a3b2a3ba83b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a9409840974084a787a380a3a07375a1a471a051a341)) = box27686_16_gram1042_run0 := by decide +kernel

private def box27686_16_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1042_run0.bind (run row27686Orientation.signs 17 0x52b3b573b273b753b792b562b39852b6b26598a3b2a3ba83b573a2735273b79292a0))).map Grid.toRows)
private def box27686_16_gram1042_run32 : Option (Grid 12) := box27686_16_gram1042_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1042_run32_eq : (box27686_16_gram1042_run0.bind (run row27686Orientation.signs 17 0x52b3b573b273b753b792b562b39852b6b26598a3b2a3ba83b573a2735273b79292a0)) = box27686_16_gram1042_run32 := by decide +kernel

private theorem box27686_16_gram1042_run : box27686_16_gram1041_left.bind (run row27686Orientation.signs 49 0x52b3b573b273b753b792b562b39852b6b26598a3b2a3ba83b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a9409840974084a787a380a3a07375a1a471a051a341) = box27686_16_gram1042_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b3b573b273b753b792b562b39852b6b26598a3b2a3ba83b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a9409840974084a787a380a3a07375a1a471a051a341 box27686_16_gram1042_run0_eq (box27686_16_gram1042_run32_eq)

def box27686_16_gram1042 : Tree 12 := .close 49 0x52b3b573b273b753b792b562b39852b6b26598a3b2a3ba83b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a9409840974084a787a380a3a07375a1a471a051a341
private theorem box27686_16_gram1042_checked : box27686_16_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1041_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1042_run (by decide +kernel)

private def box27686_16_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1041_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b982a796a561a587938193987395738273217376a2a62132a0a94097409540914061a587a390a3a27321739143a05154315031a62132a0a940a2732173a07363725371a341403132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1043_run0 : Option (Grid 12) := box27686_16_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1043_run0_eq : (box27686_16_gram1041_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b982a796a561a587938193987395738273217376a2a62132a0a94097409540914061a587a390a3a27321739143a05154315031a62132a0a940a2732173a07363725371a341403132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_16_gram1043_run0 := by decide +kernel

private def box27686_16_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1043_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718621762186b982a796a561a587938193987395738273217376a2a62132a0a94097409540914061a5))).map Grid.toRows)
private def box27686_16_gram1043_run32 : Option (Grid 12) := box27686_16_gram1043_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1043_run32_eq : (box27686_16_gram1043_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718621762186b982a796a561a587938193987395738273217376a2a62132a0a94097409540914061a5)) = box27686_16_gram1043_run32 := by decide +kernel

private theorem box27686_16_gram1043_run : box27686_16_gram1041_right.bind (run row27686Orientation.signs 58 0x63b996b8b39898b6637596718621762186b982a796a561a587938193987395738273217376a2a62132a0a94097409540914061a587a390a3a27321739143a05154315031a62132a0a940a2732173a07363725371a341403132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_16_gram1043_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b6637596718621762186b982a796a561a587938193987395738273217376a2a62132a0a94097409540914061a587a390a3a27321739143a05154315031a62132a0a940a2732173a07363725371a341403132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341 box27686_16_gram1043_run0_eq (box27686_16_gram1043_run32_eq)

def box27686_16_gram1043 : Tree 12 := .close 58 0x63b996b8b39898b6637596718621762186b982a796a561a587938193987395738273217376a2a62132a0a94097409540914061a587a390a3a27321739143a05154315031a62132a0a940a2732173a07363725371a341403132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_16_gram1043_checked : box27686_16_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1041_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1043_run (by decide +kernel)

def box27686_16_gram1041 : Tree 12 := .split 8 0x9273403132705073a471437197317031 1 10 (149210258988269) box27686_16_gram1042 box27686_16_gram1043
private theorem box27686_16_gram1041_checked : box27686_16_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1040_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1041_run box27686_16_gram1041_left_eq box27686_16_gram1041_right_eq box27686_16_gram1042_checked box27686_16_gram1043_checked

private def box27686_16_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1040_right.bind (run row27686Orientation.signs 10 0x637221737653637253713270507375a143717031))).map Grid.toRows)
private def box27686_16_gram1044_run0 : Option (Grid 12) := box27686_16_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1044_run0_eq : (box27686_16_gram1040_right.bind (run row27686Orientation.signs 10 0x637221737653637253713270507375a143717031)) = box27686_16_gram1044_run0 := by decide +kernel

private theorem box27686_16_gram1044_run : box27686_16_gram1040_right.bind (run row27686Orientation.signs 10 0x637221737653637253713270507375a143717031) = box27686_16_gram1044_run0 :=
  box27686_16_gram1044_run0_eq

private def box27686_16_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1044_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1044_left : Option (Grid 12) := box27686_16_gram1044_leftRows.map Grid.ofRows
private theorem box27686_16_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1044_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1044_left := by decide +kernel

private def box27686_16_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1044_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1044_right : Option (Grid 12) := box27686_16_gram1044_rightRows.map Grid.ofRows
private theorem box27686_16_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1044_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1044_right := by decide +kernel

private def box27686_16_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1044_left.bind (run row27686Orientation.signs 32 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493a983a273914363728471a051a34150314031a940984084a743a787a380a384935273a07376a25371a3414031984084a780a3a273807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1045_run0 : Option (Grid 12) := box27686_16_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1045_run0_eq : (box27686_16_gram1044_left.bind (run row27686Orientation.signs 32 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493a983a273914363728471a051a34150314031a940984084a743a787a380a384935273a07376a25371a3414031984084a780a3a273807387a175a1a471a371a051)) = box27686_16_gram1045_run0 := by decide +kernel

private def box27686_16_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1045_run0.bind (run row27686Orientation.signs 32 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493))).map Grid.toRows)
private def box27686_16_gram1045_run32 : Option (Grid 12) := box27686_16_gram1045_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1045_run32_eq : (box27686_16_gram1045_run0.bind (run row27686Orientation.signs 32 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493)) = box27686_16_gram1045_run32 := by decide +kernel

private def box27686_16_gram1045_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1045_run32.bind (run row27686Orientation.signs 25 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273))).map Grid.toRows)
private def box27686_16_gram1045_run64 : Option (Grid 12) := box27686_16_gram1045_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1045_run64_eq : (box27686_16_gram1045_run32.bind (run row27686Orientation.signs 25 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273)) = box27686_16_gram1045_run64 := by decide +kernel

private theorem box27686_16_gram1045_run : box27686_16_gram1044_left.bind (run row27686Orientation.signs 89 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493a983a273914363728471a051a34150314031a940984084a743a787a380a384935273a07376a25371a3414031984084a780a3a273807387a175a1a471a371a051) = box27686_16_gram1045_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493a983a273914363728471a051a34150314031a940984084a743a787a380a384935273a07376a25371a3414031984084a780a3a273807387a175a1a471a371a051 box27686_16_gram1045_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493 box27686_16_gram1045_run32_eq (box27686_16_gram1045_run64_eq))

def box27686_16_gram1045 : Tree 12 := .close 89 0x409898b6807396718621762186b996b896a561a5819382739671957184718741a621862198409740914061a590a381938273807384718741a621a9409840914061a590a38193807384718741a621a940984061a5819398738073a653765363528471874198409740914097a387a390a38493a983a273914363728471a051a34150314031a940984084a743a787a380a384935273a07376a25371a3414031984084a780a3a273807387a175a1a471a371a051
private theorem box27686_16_gram1045_checked : box27686_16_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1044_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1045_run (by decide +kernel)

private def box27686_16_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1044_right.bind (run row27686Orientation.signs 32 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741a3414031a62132a043a761a5a273217380739143a62132a0984061a587a3a2738073a653765363525371a34184a743a7a67587a3527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1046_run0 : Option (Grid 12) := box27686_16_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1046_run0_eq : (box27686_16_gram1044_right.bind (run row27686Orientation.signs 32 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741a3414031a62132a043a761a5a273217380739143a62132a0984061a587a3a2738073a653765363525371a34184a743a7a67587a3527375a182a1a471a051a341)) = box27686_16_gram1046_run0 := by decide +kernel

private def box27686_16_gram1046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1046_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741))).map Grid.toRows)
private def box27686_16_gram1046_run32 : Option (Grid 12) := box27686_16_gram1046_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1046_run32_eq : (box27686_16_gram1046_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741)) = box27686_16_gram1046_run32 := by decide +kernel

private def box27686_16_gram1046_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1046_run32.bind (run row27686Orientation.signs 4 0x86b996b898b69873))).map Grid.toRows)
private def box27686_16_gram1046_run64 : Option (Grid 12) := box27686_16_gram1046_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1046_run64_eq : (box27686_16_gram1046_run32.bind (run row27686Orientation.signs 4 0x86b996b898b69873)) = box27686_16_gram1046_run64 := by decide +kernel

private theorem box27686_16_gram1046_run : box27686_16_gram1044_right.bind (run row27686Orientation.signs 68 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741a3414031a62132a043a761a5a273217380739143a62132a0984061a587a3a2738073a653765363525371a34184a743a7a67587a3527375a182a1a471a051a341) = box27686_16_gram1046_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741a3414031a62132a043a761a5a273217380739143a62132a0984061a587a3a2738073a653765363525371a34184a743a7a67587a3527375a182a1a471a051a341 box27686_16_gram1046_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741 box27686_16_gram1046_run32_eq (box27686_16_gram1046_run64_eq))

def box27686_16_gram1046 : Tree 12 := .close 68 0x86b996b898b6987387329671826197418621762186b961a587a381938273217391439671a6519741a341a621762132a098409740914084a743a761a587a38493a273914390439741a3414031a62132a043a761a5a273217380739143a62132a0984061a587a3a2738073a653765363525371a34184a743a7a67587a3527375a182a1a471a051a341
private theorem box27686_16_gram1046_checked : box27686_16_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1046_run (by decide +kernel)

def box27686_16_gram1044 : Tree 12 := .split 10 0x637221737653637253713270507375a143717031 1 10 (149210258988269) box27686_16_gram1045 box27686_16_gram1046
private theorem box27686_16_gram1044_checked : box27686_16_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1040_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1044_run box27686_16_gram1044_left_eq box27686_16_gram1044_right_eq box27686_16_gram1045_checked box27686_16_gram1046_checked

def box27686_16_gram1040 : Tree 12 := .split 0 0x0 1 7 (-79948863757265) box27686_16_gram1041 box27686_16_gram1044
private theorem box27686_16_gram1040_checked : box27686_16_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1032_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1040_run box27686_16_gram1040_left_eq box27686_16_gram1040_right_eq box27686_16_gram1041_checked box27686_16_gram1044_checked

def box27686_16_gram1032 : Tree 12 := .split 0 0x0 3 7 (51741067376034) box27686_16_gram1033 box27686_16_gram1040
theorem box27686_16_gram1032_checked : box27686_16_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1020_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1032_run box27686_16_gram1032_left_eq box27686_16_gram1032_right_eq box27686_16_gram1033_checked box27686_16_gram1040_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
