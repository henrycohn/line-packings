module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2240_left.bind (run row27686Orientation.signs 4 0x3210217375a12130))).map Grid.toRows)
private def box27686_27_gram2241_run0 : Option (Grid 12) := box27686_27_gram2241_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2241_run0_eq : (box27686_27_gram2240_left.bind (run row27686Orientation.signs 4 0x3210217375a12130)) = box27686_27_gram2241_run0 := by decide +kernel

private theorem box27686_27_gram2241_run : box27686_27_gram2240_left.bind (run row27686Orientation.signs 4 0x3210217375a12130) = box27686_27_gram2241_run0 :=
  box27686_27_gram2241_run0_eq

private def box27686_27_gram2241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2241_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2241_left : Option (Grid 12) := box27686_27_gram2241_leftRows.map Grid.ofRows
private theorem box27686_27_gram2241_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2241_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2241_left := by decide +kernel

private def box27686_27_gram2241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2241_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2241_right : Option (Grid 12) := box27686_27_gram2241_rightRows.map Grid.ofRows
private theorem box27686_27_gram2241_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2241_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2241_right := by decide +kernel

private def box27686_27_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2241_left.bind (run row27686Orientation.signs 9 0x63725471327043a787a375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2242_run0 : Option (Grid 12) := box27686_27_gram2242_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2242_run0_eq : (box27686_27_gram2241_left.bind (run row27686Orientation.signs 9 0x63725471327043a787a375a1a471a3717031)) = box27686_27_gram2242_run0 := by decide +kernel

private theorem box27686_27_gram2242_run : box27686_27_gram2241_left.bind (run row27686Orientation.signs 9 0x63725471327043a787a375a1a471a3717031) = box27686_27_gram2242_run0 :=
  box27686_27_gram2242_run0_eq

private def box27686_27_gram2242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2242_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2242_left : Option (Grid 12) := box27686_27_gram2242_leftRows.map Grid.ofRows
private theorem box27686_27_gram2242_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2242_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2242_left := by decide +kernel

private def box27686_27_gram2242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2242_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2242_right : Option (Grid 12) := box27686_27_gram2242_rightRows.map Grid.ofRows
private theorem box27686_27_gram2242_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2242_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2242_right := by decide +kernel

private def box27686_27_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2242_left.bind (run row27686Orientation.signs 32 0x80638653638260826372807260728562768160818261862186b963b996b8b39898b661759671857182618621762186b996b898b66175967186217621984084a761758273527381732173807387a182a197317621321061a581732173a653765391439043635287a153414031327043a787a352738173a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2243_run0 : Option (Grid 12) := box27686_27_gram2243_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2243_run0_eq : (box27686_27_gram2242_left.bind (run row27686Orientation.signs 32 0x80638653638260826372807260728562768160818261862186b963b996b8b39898b661759671857182618621762186b996b898b66175967186217621984084a761758273527381732173807387a182a197317621321061a581732173a653765391439043635287a153414031327043a787a352738173a3715371437170313270)) = box27686_27_gram2243_run0 := by decide +kernel

private def box27686_27_gram2243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2243_run0.bind (run row27686Orientation.signs 32 0x80638653638260826372807260728562768160818261862186b963b996b8b39898b661759671857182618621762186b996b898b66175967186217621984084a7))).map Grid.toRows)
private def box27686_27_gram2243_run32 : Option (Grid 12) := box27686_27_gram2243_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2243_run32_eq : (box27686_27_gram2243_run0.bind (run row27686Orientation.signs 32 0x80638653638260826372807260728562768160818261862186b963b996b8b39898b661759671857182618621762186b996b898b66175967186217621984084a7)) = box27686_27_gram2243_run32 := by decide +kernel

private theorem box27686_27_gram2243_run : box27686_27_gram2242_left.bind (run row27686Orientation.signs 64 0x80638653638260826372807260728562768160818261862186b963b996b8b39898b661759671857182618621762186b996b898b66175967186217621984084a761758273527381732173807387a182a197317621321061a581732173a653765391439043635287a153414031327043a787a352738173a3715371437170313270) = box27686_27_gram2243_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x80638653638260826372807260728562768160818261862186b963b996b8b39898b661759671857182618621762186b996b898b66175967186217621984084a761758273527381732173807387a182a197317621321061a581732173a653765391439043635287a153414031327043a787a352738173a3715371437170313270 box27686_27_gram2243_run0_eq (box27686_27_gram2243_run32_eq)

def box27686_27_gram2243 : Tree 12 := .close 64 0x80638653638260826372807260728562768160818261862186b963b996b8b39898b661759671857182618621762186b996b898b66175967186217621984084a761758273527381732173807387a182a197317621321061a581732173a653765391439043635287a153414031327043a787a352738173a3715371437170313270
private theorem box27686_27_gram2243_checked : box27686_27_gram2243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2242_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2243_run (by decide +kernel)

private def box27686_27_gram2244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2242_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661759671826186217621984086b996b898b66175817387a196718621762184a0984061758173807387a182a19731762184a061a584938273817321738073a653765391439043635287a14031327043a787a352738173a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2244_run0 : Option (Grid 12) := box27686_27_gram2244_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2244_run0_eq : (box27686_27_gram2242_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661759671826186217621984086b996b898b66175817387a196718621762184a0984061758173807387a182a19731762184a061a584938273817321738073a653765391439043635287a14031327043a787a352738173a073a072a3715371437170313270)) = box27686_27_gram2244_run0 := by decide +kernel

private def box27686_27_gram2244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2244_run0.bind (run row27686Orientation.signs 22 0x862186b996b898b661759671826186217621984086b996b898b66175817387a196718621762184a098406175))).map Grid.toRows)
private def box27686_27_gram2244_run32 : Option (Grid 12) := box27686_27_gram2244_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2244_run32_eq : (box27686_27_gram2244_run0.bind (run row27686Orientation.signs 22 0x862186b996b898b661759671826186217621984086b996b898b66175817387a196718621762184a098406175)) = box27686_27_gram2244_run32 := by decide +kernel

private theorem box27686_27_gram2244_run : box27686_27_gram2242_right.bind (run row27686Orientation.signs 54 0x862186b996b898b661759671826186217621984086b996b898b66175817387a196718621762184a0984061758173807387a182a19731762184a061a584938273817321738073a653765391439043635287a14031327043a787a352738173a073a072a3715371437170313270) = box27686_27_gram2244_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x862186b996b898b661759671826186217621984086b996b898b66175817387a196718621762184a0984061758173807387a182a19731762184a061a584938273817321738073a653765391439043635287a14031327043a787a352738173a073a072a3715371437170313270 box27686_27_gram2244_run0_eq (box27686_27_gram2244_run32_eq)

def box27686_27_gram2244 : Tree 12 := .close 54 0x862186b996b898b661759671826186217621984086b996b898b66175817387a196718621762184a0984061758173807387a182a19731762184a061a584938273817321738073a653765391439043635287a14031327043a787a352738173a073a072a3715371437170313270
private theorem box27686_27_gram2244_checked : box27686_27_gram2244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2242_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2244_run (by decide +kernel)

def box27686_27_gram2242 : Tree 12 := .split 9 0x63725471327043a787a375a1a471a3717031 3 7 (61749709646715) box27686_27_gram2243 box27686_27_gram2244
private theorem box27686_27_gram2242_checked : box27686_27_gram2242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2241_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2242_run box27686_27_gram2242_left_eq box27686_27_gram2242_right_eq box27686_27_gram2243_checked box27686_27_gram2244_checked

private def box27686_27_gram2245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2241_right.bind (run row27686Orientation.signs 21 0x2130321061a52173a65376536352537121306320321052732173607275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram2245_run0 : Option (Grid 12) := box27686_27_gram2245_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2245_run0_eq : (box27686_27_gram2241_right.bind (run row27686Orientation.signs 21 0x2130321061a52173a65376536352537121306320321052732173607275a1a4715471a371537143717031)) = box27686_27_gram2245_run0 := by decide +kernel

private theorem box27686_27_gram2245_run : box27686_27_gram2241_right.bind (run row27686Orientation.signs 21 0x2130321061a52173a65376536352537121306320321052732173607275a1a4715471a371537143717031) = box27686_27_gram2245_run0 :=
  box27686_27_gram2245_run0_eq

private def box27686_27_gram2245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2245_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2245_left : Option (Grid 12) := box27686_27_gram2245_leftRows.map Grid.ofRows
private theorem box27686_27_gram2245_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2245_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2245_left := by decide +kernel

private def box27686_27_gram2245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2245_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2245_right : Option (Grid 12) := box27686_27_gram2245_rightRows.map Grid.ofRows
private theorem box27686_27_gram2245_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2245_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2245_right := by decide +kernel

private def box27686_27_gram2246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2245_left.bind (run row27686Orientation.signs 32 0x6175217332102173762132102173321084a7a2738173217387a196713210617581732173975387a195419731762132102173914350314031321043a787a32173a072a371537170313210))).map Grid.toRows)
private def box27686_27_gram2246_run0 : Option (Grid 12) := box27686_27_gram2246_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2246_run0_eq : (box27686_27_gram2245_left.bind (run row27686Orientation.signs 32 0x6175217332102173762132102173321084a7a2738173217387a196713210617581732173975387a195419731762132102173914350314031321043a787a32173a072a371537170313210)) = box27686_27_gram2246_run0 := by decide +kernel

private def box27686_27_gram2246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2246_run0.bind (run row27686Orientation.signs 5 0x61752173321021737621))).map Grid.toRows)
private def box27686_27_gram2246_run32 : Option (Grid 12) := box27686_27_gram2246_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2246_run32_eq : (box27686_27_gram2246_run0.bind (run row27686Orientation.signs 5 0x61752173321021737621)) = box27686_27_gram2246_run32 := by decide +kernel

private theorem box27686_27_gram2246_run : box27686_27_gram2245_left.bind (run row27686Orientation.signs 37 0x6175217332102173762132102173321084a7a2738173217387a196713210617581732173975387a195419731762132102173914350314031321043a787a32173a072a371537170313210) = box27686_27_gram2246_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x6175217332102173762132102173321084a7a2738173217387a196713210617581732173975387a195419731762132102173914350314031321043a787a32173a072a371537170313210 box27686_27_gram2246_run0_eq (box27686_27_gram2246_run32_eq)

private def box27686_27_gram2246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2246_run32 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2246_left : Option (Grid 12) := box27686_27_gram2246_leftRows.map Grid.ofRows
private theorem box27686_27_gram2246_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2246_run32 0 0 1 10 (124242844696180) false = box27686_27_gram2246_left := by decide +kernel

private def box27686_27_gram2246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2246_run32 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2246_right : Option (Grid 12) := box27686_27_gram2246_rightRows.map Grid.ofRows
private theorem box27686_27_gram2246_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2246_run32 0 0 1 10 (124242844696180) true = box27686_27_gram2246_right := by decide +kernel

private def box27686_27_gram2247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2246_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686219840964086b996b898b69675647595748273817380739753605284a1954186217621984064a56375617587a382a3a2738273527381738073507387a175a184a154a182a1a4716471a371a621))).map Grid.toRows)
private def box27686_27_gram2247_run0 : Option (Grid 12) := box27686_27_gram2247_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2247_run0_eq : (box27686_27_gram2246_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686219840964086b996b898b69675647595748273817380739753605284a1954186217621984064a56375617587a382a3a2738273527381738073507387a175a184a154a182a1a4716471a371a621)) = box27686_27_gram2247_run0 := by decide +kernel

private def box27686_27_gram2247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2247_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b686219840964086b996b898b69675))).map Grid.toRows)
private def box27686_27_gram2247_run32 : Option (Grid 12) := box27686_27_gram2247_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2247_run32_eq : (box27686_27_gram2247_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b686219840964086b996b898b69675)) = box27686_27_gram2247_run32 := by decide +kernel

private theorem box27686_27_gram2247_run : box27686_27_gram2246_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b686219840964086b996b898b69675647595748273817380739753605284a1954186217621984064a56375617587a382a3a2738273527381738073507387a175a184a154a182a1a4716471a371a621) = box27686_27_gram2247_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b686219840964086b996b898b69675647595748273817380739753605284a1954186217621984064a56375617587a382a3a2738273527381738073507387a175a184a154a182a1a4716471a371a621 box27686_27_gram2247_run0_eq (box27686_27_gram2247_run32_eq)

def box27686_27_gram2247 : Tree 12 := .close 43 0x63b996b8b39898b686219840964086b996b898b69675647595748273817380739753605284a1954186217621984064a56375617587a382a3a2738273527381738073507387a175a184a154a182a1a4716471a371a621
private theorem box27686_27_gram2247_checked : box27686_27_gram2247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2246_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2247_run (by decide +kernel)

private def box27686_27_gram2248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2246_right.bind (run row27686Orientation.signs 32 0x86416431649086b963b996b8b39898b6967564756175957481739753605287a184a195419731503186217621984086b996b898b69675957482735273817321738073507397539543914387a184a15371534140318621762132a0984084a743a7617587a382a3a273827381732173a073807387a175a154a182a1a37176213210))).map Grid.toRows)
private def box27686_27_gram2248_run0 : Option (Grid 12) := box27686_27_gram2248_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2248_run0_eq : (box27686_27_gram2246_right.bind (run row27686Orientation.signs 32 0x86416431649086b963b996b8b39898b6967564756175957481739753605287a184a195419731503186217621984086b996b898b69675957482735273817321738073507397539543914387a184a15371534140318621762132a0984084a743a7617587a382a3a273827381732173a073807387a175a154a182a1a37176213210)) = box27686_27_gram2248_run0 := by decide +kernel

private def box27686_27_gram2248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2248_run0.bind (run row27686Orientation.signs 32 0x86416431649086b963b996b8b39898b6967564756175957481739753605287a184a195419731503186217621984086b996b898b6967595748273527381732173))).map Grid.toRows)
private def box27686_27_gram2248_run32 : Option (Grid 12) := box27686_27_gram2248_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2248_run32_eq : (box27686_27_gram2248_run0.bind (run row27686Orientation.signs 32 0x86416431649086b963b996b8b39898b6967564756175957481739753605287a184a195419731503186217621984086b996b898b6967595748273527381732173)) = box27686_27_gram2248_run32 := by decide +kernel

private theorem box27686_27_gram2248_run : box27686_27_gram2246_right.bind (run row27686Orientation.signs 64 0x86416431649086b963b996b8b39898b6967564756175957481739753605287a184a195419731503186217621984086b996b898b69675957482735273817321738073507397539543914387a184a15371534140318621762132a0984084a743a7617587a382a3a273827381732173a073807387a175a154a182a1a37176213210) = box27686_27_gram2248_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x86416431649086b963b996b8b39898b6967564756175957481739753605287a184a195419731503186217621984086b996b898b69675957482735273817321738073507397539543914387a184a15371534140318621762132a0984084a743a7617587a382a3a273827381732173a073807387a175a154a182a1a37176213210 box27686_27_gram2248_run0_eq (box27686_27_gram2248_run32_eq)

def box27686_27_gram2248 : Tree 12 := .close 64 0x86416431649086b963b996b8b39898b6967564756175957481739753605287a184a195419731503186217621984086b996b898b69675957482735273817321738073507397539543914387a184a15371534140318621762132a0984084a743a7617587a382a3a273827381732173a073807387a175a154a182a1a37176213210
private theorem box27686_27_gram2248_checked : box27686_27_gram2248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2246_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2248_run (by decide +kernel)

def box27686_27_gram2246 : Tree 12 := .split 37 0x6175217332102173762132102173321084a7a2738173217387a196713210617581732173975387a195419731762132102173914350314031321043a787a32173a072a371537170313210 1 10 (124242844696180) box27686_27_gram2247 box27686_27_gram2248
private theorem box27686_27_gram2246_checked : box27686_27_gram2246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2245_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2246_run box27686_27_gram2246_left_eq box27686_27_gram2246_right_eq box27686_27_gram2247_checked box27686_27_gram2248_checked

private def box27686_27_gram2249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2245_right.bind (run row27686Orientation.signs 28 0x762161758173217387a196719731762132a06175a2739753914395414031762132a043a787a3a2732173a0739143a072a371437170313210))).map Grid.toRows)
private def box27686_27_gram2249_run0 : Option (Grid 12) := box27686_27_gram2249_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2249_run0_eq : (box27686_27_gram2245_right.bind (run row27686Orientation.signs 28 0x762161758173217387a196719731762132a06175a2739753914395414031762132a043a787a3a2732173a0739143a072a371437170313210)) = box27686_27_gram2249_run0 := by decide +kernel

private theorem box27686_27_gram2249_run : box27686_27_gram2245_right.bind (run row27686Orientation.signs 28 0x762161758173217387a196719731762132a06175a2739753914395414031762132a043a787a3a2732173a0739143a072a371437170313210) = box27686_27_gram2249_run0 :=
  box27686_27_gram2249_run0_eq

private def box27686_27_gram2249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2249_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2249_left : Option (Grid 12) := box27686_27_gram2249_leftRows.map Grid.ofRows
private theorem box27686_27_gram2249_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2249_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2249_left := by decide +kernel

private def box27686_27_gram2249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2249_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2249_right : Option (Grid 12) := box27686_27_gram2249_rightRows.map Grid.ofRows
private theorem box27686_27_gram2249_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2249_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2249_right := by decide +kernel

private def box27686_27_gram2250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2249_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967586717621984096b898b696758273817321738073975384a186715371954132a0984084a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2250_run0 : Option (Grid 12) := box27686_27_gram2250_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2250_run0_eq : (box27686_27_gram2249_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967586717621984096b898b696758273817321738073975384a186715371954132a0984084a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_27_gram2250_run0 := by decide +kernel

private def box27686_27_gram2250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2250_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_27_gram2250_run32 : Option (Grid 12) := box27686_27_gram2250_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2250_run32_eq : (box27686_27_gram2250_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_27_gram2250_run32 := by decide +kernel

private theorem box27686_27_gram2250_run : box27686_27_gram2249_left.bind (run row27686Orientation.signs 34 0x826186b996b898b6967586717621984096b898b696758273817321738073975384a186715371954132a0984084a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_27_gram2250_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b6967586717621984096b898b696758273817321738073975384a186715371954132a0984084a7617587a3a2738173a073807387a175a154a1a471a371 box27686_27_gram2250_run0_eq (box27686_27_gram2250_run32_eq)

def box27686_27_gram2250 : Tree 12 := .close 34 0x826186b996b898b6967586717621984096b898b696758273817321738073975384a186715371954132a0984084a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_27_gram2250_checked : box27686_27_gram2250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2249_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2250_run (by decide +kernel)

private def box27686_27_gram2251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2249_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541973186217621984086b996b898b69675827381732173807397539543914387a184a18671537195415341403132a0984084a743a7617587a3a2738173a073807387a175a154a182a1a371))).map Grid.toRows)
private def box27686_27_gram2251_run0 : Option (Grid 12) := box27686_27_gram2251_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2251_run0_eq : (box27686_27_gram2249_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541973186217621984086b996b898b69675827381732173807397539543914387a184a18671537195415341403132a0984084a743a7617587a3a2738173a073807387a175a154a182a1a371)) = box27686_27_gram2251_run0 := by decide +kernel

private def box27686_27_gram2251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2251_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967597539541973186217621984086b9))).map Grid.toRows)
private def box27686_27_gram2251_run32 : Option (Grid 12) := box27686_27_gram2251_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2251_run32_eq : (box27686_27_gram2251_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967597539541973186217621984086b9)) = box27686_27_gram2251_run32 := by decide +kernel

private theorem box27686_27_gram2251_run : box27686_27_gram2249_right.bind (run row27686Orientation.signs 43 0x86b996b898b6967597539541973186217621984086b996b898b69675827381732173807397539543914387a184a18671537195415341403132a0984084a743a7617587a3a2738173a073807387a175a154a182a1a371) = box27686_27_gram2251_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967597539541973186217621984086b996b898b69675827381732173807397539543914387a184a18671537195415341403132a0984084a743a7617587a3a2738173a073807387a175a154a182a1a371 box27686_27_gram2251_run0_eq (box27686_27_gram2251_run32_eq)

def box27686_27_gram2251 : Tree 12 := .close 43 0x86b996b898b6967597539541973186217621984086b996b898b69675827381732173807397539543914387a184a18671537195415341403132a0984084a743a7617587a3a2738173a073807387a175a154a182a1a371
private theorem box27686_27_gram2251_checked : box27686_27_gram2251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2249_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2251_run (by decide +kernel)

def box27686_27_gram2249 : Tree 12 := .split 28 0x762161758173217387a196719731762132a06175a2739753914395414031762132a043a787a3a2732173a0739143a072a371437170313210 1 10 (124242844696180) box27686_27_gram2250 box27686_27_gram2251
private theorem box27686_27_gram2249_checked : box27686_27_gram2249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2245_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2249_run box27686_27_gram2249_left_eq box27686_27_gram2249_right_eq box27686_27_gram2250_checked box27686_27_gram2251_checked

def box27686_27_gram2245 : Tree 12 := .split 21 0x2130321061a52173a65376536352537121306320321052732173607275a1a4715471a371537143717031 3 7 (61749709646715) box27686_27_gram2246 box27686_27_gram2249
private theorem box27686_27_gram2245_checked : box27686_27_gram2245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2241_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2245_run box27686_27_gram2245_left_eq box27686_27_gram2245_right_eq box27686_27_gram2246_checked box27686_27_gram2249_checked

def box27686_27_gram2241 : Tree 12 := .split 4 0x3210217375a12130 1 7 (-39416545444152) box27686_27_gram2242 box27686_27_gram2245
theorem box27686_27_gram2241_checked : box27686_27_gram2241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2240_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2241_run box27686_27_gram2241_left_eq box27686_27_gram2241_right_eq box27686_27_gram2242_checked box27686_27_gram2245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
