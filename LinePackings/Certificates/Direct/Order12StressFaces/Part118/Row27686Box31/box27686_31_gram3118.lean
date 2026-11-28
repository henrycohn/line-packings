module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram3118_run : box27686_31_gram3102_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3102_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3102_right

private def box27686_31_gram3118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3102_right 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3118_left : Option (Grid 12) := box27686_31_gram3118_leftRows.map Grid.ofRows
private theorem box27686_31_gram3118_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3102_right 0 0 1 7 (-63048999460579) false = box27686_31_gram3118_left := by decide +kernel

private def box27686_31_gram3118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3102_right 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3118_right : Option (Grid 12) := box27686_31_gram3118_rightRows.map Grid.ofRows
private theorem box27686_31_gram3118_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3102_right 0 0 1 7 (-63048999460579) true = box27686_31_gram3118_right := by decide +kernel

private def box27686_31_gram3119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3118_left.bind (run row27686Orientation.signs 5 0x507375a1a47197317031))).map Grid.toRows)
private def box27686_31_gram3119_run0 : Option (Grid 12) := box27686_31_gram3119_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3119_run0_eq : (box27686_31_gram3118_left.bind (run row27686Orientation.signs 5 0x507375a1a47197317031)) = box27686_31_gram3119_run0 := by decide +kernel

private theorem box27686_31_gram3119_run : box27686_31_gram3118_left.bind (run row27686Orientation.signs 5 0x507375a1a47197317031) = box27686_31_gram3119_run0 :=
  box27686_31_gram3119_run0_eq

private def box27686_31_gram3119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3119_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3119_left : Option (Grid 12) := box27686_31_gram3119_leftRows.map Grid.ofRows
private theorem box27686_31_gram3119_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3119_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3119_left := by decide +kernel

private def box27686_31_gram3119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3119_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3119_right : Option (Grid 12) := box27686_31_gram3119_rightRows.map Grid.ofRows
private theorem box27686_31_gram3119_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3119_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3119_right := by decide +kernel

private def box27686_31_gram3120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3119_left.bind (run row27686Orientation.signs 32 0x81939840847187a184a78193637287a1984084a7819380737653637287a1984084a7819387a198408493819398409740217380739143904350314031327084a743a787a3a37153717031))).map Grid.toRows)
private def box27686_31_gram3120_run0 : Option (Grid 12) := box27686_31_gram3120_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3120_run0_eq : (box27686_31_gram3119_left.bind (run row27686Orientation.signs 32 0x81939840847187a184a78193637287a1984084a7819380737653637287a1984084a7819387a198408493819398409740217380739143904350314031327084a743a787a3a37153717031)) = box27686_31_gram3120_run0 := by decide +kernel

private def box27686_31_gram3120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3120_run0.bind (run row27686Orientation.signs 5 0x81939840847187a184a7))).map Grid.toRows)
private def box27686_31_gram3120_run32 : Option (Grid 12) := box27686_31_gram3120_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3120_run32_eq : (box27686_31_gram3120_run0.bind (run row27686Orientation.signs 5 0x81939840847187a184a7)) = box27686_31_gram3120_run32 := by decide +kernel

private theorem box27686_31_gram3120_run : box27686_31_gram3119_left.bind (run row27686Orientation.signs 37 0x81939840847187a184a78193637287a1984084a7819380737653637287a1984084a7819387a198408493819398409740217380739143904350314031327084a743a787a3a37153717031) = box27686_31_gram3120_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81939840847187a184a78193637287a1984084a7819380737653637287a1984084a7819387a198408493819398409740217380739143904350314031327084a743a787a3a37153717031 box27686_31_gram3120_run0_eq (box27686_31_gram3120_run32_eq)

private def box27686_31_gram3120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3120_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3120_left : Option (Grid 12) := box27686_31_gram3120_leftRows.map Grid.ofRows
private theorem box27686_31_gram3120_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3120_run32 0 0 1 10 (136869301531349) false = box27686_31_gram3120_left := by decide +kernel

private def box27686_31_gram3120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3120_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3120_right : Option (Grid 12) := box27686_31_gram3120_rightRows.map Grid.ofRows
private theorem box27686_31_gram3120_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3120_run32 0 0 1 10 (136869301531349) true = box27686_31_gram3120_right := by decide +kernel

private def box27686_31_gram3121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3120_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617596718621762196b861a582737653984387a184a19571a621862161a58193a2738273a6539143635287a18471537132a043a781939873527387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3121_run0 : Option (Grid 12) := box27686_31_gram3121_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3121_run0_eq : (box27686_31_gram3120_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617596718621762196b861a582737653984387a184a19571a621862161a58193a2738273a6539143635287a18471537132a043a781939873527387a175a182a1a471a371a051)) = box27686_31_gram3121_run0 := by decide +kernel

private def box27686_31_gram3121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3121_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b69675617596718621))).map Grid.toRows)
private def box27686_31_gram3121_run32 : Option (Grid 12) := box27686_31_gram3121_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3121_run32_eq : (box27686_31_gram3121_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b69675617596718621)) = box27686_31_gram3121_run32 := by decide +kernel

private theorem box27686_31_gram3121_run : box27686_31_gram3120_left.bind (run row27686Orientation.signs 40 0x862186b996b898b69675617596718621762196b861a582737653984387a184a19571a621862161a58193a2738273a6539143635287a18471537132a043a781939873527387a175a182a1a471a371a051) = box27686_31_gram3121_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862186b996b898b69675617596718621762196b861a582737653984387a184a19571a621862161a58193a2738273a6539143635287a18471537132a043a781939873527387a175a182a1a471a371a051 box27686_31_gram3121_run0_eq (box27686_31_gram3121_run32_eq)

def box27686_31_gram3121 : Tree 12 := .close 40 0x862186b996b898b69675617596718621762196b861a582737653984387a184a19571a621862161a58193a2738273a6539143635287a18471537132a043a781939873527387a175a182a1a471a371a051
private theorem box27686_31_gram3121_checked : box27686_31_gram3121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3120_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3121_run (by decide +kernel)

private def box27686_31_gram3122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3120_right.bind (run row27686Orientation.signs 32 0x98b6984384a196718471862186b996b8967561758193862176219840974084a761a58273807387a19571a62161a58193a273a653765398439143635284715371403143a787a3527375a1a471a371))).map Grid.toRows)
private def box27686_31_gram3122_run0 : Option (Grid 12) := box27686_31_gram3122_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3122_run0_eq : (box27686_31_gram3120_right.bind (run row27686Orientation.signs 32 0x98b6984384a196718471862186b996b8967561758193862176219840974084a761a58273807387a19571a62161a58193a273a653765398439143635284715371403143a787a3527375a1a471a371)) = box27686_31_gram3122_run0 := by decide +kernel

private def box27686_31_gram3122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3122_run0.bind (run row27686Orientation.signs 7 0x98b6984384a196718471862186b9))).map Grid.toRows)
private def box27686_31_gram3122_run32 : Option (Grid 12) := box27686_31_gram3122_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3122_run32_eq : (box27686_31_gram3122_run0.bind (run row27686Orientation.signs 7 0x98b6984384a196718471862186b9)) = box27686_31_gram3122_run32 := by decide +kernel

private theorem box27686_31_gram3122_run : box27686_31_gram3120_right.bind (run row27686Orientation.signs 39 0x98b6984384a196718471862186b996b8967561758193862176219840974084a761a58273807387a19571a62161a58193a273a653765398439143635284715371403143a787a3527375a1a471a371) = box27686_31_gram3122_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6984384a196718471862186b996b8967561758193862176219840974084a761a58273807387a19571a62161a58193a273a653765398439143635284715371403143a787a3527375a1a471a371 box27686_31_gram3122_run0_eq (box27686_31_gram3122_run32_eq)

def box27686_31_gram3122 : Tree 12 := .close 39 0x98b6984384a196718471862186b996b8967561758193862176219840974084a761a58273807387a19571a62161a58193a273a653765398439143635284715371403143a787a3527375a1a471a371
private theorem box27686_31_gram3122_checked : box27686_31_gram3122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3120_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3122_run (by decide +kernel)

def box27686_31_gram3120 : Tree 12 := .split 37 0x81939840847187a184a78193637287a1984084a7819380737653637287a1984084a7819387a198408493819398409740217380739143904350314031327084a743a787a3a37153717031 1 10 (136869301531349) box27686_31_gram3121 box27686_31_gram3122
private theorem box27686_31_gram3120_checked : box27686_31_gram3120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3119_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3120_run box27686_31_gram3120_left_eq box27686_31_gram3120_right_eq box27686_31_gram3121_checked box27686_31_gram3122_checked

private def box27686_31_gram3123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3119_right.bind (run row27686Orientation.signs 21 0x819363729840849321738073765391439043637240313270984084a743a787a38073a371537132717031))).map Grid.toRows)
private def box27686_31_gram3123_run0 : Option (Grid 12) := box27686_31_gram3123_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3123_run0_eq : (box27686_31_gram3119_right.bind (run row27686Orientation.signs 21 0x819363729840849321738073765391439043637240313270984084a743a787a38073a371537132717031)) = box27686_31_gram3123_run0 := by decide +kernel

private theorem box27686_31_gram3123_run : box27686_31_gram3119_right.bind (run row27686Orientation.signs 21 0x819363729840849321738073765391439043637240313270984084a743a787a38073a371537132717031) = box27686_31_gram3123_run0 :=
  box27686_31_gram3123_run0_eq

private def box27686_31_gram3123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3123_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3123_left : Option (Grid 12) := box27686_31_gram3123_leftRows.map Grid.ofRows
private theorem box27686_31_gram3123_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3123_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3123_left := by decide +kernel

private def box27686_31_gram3123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3123_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3123_right : Option (Grid 12) := box27686_31_gram3123_rightRows.map Grid.ofRows
private theorem box27686_31_gram3123_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3123_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3123_right := by decide +kernel

private def box27686_31_gram3124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3123_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967595718621762121a0974096b861a582737653984387a184a1a05190315031a621862161a58193a6539143635253714031984084a743a7a2738273527387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3124_run0 : Option (Grid 12) := box27686_31_gram3124_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3124_run0_eq : (box27686_31_gram3123_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967595718621762121a0974096b861a582737653984387a184a1a05190315031a621862161a58193a6539143635253714031984084a743a7a2738273527387a175a182a1a471a371)) = box27686_31_gram3124_run0 := by decide +kernel

private def box27686_31_gram3124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3124_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675957186217621))).map Grid.toRows)
private def box27686_31_gram3124_run32 : Option (Grid 12) := box27686_31_gram3124_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3124_run32_eq : (box27686_31_gram3124_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675957186217621)) = box27686_31_gram3124_run32 := by decide +kernel

private theorem box27686_31_gram3124_run : box27686_31_gram3123_left.bind (run row27686Orientation.signs 39 0x86b996b898b6967595718621762121a0974096b861a582737653984387a184a1a05190315031a621862161a58193a6539143635253714031984084a743a7a2738273527387a175a182a1a471a371) = box27686_31_gram3124_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b6967595718621762121a0974096b861a582737653984387a184a1a05190315031a621862161a58193a6539143635253714031984084a743a7a2738273527387a175a182a1a471a371 box27686_31_gram3124_run0_eq (box27686_31_gram3124_run32_eq)

def box27686_31_gram3124 : Tree 12 := .close 39 0x86b996b898b6967595718621762121a0974096b861a582737653984387a184a1a05190315031a621862161a58193a6539143635253714031984084a743a7a2738273527387a175a182a1a471a371
private theorem box27686_31_gram3124_checked : box27686_31_gram3124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3123_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3124_run (by decide +kernel)

private def box27686_31_gram3125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3123_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175984384718621762121a061a5827387a19571a05197415031a62161a58193a653914363525371984084a743a7a273527387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3125_run0 : Option (Grid 12) := box27686_31_gram3125_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3125_run0_eq : (box27686_31_gram3123_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175984384718621762121a061a5827387a19571a05197415031a62161a58193a653914363525371984084a743a7a273527387a175a182a1a471a371)) = box27686_31_gram3125_run0 := by decide +kernel

private def box27686_31_gram3125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3125_run0.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_31_gram3125_run32 : Option (Grid 12) := box27686_31_gram3125_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3125_run32_eq : (box27686_31_gram3125_run0.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_31_gram3125_run32 := by decide +kernel

private theorem box27686_31_gram3125_run : box27686_31_gram3123_right.bind (run row27686Orientation.signs 35 0x826186b996b898b696756175984384718621762121a061a5827387a19571a05197415031a62161a58193a653914363525371984084a743a7a273527387a175a182a1a471a371) = box27686_31_gram3125_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826186b996b898b696756175984384718621762121a061a5827387a19571a05197415031a62161a58193a653914363525371984084a743a7a273527387a175a182a1a471a371 box27686_31_gram3125_run0_eq (box27686_31_gram3125_run32_eq)

def box27686_31_gram3125 : Tree 12 := .close 35 0x826186b996b898b696756175984384718621762121a061a5827387a19571a05197415031a62161a58193a653914363525371984084a743a7a273527387a175a182a1a471a371
private theorem box27686_31_gram3125_checked : box27686_31_gram3125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3123_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3125_run (by decide +kernel)

def box27686_31_gram3123 : Tree 12 := .split 21 0x819363729840849321738073765391439043637240313270984084a743a787a38073a371537132717031 1 10 (136869301531349) box27686_31_gram3124 box27686_31_gram3125
private theorem box27686_31_gram3123_checked : box27686_31_gram3123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3119_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3123_run box27686_31_gram3123_left_eq box27686_31_gram3123_right_eq box27686_31_gram3124_checked box27686_31_gram3125_checked

def box27686_31_gram3119 : Tree 12 := .split 5 0x507375a1a47197317031 3 7 (74960377582070) box27686_31_gram3120 box27686_31_gram3123
private theorem box27686_31_gram3119_checked : box27686_31_gram3119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3118_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3119_run box27686_31_gram3119_left_eq box27686_31_gram3119_right_eq box27686_31_gram3120_checked box27686_31_gram3123_checked

private def box27686_31_gram3126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3118_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram3126_run0 : Option (Grid 12) := box27686_31_gram3126_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3126_run0_eq : (box27686_31_gram3118_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031)) = box27686_31_gram3126_run0 := by decide +kernel

private theorem box27686_31_gram3126_run : box27686_31_gram3118_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031) = box27686_31_gram3126_run0 :=
  box27686_31_gram3126_run0_eq

private def box27686_31_gram3126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3126_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3126_left : Option (Grid 12) := box27686_31_gram3126_leftRows.map Grid.ofRows
private theorem box27686_31_gram3126_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3126_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3126_left := by decide +kernel

private def box27686_31_gram3126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3126_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3126_right : Option (Grid 12) := box27686_31_gram3126_rightRows.map Grid.ofRows
private theorem box27686_31_gram3126_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3126_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3126_right := by decide +kernel

private def box27686_31_gram3127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3126_left.bind (run row27686Orientation.signs 12 0x6352527321734031327043a787a36372a072a37153717031))).map Grid.toRows)
private def box27686_31_gram3127_run0 : Option (Grid 12) := box27686_31_gram3127_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3127_run0_eq : (box27686_31_gram3126_left.bind (run row27686Orientation.signs 12 0x6352527321734031327043a787a36372a072a37153717031)) = box27686_31_gram3127_run0 := by decide +kernel

private theorem box27686_31_gram3127_run : box27686_31_gram3126_left.bind (run row27686Orientation.signs 12 0x6352527321734031327043a787a36372a072a37153717031) = box27686_31_gram3127_run0 :=
  box27686_31_gram3127_run0_eq

private def box27686_31_gram3127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3127_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3127_left : Option (Grid 12) := box27686_31_gram3127_leftRows.map Grid.ofRows
private theorem box27686_31_gram3127_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3127_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3127_left := by decide +kernel

private def box27686_31_gram3127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3127_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3127_right : Option (Grid 12) := box27686_31_gram3127_rightRows.map Grid.ofRows
private theorem box27686_31_gram3127_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3127_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3127_right := by decide +kernel

private def box27686_31_gram3128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3127_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b9967561758193807398439671957184719731762161a584938193827391439043a621984084a743a761a587a3a2738073a653765375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3128_run0 : Option (Grid 12) := box27686_31_gram3128_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3128_run0_eq : (box27686_31_gram3127_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b9967561758193807398439671957184719731762161a584938193827391439043a621984084a743a761a587a3a2738073a653765375a182a1a471a371)) = box27686_31_gram3128_run0 := by decide +kernel

private def box27686_31_gram3128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3128_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621))).map Grid.toRows)
private def box27686_31_gram3128_run32 : Option (Grid 12) := box27686_31_gram3128_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3128_run32_eq : (box27686_31_gram3128_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621)) = box27686_31_gram3128_run32 := by decide +kernel

private theorem box27686_31_gram3128_run : box27686_31_gram3127_left.bind (run row27686Orientation.signs 38 0x86b996b898b6967186217621984086b9967561758193807398439671957184719731762161a584938193827391439043a621984084a743a761a587a3a2738073a653765375a182a1a471a371) = box27686_31_gram3128_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6967186217621984086b9967561758193807398439671957184719731762161a584938193827391439043a621984084a743a761a587a3a2738073a653765375a182a1a471a371 box27686_31_gram3128_run0_eq (box27686_31_gram3128_run32_eq)

def box27686_31_gram3128 : Tree 12 := .close 38 0x86b996b898b6967186217621984086b9967561758193807398439671957184719731762161a584938193827391439043a621984084a743a761a587a3a2738073a653765375a182a1a471a371
private theorem box27686_31_gram3128_checked : box27686_31_gram3128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3127_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3128_run (by decide +kernel)

private def box27686_31_gram3129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3127_right.bind (run row27686Orientation.signs 32 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940984084a76175819387a1a051973150317621984061a58193807376539143904353714031a621984084a743a761a587a3a2738073a65387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3129_run0 : Option (Grid 12) := box27686_31_gram3129_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3129_run0_eq : (box27686_31_gram3127_right.bind (run row27686Orientation.signs 32 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940984084a76175819387a1a051973150317621984061a58193807376539143904353714031a621984084a743a761a587a3a2738073a65387a175a182a1a471a371)) = box27686_31_gram3129_run0 := by decide +kernel

private def box27686_31_gram3129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3129_run0.bind (run row27686Orientation.signs 32 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940))).map Grid.toRows)
private def box27686_31_gram3129_run32 : Option (Grid 12) := box27686_31_gram3129_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3129_run32_eq : (box27686_31_gram3129_run0.bind (run row27686Orientation.signs 32 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940)) = box27686_31_gram3129_run32 := by decide +kernel

private def box27686_31_gram3129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3129_run32.bind (run row27686Orientation.signs 2 0x819798b6))).map Grid.toRows)
private def box27686_31_gram3129_run64 : Option (Grid 12) := box27686_31_gram3129_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3129_run64_eq : (box27686_31_gram3129_run32.bind (run row27686Orientation.signs 2 0x819798b6)) = box27686_31_gram3129_run64 := by decide +kernel

private theorem box27686_31_gram3129_run : box27686_31_gram3127_right.bind (run row27686Orientation.signs 66 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940984084a76175819387a1a051973150317621984061a58193807376539143904353714031a621984084a743a761a587a3a2738073a65387a175a182a1a471a371) = box27686_31_gram3129_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940984084a76175819387a1a051973150317621984061a58193807376539143904353714031a621984084a743a761a587a3a2738073a65387a175a182a1a471a371 box27686_31_gram3129_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940 box27686_31_gram3129_run32_eq (box27686_31_gram3129_run64_eq))

def box27686_31_gram3129 : Tree 12 := .close 66 0x819798b697a387a3a983a382873296718261862186b996b898b661758193967182618621762121a0984086b961758193a2738273807387a196718471762132a021a0a940984084a76175819387a1a051973150317621984061a58193807376539143904353714031a621984084a743a761a587a3a2738073a65387a175a182a1a471a371
private theorem box27686_31_gram3129_checked : box27686_31_gram3129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3127_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3129_run (by decide +kernel)

def box27686_31_gram3127 : Tree 12 := .split 12 0x6352527321734031327043a787a36372a072a37153717031 1 10 (136869301531349) box27686_31_gram3128 box27686_31_gram3129
private theorem box27686_31_gram3127_checked : box27686_31_gram3127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3126_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3127_run box27686_31_gram3127_left_eq box27686_31_gram3127_right_eq box27686_31_gram3128_checked box27686_31_gram3129_checked

private def box27686_31_gram3130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3126_right.bind (run row27686Orientation.signs 30 0x81939840807387a184a08193807387a19840819398a084a0a94021738073914390436372a05150314031327084a743a787a3a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3130_run0 : Option (Grid 12) := box27686_31_gram3130_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3130_run0_eq : (box27686_31_gram3126_right.bind (run row27686Orientation.signs 30 0x81939840807387a184a08193807387a19840819398a084a0a94021738073914390436372a05150314031327084a743a787a3a072a371537143717031)) = box27686_31_gram3130_run0 := by decide +kernel

private theorem box27686_31_gram3130_run : box27686_31_gram3126_right.bind (run row27686Orientation.signs 30 0x81939840807387a184a08193807387a19840819398a084a0a94021738073914390436372a05150314031327084a743a787a3a072a371537143717031) = box27686_31_gram3130_run0 :=
  box27686_31_gram3130_run0_eq

private def box27686_31_gram3130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3130_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3130_left : Option (Grid 12) := box27686_31_gram3130_leftRows.map Grid.ofRows
private theorem box27686_31_gram3130_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3130_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3130_left := by decide +kernel

private def box27686_31_gram3130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3130_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3130_right : Option (Grid 12) := box27686_31_gram3130_rightRows.map Grid.ofRows
private theorem box27686_31_gram3130_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3130_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3130_right := by decide +kernel

private def box27686_31_gram3131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3130_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175607296718621762186b99675617580739843967195718471954197317621984061a581938273a6537653914363525371403132a0984084a743a787a380a3527375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3131_run0 : Option (Grid 12) := box27686_31_gram3131_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3131_run0_eq : (box27686_31_gram3130_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175607296718621762186b99675617580739843967195718471954197317621984061a581938273a6537653914363525371403132a0984084a743a787a380a3527375a154a182a1a471a371a051)) = box27686_31_gram3131_run0 := by decide +kernel

private def box27686_31_gram3131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3131_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b66175607296718621762186b99675))).map Grid.toRows)
private def box27686_31_gram3131_run32 : Option (Grid 12) := box27686_31_gram3131_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3131_run32_eq : (box27686_31_gram3131_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b66175607296718621762186b99675)) = box27686_31_gram3131_run32 := by decide +kernel

private theorem box27686_31_gram3131_run : box27686_31_gram3130_left.bind (run row27686Orientation.signs 45 0x70627681608186b996b898b66175607296718621762186b99675617580739843967195718471954197317621984061a581938273a6537653914363525371403132a0984084a743a787a380a3527375a154a182a1a471a371a051) = box27686_31_gram3131_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x70627681608186b996b898b66175607296718621762186b99675617580739843967195718471954197317621984061a581938273a6537653914363525371403132a0984084a743a787a380a3527375a154a182a1a471a371a051 box27686_31_gram3131_run0_eq (box27686_31_gram3131_run32_eq)

def box27686_31_gram3131 : Tree 12 := .close 45 0x70627681608186b996b898b66175607296718621762186b99675617580739843967195718471954197317621984061a581938273a6537653914363525371403132a0984084a743a787a380a3527375a154a182a1a471a371a051
private theorem box27686_31_gram3131_checked : box27686_31_gram3131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3130_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3131_run (by decide +kernel)

private def box27686_31_gram3132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3130_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b6617596718621762186b9617581939671762121a0984061758471a05197315031762161a58193a27382738073a65376539143904363525371984084a743a732a787a35273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3132_run0 : Option (Grid 12) := box27686_31_gram3132_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3132_run0_eq : (box27686_31_gram3130_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b6617596718621762186b9617581939671762121a0984061758471a05197315031762161a58193a27382738073a65376539143904363525371984084a743a732a787a35273807387a175a182a1a471a371)) = box27686_31_gram3132_run0 := by decide +kernel

private def box27686_31_gram3132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3132_run0.bind (run row27686Orientation.signs 17 0x60828072607276816081826186b996b898b6617596718621762186b9617581939671))).map Grid.toRows)
private def box27686_31_gram3132_run32 : Option (Grid 12) := box27686_31_gram3132_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3132_run32_eq : (box27686_31_gram3132_run0.bind (run row27686Orientation.signs 17 0x60828072607276816081826186b996b898b6617596718621762186b9617581939671)) = box27686_31_gram3132_run32 := by decide +kernel

private theorem box27686_31_gram3132_run : box27686_31_gram3130_right.bind (run row27686Orientation.signs 49 0x60828072607276816081826186b996b898b6617596718621762186b9617581939671762121a0984061758471a05197315031762161a58193a27382738073a65376539143904363525371984084a743a732a787a35273807387a175a182a1a471a371) = box27686_31_gram3132_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x60828072607276816081826186b996b898b6617596718621762186b9617581939671762121a0984061758471a05197315031762161a58193a27382738073a65376539143904363525371984084a743a732a787a35273807387a175a182a1a471a371 box27686_31_gram3132_run0_eq (box27686_31_gram3132_run32_eq)

def box27686_31_gram3132 : Tree 12 := .close 49 0x60828072607276816081826186b996b898b6617596718621762186b9617581939671762121a0984061758471a05197315031762161a58193a27382738073a65376539143904363525371984084a743a732a787a35273807387a175a182a1a471a371
private theorem box27686_31_gram3132_checked : box27686_31_gram3132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3130_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3132_run (by decide +kernel)

def box27686_31_gram3130 : Tree 12 := .split 30 0x81939840807387a184a08193807387a19840819398a084a0a94021738073914390436372a05150314031327084a743a787a3a072a371537143717031 1 10 (136869301531349) box27686_31_gram3131 box27686_31_gram3132
private theorem box27686_31_gram3130_checked : box27686_31_gram3130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3126_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3130_run box27686_31_gram3130_left_eq box27686_31_gram3130_right_eq box27686_31_gram3131_checked box27686_31_gram3132_checked

def box27686_31_gram3126 : Tree 12 := .split 9 0x76536372327043a7507375a1a471a3717031 3 7 (74960377582070) box27686_31_gram3127 box27686_31_gram3130
private theorem box27686_31_gram3126_checked : box27686_31_gram3126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3118_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3126_run box27686_31_gram3126_left_eq box27686_31_gram3126_right_eq box27686_31_gram3127_checked box27686_31_gram3130_checked

def box27686_31_gram3118 : Tree 12 := .split 0 0x0 1 7 (-63048999460579) box27686_31_gram3119 box27686_31_gram3126
theorem box27686_31_gram3118_checked : box27686_31_gram3118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3102_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3118_run box27686_31_gram3118_left_eq box27686_31_gram3118_right_eq box27686_31_gram3119_checked box27686_31_gram3126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
