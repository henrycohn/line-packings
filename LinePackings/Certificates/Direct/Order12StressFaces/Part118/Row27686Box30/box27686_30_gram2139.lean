module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2139_run : box27686_30_gram2138_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2138_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2138_left

private def box27686_30_gram2139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2138_left 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2139_left : Option (Grid 12) := box27686_30_gram2139_leftRows.map Grid.ofRows
private theorem box27686_30_gram2139_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2138_left 0 0 1 7 (-40828986136859) false = box27686_30_gram2139_left := by decide +kernel

private def box27686_30_gram2139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2138_left 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2139_right : Option (Grid 12) := box27686_30_gram2139_rightRows.map Grid.ofRows
private theorem box27686_30_gram2139_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2138_left 0 0 1 7 (-40828986136859) true = box27686_30_gram2139_right := by decide +kernel

private def box27686_30_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2139_left.bind (run row27686Orientation.signs 5 0xa273504375a1a3713271))).map Grid.toRows)
private def box27686_30_gram2140_run0 : Option (Grid 12) := box27686_30_gram2140_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2140_run0_eq : (box27686_30_gram2139_left.bind (run row27686Orientation.signs 5 0xa273504375a1a3713271)) = box27686_30_gram2140_run0 := by decide +kernel

private theorem box27686_30_gram2140_run : box27686_30_gram2139_left.bind (run row27686Orientation.signs 5 0xa273504375a1a3713271) = box27686_30_gram2140_run0 :=
  box27686_30_gram2140_run0_eq

private def box27686_30_gram2140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2140_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2140_left : Option (Grid 12) := box27686_30_gram2140_leftRows.map Grid.ofRows
private theorem box27686_30_gram2140_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2140_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2140_left := by decide +kernel

private def box27686_30_gram2140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2140_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2140_right : Option (Grid 12) := box27686_30_gram2140_rightRows.map Grid.ofRows
private theorem box27686_30_gram2140_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2140_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2140_right := by decide +kernel

private def box27686_30_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2140_left.bind (run row27686Orientation.signs 5 0x3270213087a3a0727031))).map Grid.toRows)
private def box27686_30_gram2141_run0 : Option (Grid 12) := box27686_30_gram2141_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2141_run0_eq : (box27686_30_gram2140_left.bind (run row27686Orientation.signs 5 0x3270213087a3a0727031)) = box27686_30_gram2141_run0 := by decide +kernel

private theorem box27686_30_gram2141_run : box27686_30_gram2140_left.bind (run row27686Orientation.signs 5 0x3270213087a3a0727031) = box27686_30_gram2141_run0 :=
  box27686_30_gram2141_run0_eq

private def box27686_30_gram2141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2141_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2141_left : Option (Grid 12) := box27686_30_gram2141_leftRows.map Grid.ofRows
private theorem box27686_30_gram2141_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2141_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2141_left := by decide +kernel

private def box27686_30_gram2141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2141_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2141_right : Option (Grid 12) := box27686_30_gram2141_rightRows.map Grid.ofRows
private theorem box27686_30_gram2141_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2141_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2141_right := by decide +kernel

private def box27686_30_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2141_left.bind (run row27686Orientation.signs 26 0x6372765363727653637252a121a098407653a27184a021a0849087a15371a271403121a043a7a0738073637275a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2142_run0 : Option (Grid 12) := box27686_30_gram2142_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2142_run0_eq : (box27686_30_gram2141_left.bind (run row27686Orientation.signs 26 0x6372765363727653637252a121a098407653a27184a021a0849087a15371a271403121a043a7a0738073637275a1a471a371a271)) = box27686_30_gram2142_run0 := by decide +kernel

private theorem box27686_30_gram2142_run : box27686_30_gram2141_left.bind (run row27686Orientation.signs 26 0x6372765363727653637252a121a098407653a27184a021a0849087a15371a271403121a043a7a0738073637275a1a471a371a271) = box27686_30_gram2142_run0 :=
  box27686_30_gram2142_run0_eq

private def box27686_30_gram2142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2142_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2142_left : Option (Grid 12) := box27686_30_gram2142_leftRows.map Grid.ofRows
private theorem box27686_30_gram2142_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2142_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2142_left := by decide +kernel

private def box27686_30_gram2142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2142_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2142_right : Option (Grid 12) := box27686_30_gram2142_rightRows.map Grid.ofRows
private theorem box27686_30_gram2142_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2142_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2142_right := by decide +kernel

private def box27686_30_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2142_left.bind (run row27686Orientation.signs 32 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a761a5a6756175819386738173a073807398439143a07263526152763287a175a184a154a1a471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_30_gram2143_run0 : Option (Grid 12) := box27686_30_gram2143_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2143_run0_eq : (box27686_30_gram2142_left.bind (run row27686Orientation.signs 32 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a761a5a6756175819386738173a073807398439143a07263526152763287a175a184a154a1a471a371637153714371a271527132717031)) = box27686_30_gram2143_run0 := by decide +kernel

private def box27686_30_gram2143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2143_run0.bind (run row27686Orientation.signs 12 0x98b686a5a675967597839753984387a185a195418541a621))).map Grid.toRows)
private def box27686_30_gram2143_run32 : Option (Grid 12) := box27686_30_gram2143_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2143_run32_eq : (box27686_30_gram2143_run0.bind (run row27686Orientation.signs 12 0x98b686a5a675967597839753984387a185a195418541a621)) = box27686_30_gram2143_run32 := by decide +kernel

private theorem box27686_30_gram2143_run : box27686_30_gram2142_left.bind (run row27686Orientation.signs 44 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a761a5a6756175819386738173a073807398439143a07263526152763287a175a184a154a1a471a371637153714371a271527132717031) = box27686_30_gram2143_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a761a5a6756175819386738173a073807398439143a07263526152763287a175a184a154a1a471a371637153714371a271527132717031 box27686_30_gram2143_run0_eq (box27686_30_gram2143_run32_eq)

def box27686_30_gram2143 : Tree 12 := .close 44 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a761a5a6756175819386738173a073807398439143a07263526152763287a175a184a154a1a471a371637153714371a271527132717031
private theorem box27686_30_gram2143_checked : box27686_30_gram2143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2142_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2143_run (by decide +kernel)

private def box27686_30_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2142_right.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675617597838673817380739843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031))).map Grid.toRows)
private def box27686_30_gram2144_run0 : Option (Grid 12) := box27686_30_gram2144_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2144_run0_eq : (box27686_30_gram2142_right.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675617597838673817380739843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031)) = box27686_30_gram2144_run0 := by decide +kernel

private def box27686_30_gram2144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2144_run0.bind (run row27686Orientation.signs 15 0x762121a07680618086b960a996b896756175978386738173807398436352))).map Grid.toRows)
private def box27686_30_gram2144_run32 : Option (Grid 12) := box27686_30_gram2144_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2144_run32_eq : (box27686_30_gram2144_run0.bind (run row27686Orientation.signs 15 0x762121a07680618086b960a996b896756175978386738173807398436352)) = box27686_30_gram2144_run32 := by decide +kernel

private theorem box27686_30_gram2144_run : box27686_30_gram2142_right.bind (run row27686Orientation.signs 47 0x762121a07680618086b960a996b89675617597838673817380739843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031) = box27686_30_gram2144_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x762121a07680618086b960a996b89675617597838673817380739843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031 box27686_30_gram2144_run0_eq (box27686_30_gram2144_run32_eq)

def box27686_30_gram2144 : Tree 12 := .close 47 0x762121a07680618086b960a996b89675617597838673817380739843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031
private theorem box27686_30_gram2144_checked : box27686_30_gram2144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2142_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2144_run (by decide +kernel)

def box27686_30_gram2142 : Tree 12 := .split 26 0x6372765363727653637252a121a098407653a27184a021a0849087a15371a271403121a043a7a0738073637275a1a471a371a271 1 7 (-46305293228487) box27686_30_gram2143 box27686_30_gram2144
private theorem box27686_30_gram2142_checked : box27686_30_gram2142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2141_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2142_run box27686_30_gram2142_left_eq box27686_30_gram2142_right_eq box27686_30_gram2143_checked box27686_30_gram2144_checked

private def box27686_30_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2141_right.bind (run row27686Orientation.signs 25 0x637252a121a076536372a27121a0a271984084a021a0a2715341403121a0849043a787a3a073807375a154a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2145_run0 : Option (Grid 12) := box27686_30_gram2145_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2145_run0_eq : (box27686_30_gram2141_right.bind (run row27686Orientation.signs 25 0x637252a121a076536372a27121a0a271984084a021a0a2715341403121a0849043a787a3a073807375a154a1a471a371a271)) = box27686_30_gram2145_run0 := by decide +kernel

private theorem box27686_30_gram2145_run : box27686_30_gram2141_right.bind (run row27686Orientation.signs 25 0x637252a121a076536372a27121a0a271984084a021a0a2715341403121a0849043a787a3a073807375a154a1a471a371a271) = box27686_30_gram2145_run0 :=
  box27686_30_gram2145_run0_eq

private def box27686_30_gram2145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2145_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2145_left : Option (Grid 12) := box27686_30_gram2145_leftRows.map Grid.ofRows
private theorem box27686_30_gram2145_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2145_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2145_left := by decide +kernel

private def box27686_30_gram2145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2145_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2145_right : Option (Grid 12) := box27686_30_gram2145_rightRows.map Grid.ofRows
private theorem box27686_30_gram2145_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2145_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2145_right := by decide +kernel

private def box27686_30_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2145_left.bind (run row27686Orientation.signs 32 0x768086b960a996b896758675978385738073984395718571537197419541a621762184a021a0a94043a761a5a67587a38193a983a0738073a6539143a0726072635287a175a154a1a471a37153714371a271527132717031))).map Grid.toRows)
private def box27686_30_gram2146_run0 : Option (Grid 12) := box27686_30_gram2146_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2146_run0_eq : (box27686_30_gram2145_left.bind (run row27686Orientation.signs 32 0x768086b960a996b896758675978385738073984395718571537197419541a621762184a021a0a94043a761a5a67587a38193a983a0738073a6539143a0726072635287a175a154a1a471a37153714371a271527132717031)) = box27686_30_gram2146_run0 := by decide +kernel

private def box27686_30_gram2146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2146_run0.bind (run row27686Orientation.signs 12 0x768086b960a996b896758675978385738073984395718571))).map Grid.toRows)
private def box27686_30_gram2146_run32 : Option (Grid 12) := box27686_30_gram2146_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2146_run32_eq : (box27686_30_gram2146_run0.bind (run row27686Orientation.signs 12 0x768086b960a996b896758675978385738073984395718571)) = box27686_30_gram2146_run32 := by decide +kernel

private theorem box27686_30_gram2146_run : box27686_30_gram2145_left.bind (run row27686Orientation.signs 44 0x768086b960a996b896758675978385738073984395718571537197419541a621762184a021a0a94043a761a5a67587a38193a983a0738073a6539143a0726072635287a175a154a1a471a37153714371a271527132717031) = box27686_30_gram2146_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x768086b960a996b896758675978385738073984395718571537197419541a621762184a021a0a94043a761a5a67587a38193a983a0738073a6539143a0726072635287a175a154a1a471a37153714371a271527132717031 box27686_30_gram2146_run0_eq (box27686_30_gram2146_run32_eq)

def box27686_30_gram2146 : Tree 12 := .close 44 0x768086b960a996b896758675978385738073984395718571537197419541a621762184a021a0a94043a761a5a67587a38193a983a0738073a6539143a0726072635287a175a154a1a471a37153714371a271527132717031
private theorem box27686_30_gram2146_checked : box27686_30_gram2146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2145_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2146_run (by decide +kernel)

private def box27686_30_gram2147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2145_right.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b896756175978386738273817380739843635252a16371537152719541762184a021a03270a94043a7a67587a3a073807376539143a0726072615275a1a4715471a3714371a27152717031))).map Grid.toRows)
private def box27686_30_gram2147_run0 : Option (Grid 12) := box27686_30_gram2147_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2147_run0_eq : (box27686_30_gram2145_right.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b896756175978386738273817380739843635252a16371537152719541762184a021a03270a94043a7a67587a3a073807376539143a0726072615275a1a4715471a3714371a27152717031)) = box27686_30_gram2147_run0 := by decide +kernel

private def box27686_30_gram2147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2147_run0.bind (run row27686Orientation.signs 11 0x862182a0618086b960a996b896756175978386738273))).map Grid.toRows)
private def box27686_30_gram2147_run32 : Option (Grid 12) := box27686_30_gram2147_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2147_run32_eq : (box27686_30_gram2147_run0.bind (run row27686Orientation.signs 11 0x862182a0618086b960a996b896756175978386738273)) = box27686_30_gram2147_run32 := by decide +kernel

private theorem box27686_30_gram2147_run : box27686_30_gram2145_right.bind (run row27686Orientation.signs 43 0x862182a0618086b960a996b896756175978386738273817380739843635252a16371537152719541762184a021a03270a94043a7a67587a3a073807376539143a0726072615275a1a4715471a3714371a27152717031) = box27686_30_gram2147_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862182a0618086b960a996b896756175978386738273817380739843635252a16371537152719541762184a021a03270a94043a7a67587a3a073807376539143a0726072615275a1a4715471a3714371a27152717031 box27686_30_gram2147_run0_eq (box27686_30_gram2147_run32_eq)

def box27686_30_gram2147 : Tree 12 := .close 43 0x862182a0618086b960a996b896756175978386738273817380739843635252a16371537152719541762184a021a03270a94043a7a67587a3a073807376539143a0726072615275a1a4715471a3714371a27152717031
private theorem box27686_30_gram2147_checked : box27686_30_gram2147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2145_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2147_run (by decide +kernel)

def box27686_30_gram2145 : Tree 12 := .split 25 0x637252a121a076536372a27121a0a271984084a021a0a2715341403121a0849043a787a3a073807375a154a1a471a371a271 1 7 (-46305293228487) box27686_30_gram2146 box27686_30_gram2147
private theorem box27686_30_gram2145_checked : box27686_30_gram2145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2141_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2145_run box27686_30_gram2145_left_eq box27686_30_gram2145_right_eq box27686_30_gram2146_checked box27686_30_gram2147_checked

def box27686_30_gram2141 : Tree 12 := .split 5 0x3270213087a3a0727031 1 10 (102854215098939) box27686_30_gram2142 box27686_30_gram2145
private theorem box27686_30_gram2141_checked : box27686_30_gram2141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2140_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2141_run box27686_30_gram2141_left_eq box27686_30_gram2141_right_eq box27686_30_gram2142_checked box27686_30_gram2145_checked

private def box27686_30_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2140_right.bind (run row27686Orientation.signs 10 0x2130973150314031327087a35371437132717031))).map Grid.toRows)
private def box27686_30_gram2148_run0 : Option (Grid 12) := box27686_30_gram2148_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2148_run0_eq : (box27686_30_gram2140_right.bind (run row27686Orientation.signs 10 0x2130973150314031327087a35371437132717031)) = box27686_30_gram2148_run0 := by decide +kernel

private theorem box27686_30_gram2148_run : box27686_30_gram2140_right.bind (run row27686Orientation.signs 10 0x2130973150314031327087a35371437132717031) = box27686_30_gram2148_run0 :=
  box27686_30_gram2148_run0_eq

private def box27686_30_gram2148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2148_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2148_left : Option (Grid 12) := box27686_30_gram2148_leftRows.map Grid.ofRows
private theorem box27686_30_gram2148_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2148_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2148_left := by decide +kernel

private def box27686_30_gram2148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2148_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2148_right : Option (Grid 12) := box27686_30_gram2148_rightRows.map Grid.ofRows
private theorem box27686_30_gram2148_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2148_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2148_right := by decide +kernel

private def box27686_30_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2148_left.bind (run row27686Orientation.signs 32 0x98b6967586717621984086b996b89675867561759783957185418621762184a082a021a084909840817380737653914390436372615287a185a152a1a27152718541403184a021a043a78173a07380737653637287a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram2149_run0 : Option (Grid 12) := box27686_30_gram2149_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2149_run0_eq : (box27686_30_gram2148_left.bind (run row27686Orientation.signs 32 0x98b6967586717621984086b996b89675867561759783957185418621762184a082a021a084909840817380737653914390436372615287a185a152a1a27152718541403184a021a043a78173a07380737653637287a175a154a1a471a371a271a051)) = box27686_30_gram2149_run0 := by decide +kernel

private def box27686_30_gram2149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2149_run0.bind (run row27686Orientation.signs 17 0x98b6967586717621984086b996b89675867561759783957185418621762184a082a0))).map Grid.toRows)
private def box27686_30_gram2149_run32 : Option (Grid 12) := box27686_30_gram2149_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2149_run32_eq : (box27686_30_gram2149_run0.bind (run row27686Orientation.signs 17 0x98b6967586717621984086b996b89675867561759783957185418621762184a082a0)) = box27686_30_gram2149_run32 := by decide +kernel

private theorem box27686_30_gram2149_run : box27686_30_gram2148_left.bind (run row27686Orientation.signs 49 0x98b6967586717621984086b996b89675867561759783957185418621762184a082a021a084909840817380737653914390436372615287a185a152a1a27152718541403184a021a043a78173a07380737653637287a175a154a1a471a371a271a051) = box27686_30_gram2149_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b6967586717621984086b996b89675867561759783957185418621762184a082a021a084909840817380737653914390436372615287a185a152a1a27152718541403184a021a043a78173a07380737653637287a175a154a1a471a371a271a051 box27686_30_gram2149_run0_eq (box27686_30_gram2149_run32_eq)

def box27686_30_gram2149 : Tree 12 := .close 49 0x98b6967586717621984086b996b89675867561759783957185418621762184a082a021a084909840817380737653914390436372615287a185a152a1a27152718541403184a021a043a78173a07380737653637287a175a154a1a471a371a271a051
private theorem box27686_30_gram2149_checked : box27686_30_gram2149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2148_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2149_run (by decide +kernel)

private def box27686_30_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2148_right.bind (run row27686Orientation.signs 32 0x409898b696758671762184a021a086b996b8967586756175978387a185a195719541862176218490984085737653914390436372615252a15371a2715271403184a082a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram2150_run0 : Option (Grid 12) := box27686_30_gram2150_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2150_run0_eq : (box27686_30_gram2148_right.bind (run row27686Orientation.signs 32 0x409898b696758671762184a021a086b996b8967586756175978387a185a195719541862176218490984085737653914390436372615252a15371a2715271403184a082a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051)) = box27686_30_gram2150_run0 := by decide +kernel

private def box27686_30_gram2150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2150_run0.bind (run row27686Orientation.signs 17 0x409898b696758671762184a021a086b996b8967586756175978387a185a195719541))).map Grid.toRows)
private def box27686_30_gram2150_run32 : Option (Grid 12) := box27686_30_gram2150_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2150_run32_eq : (box27686_30_gram2150_run0.bind (run row27686Orientation.signs 17 0x409898b696758671762184a021a086b996b8967586756175978387a185a195719541)) = box27686_30_gram2150_run32 := by decide +kernel

private theorem box27686_30_gram2150_run : box27686_30_gram2148_right.bind (run row27686Orientation.signs 49 0x409898b696758671762184a021a086b996b8967586756175978387a185a195719541862176218490984085737653914390436372615252a15371a2715271403184a082a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051) = box27686_30_gram2150_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409898b696758671762184a021a086b996b8967586756175978387a185a195719541862176218490984085737653914390436372615252a15371a2715271403184a082a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051 box27686_30_gram2150_run0_eq (box27686_30_gram2150_run32_eq)

def box27686_30_gram2150 : Tree 12 := .close 49 0x409898b696758671762184a021a086b996b8967586756175978387a185a195719541862176218490984085737653914390436372615252a15371a2715271403184a082a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051
private theorem box27686_30_gram2150_checked : box27686_30_gram2150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2148_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2150_run (by decide +kernel)

def box27686_30_gram2148 : Tree 12 := .split 10 0x2130973150314031327087a35371437132717031 1 10 (102854215098939) box27686_30_gram2149 box27686_30_gram2150
private theorem box27686_30_gram2148_checked : box27686_30_gram2148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2140_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2148_run box27686_30_gram2148_left_eq box27686_30_gram2148_right_eq box27686_30_gram2149_checked box27686_30_gram2150_checked

def box27686_30_gram2140 : Tree 12 := .split 5 0xa273504375a1a3713271 3 7 (109795548201526) box27686_30_gram2141 box27686_30_gram2148
private theorem box27686_30_gram2140_checked : box27686_30_gram2140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2139_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2140_run box27686_30_gram2140_left_eq box27686_30_gram2140_right_eq box27686_30_gram2141_checked box27686_30_gram2148_checked

private def box27686_30_gram2151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2139_right.bind (run row27686Orientation.signs 3 0x507375a17031))).map Grid.toRows)
private def box27686_30_gram2151_run0 : Option (Grid 12) := box27686_30_gram2151_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2151_run0_eq : (box27686_30_gram2139_right.bind (run row27686Orientation.signs 3 0x507375a17031)) = box27686_30_gram2151_run0 := by decide +kernel

private theorem box27686_30_gram2151_run : box27686_30_gram2139_right.bind (run row27686Orientation.signs 3 0x507375a17031) = box27686_30_gram2151_run0 :=
  box27686_30_gram2151_run0_eq

private def box27686_30_gram2151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2151_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2151_left : Option (Grid 12) := box27686_30_gram2151_leftRows.map Grid.ofRows
private theorem box27686_30_gram2151_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2151_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2151_left := by decide +kernel

private def box27686_30_gram2151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2151_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2151_right : Option (Grid 12) := box27686_30_gram2151_rightRows.map Grid.ofRows
private theorem box27686_30_gram2151_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2151_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2151_right := by decide +kernel

private def box27686_30_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2151_left.bind (run row27686Orientation.signs 7 0x327032a7a273a371537170313270))).map Grid.toRows)
private def box27686_30_gram2152_run0 : Option (Grid 12) := box27686_30_gram2152_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2152_run0_eq : (box27686_30_gram2151_left.bind (run row27686Orientation.signs 7 0x327032a7a273a371537170313270)) = box27686_30_gram2152_run0 := by decide +kernel

private theorem box27686_30_gram2152_run : box27686_30_gram2151_left.bind (run row27686Orientation.signs 7 0x327032a7a273a371537170313270) = box27686_30_gram2152_run0 :=
  box27686_30_gram2152_run0_eq

private def box27686_30_gram2152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2152_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2152_left : Option (Grid 12) := box27686_30_gram2152_leftRows.map Grid.ofRows
private theorem box27686_30_gram2152_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2152_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2152_left := by decide +kernel

private def box27686_30_gram2152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2152_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2152_right : Option (Grid 12) := box27686_30_gram2152_rightRows.map Grid.ofRows
private theorem box27686_30_gram2152_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2152_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2152_right := by decide +kernel

private def box27686_30_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2152_left.bind (run row27686Orientation.signs 21 0x637276536372765363727653637276535031983052738073914363725371405143a787a375a154a1a471))).map Grid.toRows)
private def box27686_30_gram2153_run0 : Option (Grid 12) := box27686_30_gram2153_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2153_run0_eq : (box27686_30_gram2152_left.bind (run row27686Orientation.signs 21 0x637276536372765363727653637276535031983052738073914363725371405143a787a375a154a1a471)) = box27686_30_gram2153_run0 := by decide +kernel

private theorem box27686_30_gram2153_run : box27686_30_gram2152_left.bind (run row27686Orientation.signs 21 0x637276536372765363727653637276535031983052738073914363725371405143a787a375a154a1a471) = box27686_30_gram2153_run0 :=
  box27686_30_gram2153_run0_eq

private def box27686_30_gram2153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2153_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2153_left : Option (Grid 12) := box27686_30_gram2153_leftRows.map Grid.ofRows
private theorem box27686_30_gram2153_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2153_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2153_left := by decide +kernel

private def box27686_30_gram2153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2153_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2153_right : Option (Grid 12) := box27686_30_gram2153_rightRows.map Grid.ofRows
private theorem box27686_30_gram2153_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2153_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2153_right := by decide +kernel

private def box27686_30_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2153_left.bind (run row27686Orientation.signs 32 0x826182a021a086b996b8967586756175978386738573817380739843637153714371a2719541762184a021a0213043a761a5a67587a3a0738073a653a072635287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_30_gram2154_run0 : Option (Grid 12) := box27686_30_gram2154_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2154_run0_eq : (box27686_30_gram2153_left.bind (run row27686Orientation.signs 32 0x826182a021a086b996b8967586756175978386738573817380739843637153714371a2719541762184a021a0213043a761a5a67587a3a0738073a653a072635287a175a1a4715471a37153717031)) = box27686_30_gram2154_run0 := by decide +kernel

private def box27686_30_gram2154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2154_run0.bind (run row27686Orientation.signs 7 0x826182a021a086b996b896758675))).map Grid.toRows)
private def box27686_30_gram2154_run32 : Option (Grid 12) := box27686_30_gram2154_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2154_run32_eq : (box27686_30_gram2154_run0.bind (run row27686Orientation.signs 7 0x826182a021a086b996b896758675)) = box27686_30_gram2154_run32 := by decide +kernel

private theorem box27686_30_gram2154_run : box27686_30_gram2153_left.bind (run row27686Orientation.signs 39 0x826182a021a086b996b8967586756175978386738573817380739843637153714371a2719541762184a021a0213043a761a5a67587a3a0738073a653a072635287a175a1a4715471a37153717031) = box27686_30_gram2154_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826182a021a086b996b8967586756175978386738573817380739843637153714371a2719541762184a021a0213043a761a5a67587a3a0738073a653a072635287a175a1a4715471a37153717031 box27686_30_gram2154_run0_eq (box27686_30_gram2154_run32_eq)

def box27686_30_gram2154 : Tree 12 := .close 39 0x826182a021a086b996b8967586756175978386738573817380739843637153714371a2719541762184a021a0213043a761a5a67587a3a0738073a653a072635287a175a1a4715471a37153717031
private theorem box27686_30_gram2154_checked : box27686_30_gram2154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2153_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2154_run (by decide +kernel)

private def box27686_30_gram2155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2153_right.bind (run row27686Orientation.signs 32 0x409898b696759783904386714051762184a021a086b996b821a796758675617598a38673857381738073763250a1a9719571547163715371a271405197419731439063703270a940213084a732a761756075a97487a3a073765391439043a072607275a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram2155_run0 : Option (Grid 12) := box27686_30_gram2155_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2155_run0_eq : (box27686_30_gram2153_right.bind (run row27686Orientation.signs 32 0x409898b696759783904386714051762184a021a086b996b821a796758675617598a38673857381738073763250a1a9719571547163715371a271405197419731439063703270a940213084a732a761756075a97487a3a073765391439043a072607275a1a371537143717031)) = box27686_30_gram2155_run0 := by decide +kernel

private def box27686_30_gram2155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2155_run0.bind (run row27686Orientation.signs 22 0x409898b696759783904386714051762184a021a086b996b821a796758675617598a386738573817380737632))).map Grid.toRows)
private def box27686_30_gram2155_run32 : Option (Grid 12) := box27686_30_gram2155_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2155_run32_eq : (box27686_30_gram2155_run0.bind (run row27686Orientation.signs 22 0x409898b696759783904386714051762184a021a086b996b821a796758675617598a386738573817380737632)) = box27686_30_gram2155_run32 := by decide +kernel

private theorem box27686_30_gram2155_run : box27686_30_gram2153_right.bind (run row27686Orientation.signs 54 0x409898b696759783904386714051762184a021a086b996b821a796758675617598a38673857381738073763250a1a9719571547163715371a271405197419731439063703270a940213084a732a761756075a97487a3a073765391439043a072607275a1a371537143717031) = box27686_30_gram2155_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409898b696759783904386714051762184a021a086b996b821a796758675617598a38673857381738073763250a1a9719571547163715371a271405197419731439063703270a940213084a732a761756075a97487a3a073765391439043a072607275a1a371537143717031 box27686_30_gram2155_run0_eq (box27686_30_gram2155_run32_eq)

def box27686_30_gram2155 : Tree 12 := .close 54 0x409898b696759783904386714051762184a021a086b996b821a796758675617598a38673857381738073763250a1a9719571547163715371a271405197419731439063703270a940213084a732a761756075a97487a3a073765391439043a072607275a1a371537143717031
private theorem box27686_30_gram2155_checked : box27686_30_gram2155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2153_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2155_run (by decide +kernel)

def box27686_30_gram2153 : Tree 12 := .split 21 0x637276536372765363727653637276535031983052738073914363725371405143a787a375a154a1a471 1 7 (-35352679045231) box27686_30_gram2154 box27686_30_gram2155
private theorem box27686_30_gram2153_checked : box27686_30_gram2153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2152_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2153_run box27686_30_gram2153_left_eq box27686_30_gram2153_right_eq box27686_30_gram2154_checked box27686_30_gram2155_checked

private def box27686_30_gram2156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2152_right.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b898b696756175975386719541762161759143762161a5a653765363529740983052738073637252a15371213043a732a787a37653637275a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2156_run0 : Option (Grid 12) := box27686_30_gram2156_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2156_run0_eq : (box27686_30_gram2152_right.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b898b696756175975386719541762161759143762161a5a653765363529740983052738073637252a15371213043a732a787a37653637275a154a1a471a371)) = box27686_30_gram2156_run0 := by decide +kernel

private def box27686_30_gram2156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2156_run0.bind (run row27686Orientation.signs 5 0x98b696718671762186b9))).map Grid.toRows)
private def box27686_30_gram2156_run32 : Option (Grid 12) := box27686_30_gram2156_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2156_run32_eq : (box27686_30_gram2156_run0.bind (run row27686Orientation.signs 5 0x98b696718671762186b9)) = box27686_30_gram2156_run32 := by decide +kernel

private theorem box27686_30_gram2156_run : box27686_30_gram2152_right.bind (run row27686Orientation.signs 37 0x98b696718671762186b996b898b696756175975386719541762161759143762161a5a653765363529740983052738073637252a15371213043a732a787a37653637275a154a1a471a371) = box27686_30_gram2156_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696718671762186b996b898b696756175975386719541762161759143762161a5a653765363529740983052738073637252a15371213043a732a787a37653637275a154a1a471a371 box27686_30_gram2156_run0_eq (box27686_30_gram2156_run32_eq)

def box27686_30_gram2156 : Tree 12 := .close 37 0x98b696718671762186b996b898b696756175975386719541762161759143762161a5a653765363529740983052738073637252a15371213043a732a787a37653637275a154a1a471a371
private theorem box27686_30_gram2156_checked : box27686_30_gram2156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2152_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2156_run (by decide +kernel)

def box27686_30_gram2152 : Tree 12 := .split 7 0x327032a7a273a371537170313270 1 10 (102854215098939) box27686_30_gram2153 box27686_30_gram2156
private theorem box27686_30_gram2152_checked : box27686_30_gram2152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2151_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2152_run box27686_30_gram2152_left_eq box27686_30_gram2152_right_eq box27686_30_gram2153_checked box27686_30_gram2156_checked

private def box27686_30_gram2157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2151_right.bind (run row27686Orientation.signs 7 0x21306372327032a7a072a3717031))).map Grid.toRows)
private def box27686_30_gram2157_run0 : Option (Grid 12) := box27686_30_gram2157_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2157_run0_eq : (box27686_30_gram2151_right.bind (run row27686Orientation.signs 7 0x21306372327032a7a072a3717031)) = box27686_30_gram2157_run0 := by decide +kernel

private theorem box27686_30_gram2157_run : box27686_30_gram2151_right.bind (run row27686Orientation.signs 7 0x21306372327032a7a072a3717031) = box27686_30_gram2157_run0 :=
  box27686_30_gram2157_run0_eq

private def box27686_30_gram2157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2157_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2157_left : Option (Grid 12) := box27686_30_gram2157_leftRows.map Grid.ofRows
private theorem box27686_30_gram2157_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2157_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2157_left := by decide +kernel

private def box27686_30_gram2157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2157_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2157_right : Option (Grid 12) := box27686_30_gram2157_rightRows.map Grid.ofRows
private theorem box27686_30_gram2157_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2157_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2157_right := by decide +kernel

private def box27686_30_gram2158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2157_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896756175978386719541762161757621983061a58273a62161a58073765390436372a62176536372615287a152a1a271974121a052737653914363725371a27121a043a7a073765375a154a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2158_run0 : Option (Grid 12) := box27686_30_gram2158_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2158_run0_eq : (box27686_30_gram2157_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896756175978386719541762161757621983061a58273a62161a58073765390436372a62176536372615287a152a1a271974121a052737653914363725371a27121a043a7a073765375a154a1a471a371a271)) = box27686_30_gram2158_run0 := by decide +kernel

private def box27686_30_gram2158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2158_run0.bind (run row27686Orientation.signs 16 0x6082607276816081826186b996b8967561759783867195417621617576219830))).map Grid.toRows)
private def box27686_30_gram2158_run32 : Option (Grid 12) := box27686_30_gram2158_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2158_run32_eq : (box27686_30_gram2158_run0.bind (run row27686Orientation.signs 16 0x6082607276816081826186b996b8967561759783867195417621617576219830)) = box27686_30_gram2158_run32 := by decide +kernel

private theorem box27686_30_gram2158_run : box27686_30_gram2157_left.bind (run row27686Orientation.signs 48 0x6082607276816081826186b996b896756175978386719541762161757621983061a58273a62161a58073765390436372a62176536372615287a152a1a271974121a052737653914363725371a27121a043a7a073765375a154a1a471a371a271) = box27686_30_gram2158_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x6082607276816081826186b996b896756175978386719541762161757621983061a58273a62161a58073765390436372a62176536372615287a152a1a271974121a052737653914363725371a27121a043a7a073765375a154a1a471a371a271 box27686_30_gram2158_run0_eq (box27686_30_gram2158_run32_eq)

def box27686_30_gram2158 : Tree 12 := .close 48 0x6082607276816081826186b996b896756175978386719541762161757621983061a58273a62161a58073765390436372a62176536372615287a152a1a271974121a052737653914363725371a27121a043a7a073765375a154a1a471a371a271
private theorem box27686_30_gram2158_checked : box27686_30_gram2158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2157_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2158_run (by decide +kernel)

private def box27686_30_gram2159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2157_right.bind (run row27686Orientation.signs 22 0x86b996b898b69671867197317621983061757621807376539143615252a153715271213032a787a375a1a371))).map Grid.toRows)
private def box27686_30_gram2159_run0 : Option (Grid 12) := box27686_30_gram2159_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2159_run0_eq : (box27686_30_gram2157_right.bind (run row27686Orientation.signs 22 0x86b996b898b69671867197317621983061757621807376539143615252a153715271213032a787a375a1a371)) = box27686_30_gram2159_run0 := by decide +kernel

private theorem box27686_30_gram2159_run : box27686_30_gram2157_right.bind (run row27686Orientation.signs 22 0x86b996b898b69671867197317621983061757621807376539143615252a153715271213032a787a375a1a371) = box27686_30_gram2159_run0 :=
  box27686_30_gram2159_run0_eq

def box27686_30_gram2159 : Tree 12 := .close 22 0x86b996b898b69671867197317621983061757621807376539143615252a153715271213032a787a375a1a371
private theorem box27686_30_gram2159_checked : box27686_30_gram2159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2157_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2159_run (by decide +kernel)

def box27686_30_gram2157 : Tree 12 := .split 7 0x21306372327032a7a072a3717031 1 10 (102854215098939) box27686_30_gram2158 box27686_30_gram2159
private theorem box27686_30_gram2157_checked : box27686_30_gram2157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2151_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2157_run box27686_30_gram2157_left_eq box27686_30_gram2157_right_eq box27686_30_gram2158_checked box27686_30_gram2159_checked

def box27686_30_gram2151 : Tree 12 := .split 3 0x507375a17031 3 7 (109795548201526) box27686_30_gram2152 box27686_30_gram2157
private theorem box27686_30_gram2151_checked : box27686_30_gram2151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2139_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2151_run box27686_30_gram2151_left_eq box27686_30_gram2151_right_eq box27686_30_gram2152_checked box27686_30_gram2157_checked

def box27686_30_gram2139 : Tree 12 := .split 0 0x0 1 7 (-40828986136859) box27686_30_gram2140 box27686_30_gram2151
theorem box27686_30_gram2139_checked : box27686_30_gram2139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2138_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2139_run box27686_30_gram2139_left_eq box27686_30_gram2139_right_eq box27686_30_gram2140_checked box27686_30_gram2151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
