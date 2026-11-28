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
private def box27686_31_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2177_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram2187_run0 : Option (Grid 12) := box27686_31_gram2187_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2187_run0_eq : (box27686_31_gram2177_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram2187_run0 := by decide +kernel

private theorem box27686_31_gram2187_run : box27686_31_gram2177_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram2187_run0 :=
  box27686_31_gram2187_run0_eq

private def box27686_31_gram2187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2187_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram2187_left : Option (Grid 12) := box27686_31_gram2187_leftRows.map Grid.ofRows
private theorem box27686_31_gram2187_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2187_run0 0 0 3 7 (110109546295297) false = box27686_31_gram2187_left := by decide +kernel

private def box27686_31_gram2187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2187_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram2187_right : Option (Grid 12) := box27686_31_gram2187_rightRows.map Grid.ofRows
private theorem box27686_31_gram2187_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2187_run0 0 0 3 7 (110109546295297) true = box27686_31_gram2187_right := by decide +kernel

private def box27686_31_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2187_left.bind (run row27686Orientation.signs 5 0x32702173607270313270))).map Grid.toRows)
private def box27686_31_gram2188_run0 : Option (Grid 12) := box27686_31_gram2188_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2188_run0_eq : (box27686_31_gram2187_left.bind (run row27686Orientation.signs 5 0x32702173607270313270)) = box27686_31_gram2188_run0 := by decide +kernel

private theorem box27686_31_gram2188_run : box27686_31_gram2187_left.bind (run row27686Orientation.signs 5 0x32702173607270313270) = box27686_31_gram2188_run0 :=
  box27686_31_gram2188_run0_eq

private def box27686_31_gram2188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2188_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2188_left : Option (Grid 12) := box27686_31_gram2188_leftRows.map Grid.ofRows
private theorem box27686_31_gram2188_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2188_run0 0 0 1 10 (92051113150987) false = box27686_31_gram2188_left := by decide +kernel

private def box27686_31_gram2188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2188_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2188_right : Option (Grid 12) := box27686_31_gram2188_rightRows.map Grid.ofRows
private theorem box27686_31_gram2188_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2188_run0 0 0 1 10 (92051113150987) true = box27686_31_gram2188_right := by decide +kernel

private def box27686_31_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2188_left.bind (run row27686Orientation.signs 32 0x765363707653637076536021637061206175765321a0439063709830a27121a0807376539043637287a15371a27121a043a78173a0737653637287a175a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2189_run0 : Option (Grid 12) := box27686_31_gram2189_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2189_run0_eq : (box27686_31_gram2188_left.bind (run row27686Orientation.signs 32 0x765363707653637076536021637061206175765321a0439063709830a27121a0807376539043637287a15371a27121a043a78173a0737653637287a175a1a471a371a271)) = box27686_31_gram2189_run0 := by decide +kernel

private def box27686_31_gram2189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2189_run0.bind (run row27686Orientation.signs 2 0x76536370))).map Grid.toRows)
private def box27686_31_gram2189_run32 : Option (Grid 12) := box27686_31_gram2189_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2189_run32_eq : (box27686_31_gram2189_run0.bind (run row27686Orientation.signs 2 0x76536370)) = box27686_31_gram2189_run32 := by decide +kernel

private theorem box27686_31_gram2189_run : box27686_31_gram2188_left.bind (run row27686Orientation.signs 34 0x765363707653637076536021637061206175765321a0439063709830a27121a0807376539043637287a15371a27121a043a78173a0737653637287a175a1a471a371a271) = box27686_31_gram2189_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x765363707653637076536021637061206175765321a0439063709830a27121a0807376539043637287a15371a27121a043a78173a0737653637287a175a1a471a371a271 box27686_31_gram2189_run0_eq (box27686_31_gram2189_run32_eq)

private def box27686_31_gram2189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2189_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2189_left : Option (Grid 12) := box27686_31_gram2189_leftRows.map Grid.ofRows
private theorem box27686_31_gram2189_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2189_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2189_left := by decide +kernel

private def box27686_31_gram2189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2189_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2189_right : Option (Grid 12) := box27686_31_gram2189_rightRows.map Grid.ofRows
private theorem box27686_31_gram2189_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2189_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2189_right := by decide +kernel

private def box27686_31_gram2190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2189_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a096b843a76175867381736173a073807391436372a072763287a175a154a1a4715471a3716371a271327170316370))).map Grid.toRows)
private def box27686_31_gram2190_run0 : Option (Grid 12) := box27686_31_gram2190_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2190_run0_eq : (box27686_31_gram2189_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a096b843a76175867381736173a073807391436372a072763287a175a154a1a4715471a3716371a271327170316370)) = box27686_31_gram2190_run0 := by decide +kernel

private def box27686_31_gram2190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2190_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978397539843))).map Grid.toRows)
private def box27686_31_gram2190_run32 : Option (Grid 12) := box27686_31_gram2190_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2190_run32_eq : (box27686_31_gram2190_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978397539843)) = box27686_31_gram2190_run32 := by decide +kernel

private theorem box27686_31_gram2190_run : box27686_31_gram2189_left.bind (run row27686Orientation.signs 40 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a096b843a76175867381736173a073807391436372a072763287a175a154a1a4715471a3716371a271327170316370) = box27686_31_gram2190_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a096b843a76175867381736173a073807391436372a072763287a175a154a1a4715471a3716371a271327170316370 box27686_31_gram2190_run0_eq (box27686_31_gram2190_run32_eq)

def box27686_31_gram2190 : Tree 12 := .close 40 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a096b843a76175867381736173a073807391436372a072763287a175a154a1a4715471a3716371a271327170316370
private theorem box27686_31_gram2190_checked : box27686_31_gram2190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2189_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2190_run (by decide +kernel)

private def box27686_31_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2189_right.bind (run row27686Orientation.signs 32 0xa09898b69675a971867195719741762121a096b86175978386736352763252a163715371a271527121a063703270983032a76175607587a3a983a07380735073765391439043a072607275a1a371537143717031))).map Grid.toRows)
private def box27686_31_gram2191_run0 : Option (Grid 12) := box27686_31_gram2191_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2191_run0_eq : (box27686_31_gram2189_right.bind (run row27686Orientation.signs 32 0xa09898b69675a971867195719741762121a096b86175978386736352763252a163715371a271527121a063703270983032a76175607587a3a983a07380735073765391439043a072607275a1a371537143717031)) = box27686_31_gram2191_run0 := by decide +kernel

private def box27686_31_gram2191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2191_run0.bind (run row27686Orientation.signs 10 0xa09898b69675a971867195719741762121a096b8))).map Grid.toRows)
private def box27686_31_gram2191_run32 : Option (Grid 12) := box27686_31_gram2191_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2191_run32_eq : (box27686_31_gram2191_run0.bind (run row27686Orientation.signs 10 0xa09898b69675a971867195719741762121a096b8)) = box27686_31_gram2191_run32 := by decide +kernel

private theorem box27686_31_gram2191_run : box27686_31_gram2189_right.bind (run row27686Orientation.signs 42 0xa09898b69675a971867195719741762121a096b86175978386736352763252a163715371a271527121a063703270983032a76175607587a3a983a07380735073765391439043a072607275a1a371537143717031) = box27686_31_gram2191_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa09898b69675a971867195719741762121a096b86175978386736352763252a163715371a271527121a063703270983032a76175607587a3a983a07380735073765391439043a072607275a1a371537143717031 box27686_31_gram2191_run0_eq (box27686_31_gram2191_run32_eq)

def box27686_31_gram2191 : Tree 12 := .close 42 0xa09898b69675a971867195719741762121a096b86175978386736352763252a163715371a271527121a063703270983032a76175607587a3a983a07380735073765391439043a072607275a1a371537143717031
private theorem box27686_31_gram2191_checked : box27686_31_gram2191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2189_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2191_run (by decide +kernel)

def box27686_31_gram2189 : Tree 12 := .split 34 0x765363707653637076536021637061206175765321a0439063709830a27121a0807376539043637287a15371a27121a043a78173a0737653637287a175a1a471a371a271 1 7 (-35863253350089) box27686_31_gram2190 box27686_31_gram2191
private theorem box27686_31_gram2189_checked : box27686_31_gram2189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2188_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2189_run box27686_31_gram2189_left_eq box27686_31_gram2189_right_eq box27686_31_gram2190_checked box27686_31_gram2191_checked

private def box27686_31_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2188_right.bind (run row27686Orientation.signs 9 0x765363725371983080737653637287a175a1))).map Grid.toRows)
private def box27686_31_gram2192_run0 : Option (Grid 12) := box27686_31_gram2192_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2192_run0_eq : (box27686_31_gram2188_right.bind (run row27686Orientation.signs 9 0x765363725371983080737653637287a175a1)) = box27686_31_gram2192_run0 := by decide +kernel

private theorem box27686_31_gram2192_run : box27686_31_gram2188_right.bind (run row27686Orientation.signs 9 0x765363725371983080737653637287a175a1) = box27686_31_gram2192_run0 :=
  box27686_31_gram2192_run0_eq

private def box27686_31_gram2192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2192_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2192_left : Option (Grid 12) := box27686_31_gram2192_leftRows.map Grid.ofRows
private theorem box27686_31_gram2192_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2192_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2192_left := by decide +kernel

private def box27686_31_gram2192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2192_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2192_right : Option (Grid 12) := box27686_31_gram2192_rightRows.map Grid.ofRows
private theorem box27686_31_gram2192_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2192_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2192_right := by decide +kernel

private def box27686_31_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2192_left.bind (run row27686Orientation.signs 32 0x98b696759753984386719541762184a021a096b861759783867398439143635276325471637153714371a271405184a084906370327043a76175607587a352732173a07380735073765375a1a4715471a371537132717031))).map Grid.toRows)
private def box27686_31_gram2193_run0 : Option (Grid 12) := box27686_31_gram2193_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2193_run0_eq : (box27686_31_gram2192_left.bind (run row27686Orientation.signs 32 0x98b696759753984386719541762184a021a096b861759783867398439143635276325471637153714371a271405184a084906370327043a76175607587a352732173a07380735073765375a1a4715471a371537132717031)) = box27686_31_gram2193_run0 := by decide +kernel

private def box27686_31_gram2193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2193_run0.bind (run row27686Orientation.signs 12 0x98b696759753984386719541762184a021a096b861759783))).map Grid.toRows)
private def box27686_31_gram2193_run32 : Option (Grid 12) := box27686_31_gram2193_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2193_run32_eq : (box27686_31_gram2193_run0.bind (run row27686Orientation.signs 12 0x98b696759753984386719541762184a021a096b861759783)) = box27686_31_gram2193_run32 := by decide +kernel

private theorem box27686_31_gram2193_run : box27686_31_gram2192_left.bind (run row27686Orientation.signs 44 0x98b696759753984386719541762184a021a096b861759783867398439143635276325471637153714371a271405184a084906370327043a76175607587a352732173a07380735073765375a1a4715471a371537132717031) = box27686_31_gram2193_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696759753984386719541762184a021a096b861759783867398439143635276325471637153714371a271405184a084906370327043a76175607587a352732173a07380735073765375a1a4715471a371537132717031 box27686_31_gram2193_run0_eq (box27686_31_gram2193_run32_eq)

def box27686_31_gram2193 : Tree 12 := .close 44 0x98b696759753984386719541762184a021a096b861759783867398439143635276325471637153714371a271405184a084906370327043a76175607587a352732173a07380735073765375a1a4715471a371537132717031
private theorem box27686_31_gram2193_checked : box27686_31_gram2193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2192_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2193_run (by decide +kernel)

private def box27686_31_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2192_right.bind (run row27686Orientation.signs 32 0xa09898b696759783a971867195719741762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327032a76175607587a3a983a073507376536372a072607275a1a37153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2194_run0 : Option (Grid 12) := box27686_31_gram2194_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2194_run0_eq : (box27686_31_gram2192_right.bind (run row27686Orientation.signs 32 0xa09898b696759783a971867195719741762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327032a76175607587a3a983a073507376536372a072607275a1a37153714371a2717031)) = box27686_31_gram2194_run0 := by decide +kernel

private def box27686_31_gram2194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2194_run0.bind (run row27686Orientation.signs 13 0xa09898b696759783a971867195719741762121a0983096b88675))).map Grid.toRows)
private def box27686_31_gram2194_run32 : Option (Grid 12) := box27686_31_gram2194_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2194_run32_eq : (box27686_31_gram2194_run0.bind (run row27686Orientation.signs 13 0xa09898b696759783a971867195719741762121a0983096b88675)) = box27686_31_gram2194_run32 := by decide +kernel

private theorem box27686_31_gram2194_run : box27686_31_gram2192_right.bind (run row27686Orientation.signs 45 0xa09898b696759783a971867195719741762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327032a76175607587a3a983a073507376536372a072607275a1a37153714371a2717031) = box27686_31_gram2194_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa09898b696759783a971867195719741762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327032a76175607587a3a983a073507376536372a072607275a1a37153714371a2717031 box27686_31_gram2194_run0_eq (box27686_31_gram2194_run32_eq)

def box27686_31_gram2194 : Tree 12 := .close 45 0xa09898b696759783a971867195719741762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327032a76175607587a3a983a073507376536372a072607275a1a37153714371a2717031
private theorem box27686_31_gram2194_checked : box27686_31_gram2194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2192_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2194_run (by decide +kernel)

def box27686_31_gram2192 : Tree 12 := .split 9 0x765363725371983080737653637287a175a1 1 7 (-35863253350089) box27686_31_gram2193 box27686_31_gram2194
private theorem box27686_31_gram2192_checked : box27686_31_gram2192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2188_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2192_run box27686_31_gram2192_left_eq box27686_31_gram2192_right_eq box27686_31_gram2193_checked box27686_31_gram2194_checked

def box27686_31_gram2188 : Tree 12 := .split 5 0x32702173607270313270 1 10 (92051113150987) box27686_31_gram2189 box27686_31_gram2192
private theorem box27686_31_gram2188_checked : box27686_31_gram2188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2187_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2188_run box27686_31_gram2188_left_eq box27686_31_gram2188_right_eq box27686_31_gram2189_checked box27686_31_gram2192_checked

private def box27686_31_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2187_right.bind (run row27686Orientation.signs 10 0x765363723270983021308073a072537132717031))).map Grid.toRows)
private def box27686_31_gram2195_run0 : Option (Grid 12) := box27686_31_gram2195_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2195_run0_eq : (box27686_31_gram2187_right.bind (run row27686Orientation.signs 10 0x765363723270983021308073a072537132717031)) = box27686_31_gram2195_run0 := by decide +kernel

private theorem box27686_31_gram2195_run : box27686_31_gram2187_right.bind (run row27686Orientation.signs 10 0x765363723270983021308073a072537132717031) = box27686_31_gram2195_run0 :=
  box27686_31_gram2195_run0_eq

private def box27686_31_gram2195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2195_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2195_left : Option (Grid 12) := box27686_31_gram2195_leftRows.map Grid.ofRows
private theorem box27686_31_gram2195_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2195_run0 0 0 1 10 (92051113150987) false = box27686_31_gram2195_left := by decide +kernel

private def box27686_31_gram2195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2195_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2195_right : Option (Grid 12) := box27686_31_gram2195_rightRows.map Grid.ofRows
private theorem box27686_31_gram2195_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2195_run0 0 0 1 10 (92051113150987) true = box27686_31_gram2195_right := by decide +kernel

private def box27686_31_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2195_left.bind (run row27686Orientation.signs 32 0x615252a1403121a0849043909830b39861759783817380737653637287a1a2715271403121a0983080737653914390436372b7815371a27121a043a7b17587a3a9838173a0737653637287a175a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2196_run0 : Option (Grid 12) := box27686_31_gram2196_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2196_run0_eq : (box27686_31_gram2195_left.bind (run row27686Orientation.signs 32 0x615252a1403121a0849043909830b39861759783817380737653637287a1a2715271403121a0983080737653914390436372b7815371a27121a043a7b17587a3a9838173a0737653637287a175a1a471a371a271)) = box27686_31_gram2196_run0 := by decide +kernel

private def box27686_31_gram2196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2196_run0.bind (run row27686Orientation.signs 10 0x615252a1403121a0849043909830b39861759783))).map Grid.toRows)
private def box27686_31_gram2196_run32 : Option (Grid 12) := box27686_31_gram2196_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2196_run32_eq : (box27686_31_gram2196_run0.bind (run row27686Orientation.signs 10 0x615252a1403121a0849043909830b39861759783)) = box27686_31_gram2196_run32 := by decide +kernel

private theorem box27686_31_gram2196_run : box27686_31_gram2195_left.bind (run row27686Orientation.signs 42 0x615252a1403121a0849043909830b39861759783817380737653637287a1a2715271403121a0983080737653914390436372b7815371a27121a043a7b17587a3a9838173a0737653637287a175a1a471a371a271) = box27686_31_gram2196_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x615252a1403121a0849043909830b39861759783817380737653637287a1a2715271403121a0983080737653914390436372b7815371a27121a043a7b17587a3a9838173a0737653637287a175a1a471a371a271 box27686_31_gram2196_run0_eq (box27686_31_gram2196_run32_eq)

private def box27686_31_gram2196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2196_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2196_left : Option (Grid 12) := box27686_31_gram2196_leftRows.map Grid.ofRows
private theorem box27686_31_gram2196_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2196_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2196_left := by decide +kernel

private def box27686_31_gram2196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2196_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2196_right : Option (Grid 12) := box27686_31_gram2196_rightRows.map Grid.ofRows
private theorem box27686_31_gram2196_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2196_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2196_right := by decide +kernel

private def box27686_31_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2196_left.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175b084b793a9839783b083867382738173a0738073984391439043a0726352763287a175a184a154a1a971a4715471a371637153714371a2715271327197317031))).map Grid.toRows)
private def box27686_31_gram2197_run0 : Option (Grid 12) := box27686_31_gram2197_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2197_run0_eq : (box27686_31_gram2196_left.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175b084b793a9839783b083867382738173a0738073984391439043a0726352763287a175a184a154a1a971a4715471a371637153714371a2715271327197317031)) = box27686_31_gram2197_run0 := by decide +kernel

private def box27686_31_gram2197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2197_run0.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175))).map Grid.toRows)
private def box27686_31_gram2197_run32 : Option (Grid 12) := box27686_31_gram2197_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2197_run32_eq : (box27686_31_gram2197_run0.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175)) = box27686_31_gram2197_run32 := by decide +kernel

private def box27686_31_gram2197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2197_run32.bind (run row27686Orientation.signs 4 0x31b991b8b398b198))).map Grid.toRows)
private def box27686_31_gram2197_run64 : Option (Grid 12) := box27686_31_gram2197_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2197_run64_eq : (box27686_31_gram2197_run32.bind (run row27686Orientation.signs 4 0x31b991b8b398b198)) = box27686_31_gram2197_run64 := by decide +kernel

private theorem box27686_31_gram2197_run : box27686_31_gram2196_left.bind (run row27686Orientation.signs 68 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175b084b793a9839783b083867382738173a0738073984391439043a0726352763287a175a184a154a1a971a4715471a371637153714371a2715271327197317031) = box27686_31_gram2197_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175b084b793a9839783b083867382738173a0738073984391439043a0726352763287a175a184a154a1a971a4715471a371637153714371a2715271327197317031 box27686_31_gram2197_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175 box27686_31_gram2197_run32_eq (box27686_31_gram2197_run64_eq))

def box27686_31_gram2197 : Tree 12 := .close 68 0x31b991b8b398b198b19798b6b17686a5a675967561759783817397539843b79287a185a1b781b2815371954185419731a621762184a092a082a0b1a021a096b8b09843a7b1976175b084b793a9839783b083867382738173a0738073984391439043a0726352763287a175a184a154a1a971a4715471a371637153714371a2715271327197317031
private theorem box27686_31_gram2197_checked : box27686_31_gram2197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2196_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2197_run (by decide +kernel)

private def box27686_31_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2196_right.bind (run row27686Orientation.signs 32 0x31b991b8b398b19798b6b17686a5a67596756175b79285a1b781b281a671957197419731762192a082a021a0a940983096b8b197b175617587a3b793867385738173a0738073914390436372a07275a1a971a471a37163714371a2719741973170317621))).map Grid.toRows)
private def box27686_31_gram2198_run0 : Option (Grid 12) := box27686_31_gram2198_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2198_run0_eq : (box27686_31_gram2196_right.bind (run row27686Orientation.signs 32 0x31b991b8b398b19798b6b17686a5a67596756175b79285a1b781b281a671957197419731762192a082a021a0a940983096b8b197b175617587a3b793867385738173a0738073914390436372a07275a1a971a471a37163714371a2719741973170317621)) = box27686_31_gram2198_run0 := by decide +kernel

private def box27686_31_gram2198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2198_run0.bind (run row27686Orientation.signs 18 0x31b991b8b398b19798b6b17686a5a67596756175b79285a1b781b281a671957197419731))).map Grid.toRows)
private def box27686_31_gram2198_run32 : Option (Grid 12) := box27686_31_gram2198_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2198_run32_eq : (box27686_31_gram2198_run0.bind (run row27686Orientation.signs 18 0x31b991b8b398b19798b6b17686a5a67596756175b79285a1b781b281a671957197419731)) = box27686_31_gram2198_run32 := by decide +kernel

private theorem box27686_31_gram2198_run : box27686_31_gram2196_right.bind (run row27686Orientation.signs 50 0x31b991b8b398b19798b6b17686a5a67596756175b79285a1b781b281a671957197419731762192a082a021a0a940983096b8b197b175617587a3b793867385738173a0738073914390436372a07275a1a971a471a37163714371a2719741973170317621) = box27686_31_gram2198_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x31b991b8b398b19798b6b17686a5a67596756175b79285a1b781b281a671957197419731762192a082a021a0a940983096b8b197b175617587a3b793867385738173a0738073914390436372a07275a1a971a471a37163714371a2719741973170317621 box27686_31_gram2198_run0_eq (box27686_31_gram2198_run32_eq)

def box27686_31_gram2198 : Tree 12 := .close 50 0x31b991b8b398b19798b6b17686a5a67596756175b79285a1b781b281a671957197419731762192a082a021a0a940983096b8b197b175617587a3b793867385738173a0738073914390436372a07275a1a971a471a37163714371a2719741973170317621
private theorem box27686_31_gram2198_checked : box27686_31_gram2198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2196_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2198_run (by decide +kernel)

def box27686_31_gram2196 : Tree 12 := .split 42 0x615252a1403121a0849043909830b39861759783817380737653637287a1a2715271403121a0983080737653914390436372b7815371a27121a043a7b17587a3a9838173a0737653637287a175a1a471a371a271 1 7 (-35863253350089) box27686_31_gram2197 box27686_31_gram2198
private theorem box27686_31_gram2196_checked : box27686_31_gram2196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2195_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2196_run box27686_31_gram2196_left_eq box27686_31_gram2196_right_eq box27686_31_gram2197_checked box27686_31_gram2198_checked

private def box27686_31_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2195_right.bind (run row27686Orientation.signs 32 0x765363727653637243907653637240314390983076536372615252a15271a94121a076536372a27121a0765391439043a27121a063725371a27121a043a78173a07380737653637287a175a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2199_run0 : Option (Grid 12) := box27686_31_gram2199_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2199_run0_eq : (box27686_31_gram2195_right.bind (run row27686Orientation.signs 32 0x765363727653637243907653637240314390983076536372615252a15271a94121a076536372a27121a0765391439043a27121a063725371a27121a043a78173a07380737653637287a175a1a471a371a271)) = box27686_31_gram2199_run0 := by decide +kernel

private def box27686_31_gram2199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2199_run0.bind (run row27686Orientation.signs 9 0x765363727653637243907653637240314390))).map Grid.toRows)
private def box27686_31_gram2199_run32 : Option (Grid 12) := box27686_31_gram2199_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2199_run32_eq : (box27686_31_gram2199_run0.bind (run row27686Orientation.signs 9 0x765363727653637243907653637240314390)) = box27686_31_gram2199_run32 := by decide +kernel

private theorem box27686_31_gram2199_run : box27686_31_gram2195_right.bind (run row27686Orientation.signs 41 0x765363727653637243907653637240314390983076536372615252a15271a94121a076536372a27121a0765391439043a27121a063725371a27121a043a78173a07380737653637287a175a1a471a371a271) = box27686_31_gram2199_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x765363727653637243907653637240314390983076536372615252a15271a94121a076536372a27121a0765391439043a27121a063725371a27121a043a78173a07380737653637287a175a1a471a371a271 box27686_31_gram2199_run0_eq (box27686_31_gram2199_run32_eq)

private def box27686_31_gram2199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2199_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2199_left : Option (Grid 12) := box27686_31_gram2199_leftRows.map Grid.ofRows
private theorem box27686_31_gram2199_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2199_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2199_left := by decide +kernel

private def box27686_31_gram2199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2199_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2199_right : Option (Grid 12) := box27686_31_gram2199_rightRows.map Grid.ofRows
private theorem box27686_31_gram2199_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2199_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2199_right := by decide +kernel

private def box27686_31_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2199_left.bind (run row27686Orientation.signs 32 0x409898b686a5a67596759843904385a1974195414031a621762184a021a0849096b843a7617598a3867385738173a0738073635287a175a154a1a971a4715471a3716371a27152713271973170317621))).map Grid.toRows)
private def box27686_31_gram2200_run0 : Option (Grid 12) := box27686_31_gram2200_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2200_run0_eq : (box27686_31_gram2199_left.bind (run row27686Orientation.signs 32 0x409898b686a5a67596759843904385a1974195414031a621762184a021a0849096b843a7617598a3867385738173a0738073635287a175a154a1a971a4715471a3716371a27152713271973170317621)) = box27686_31_gram2200_run0 := by decide +kernel

private def box27686_31_gram2200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2200_run0.bind (run row27686Orientation.signs 8 0x409898b686a5a67596759843904385a1))).map Grid.toRows)
private def box27686_31_gram2200_run32 : Option (Grid 12) := box27686_31_gram2200_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2200_run32_eq : (box27686_31_gram2200_run0.bind (run row27686Orientation.signs 8 0x409898b686a5a67596759843904385a1)) = box27686_31_gram2200_run32 := by decide +kernel

private theorem box27686_31_gram2200_run : box27686_31_gram2199_left.bind (run row27686Orientation.signs 40 0x409898b686a5a67596759843904385a1974195414031a621762184a021a0849096b843a7617598a3867385738173a0738073635287a175a154a1a971a4715471a3716371a27152713271973170317621) = box27686_31_gram2200_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b686a5a67596759843904385a1974195414031a621762184a021a0849096b843a7617598a3867385738173a0738073635287a175a154a1a971a4715471a3716371a27152713271973170317621 box27686_31_gram2200_run0_eq (box27686_31_gram2200_run32_eq)

def box27686_31_gram2200 : Tree 12 := .close 40 0x409898b686a5a67596759843904385a1974195414031a621762184a021a0849096b843a7617598a3867385738173a0738073635287a175a154a1a971a4715471a3716371a27152713271973170317621
private theorem box27686_31_gram2200_checked : box27686_31_gram2200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2199_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2200_run (by decide +kernel)

private def box27686_31_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2199_right.bind (run row27686Orientation.signs 32 0xa09898b696758073a9718671957197419731762198a021a0a94096b88675617598a387a386738573a07391439043a07287a175a1a971a471a371637153714371a271973170317621))).map Grid.toRows)
private def box27686_31_gram2201_run0 : Option (Grid 12) := box27686_31_gram2201_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2201_run0_eq : (box27686_31_gram2199_right.bind (run row27686Orientation.signs 32 0xa09898b696758073a9718671957197419731762198a021a0a94096b88675617598a387a386738573a07391439043a07287a175a1a971a471a371637153714371a271973170317621)) = box27686_31_gram2201_run0 := by decide +kernel

private def box27686_31_gram2201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2201_run0.bind (run row27686Orientation.signs 4 0xa09898b696758073))).map Grid.toRows)
private def box27686_31_gram2201_run32 : Option (Grid 12) := box27686_31_gram2201_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2201_run32_eq : (box27686_31_gram2201_run0.bind (run row27686Orientation.signs 4 0xa09898b696758073)) = box27686_31_gram2201_run32 := by decide +kernel

private theorem box27686_31_gram2201_run : box27686_31_gram2199_right.bind (run row27686Orientation.signs 36 0xa09898b696758073a9718671957197419731762198a021a0a94096b88675617598a387a386738573a07391439043a07287a175a1a971a471a371637153714371a271973170317621) = box27686_31_gram2201_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa09898b696758073a9718671957197419731762198a021a0a94096b88675617598a387a386738573a07391439043a07287a175a1a971a471a371637153714371a271973170317621 box27686_31_gram2201_run0_eq (box27686_31_gram2201_run32_eq)

def box27686_31_gram2201 : Tree 12 := .close 36 0xa09898b696758073a9718671957197419731762198a021a0a94096b88675617598a387a386738573a07391439043a07287a175a1a971a471a371637153714371a271973170317621
private theorem box27686_31_gram2201_checked : box27686_31_gram2201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2199_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2201_run (by decide +kernel)

def box27686_31_gram2199 : Tree 12 := .split 41 0x765363727653637243907653637240314390983076536372615252a15271a94121a076536372a27121a0765391439043a27121a063725371a27121a043a78173a07380737653637287a175a1a471a371a271 1 7 (-35863253350089) box27686_31_gram2200 box27686_31_gram2201
private theorem box27686_31_gram2199_checked : box27686_31_gram2199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2195_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2199_run box27686_31_gram2199_left_eq box27686_31_gram2199_right_eq box27686_31_gram2200_checked box27686_31_gram2201_checked

def box27686_31_gram2195 : Tree 12 := .split 10 0x765363723270983021308073a072537132717031 1 10 (92051113150987) box27686_31_gram2196 box27686_31_gram2199
private theorem box27686_31_gram2195_checked : box27686_31_gram2195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2187_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2195_run box27686_31_gram2195_left_eq box27686_31_gram2195_right_eq box27686_31_gram2196_checked box27686_31_gram2199_checked

def box27686_31_gram2187 : Tree 12 := .split 1 0x75a1 3 7 (110109546295297) box27686_31_gram2188 box27686_31_gram2195
theorem box27686_31_gram2187_checked : box27686_31_gram2187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2177_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2187_run box27686_31_gram2187_left_eq box27686_31_gram2187_right_eq box27686_31_gram2188_checked box27686_31_gram2195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
