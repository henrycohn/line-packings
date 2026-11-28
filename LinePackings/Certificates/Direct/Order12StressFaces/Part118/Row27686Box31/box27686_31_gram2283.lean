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
private theorem box27686_31_gram2283_run : box27686_31_gram2282_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2282_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2282_left

private def box27686_31_gram2283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2282_left 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2283_left : Option (Grid 12) := box27686_31_gram2283_leftRows.map Grid.ofRows
private theorem box27686_31_gram2283_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2282_left 0 0 1 7 (-41300402572187) false = box27686_31_gram2283_left := by decide +kernel

private def box27686_31_gram2283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2282_left 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2283_right : Option (Grid 12) := box27686_31_gram2283_rightRows.map Grid.ofRows
private theorem box27686_31_gram2283_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2282_left 0 0 1 7 (-41300402572187) true = box27686_31_gram2283_right := by decide +kernel

private def box27686_31_gram2284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2283_left.bind (run row27686Orientation.signs 5 0xa273504375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2284_run0 : Option (Grid 12) := box27686_31_gram2284_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2284_run0_eq : (box27686_31_gram2283_left.bind (run row27686Orientation.signs 5 0xa273504375a1a471a371)) = box27686_31_gram2284_run0 := by decide +kernel

private theorem box27686_31_gram2284_run : box27686_31_gram2283_left.bind (run row27686Orientation.signs 5 0xa273504375a1a471a371) = box27686_31_gram2284_run0 :=
  box27686_31_gram2284_run0_eq

private def box27686_31_gram2284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2284_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram2284_left : Option (Grid 12) := box27686_31_gram2284_leftRows.map Grid.ofRows
private theorem box27686_31_gram2284_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2284_run0 0 0 3 7 (110109546295297) false = box27686_31_gram2284_left := by decide +kernel

private def box27686_31_gram2284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2284_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram2284_right : Option (Grid 12) := box27686_31_gram2284_rightRows.map Grid.ofRows
private theorem box27686_31_gram2284_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2284_run0 0 0 3 7 (110109546295297) true = box27686_31_gram2284_right := by decide +kernel

private def box27686_31_gram2285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2284_left.bind (run row27686Orientation.signs 6 0x21305031327087a353717031))).map Grid.toRows)
private def box27686_31_gram2285_run0 : Option (Grid 12) := box27686_31_gram2285_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2285_run0_eq : (box27686_31_gram2284_left.bind (run row27686Orientation.signs 6 0x21305031327087a353717031)) = box27686_31_gram2285_run0 := by decide +kernel

private theorem box27686_31_gram2285_run : box27686_31_gram2284_left.bind (run row27686Orientation.signs 6 0x21305031327087a353717031) = box27686_31_gram2285_run0 :=
  box27686_31_gram2285_run0_eq

private def box27686_31_gram2285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2285_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2285_left : Option (Grid 12) := box27686_31_gram2285_leftRows.map Grid.ofRows
private theorem box27686_31_gram2285_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2285_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2285_left := by decide +kernel

private def box27686_31_gram2285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2285_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2285_right : Option (Grid 12) := box27686_31_gram2285_rightRows.map Grid.ofRows
private theorem box27686_31_gram2285_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2285_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2285_right := by decide +kernel

private def box27686_31_gram2286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2285_left.bind (run row27686Orientation.signs 32 0x52a121a076536372a27121a098407653637287a1a27121a081737653637287a1a27121a08173a27121a0a271403184a021a0849043a7a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram2286_run0 : Option (Grid 12) := box27686_31_gram2286_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2286_run0_eq : (box27686_31_gram2285_left.bind (run row27686Orientation.signs 32 0x52a121a076536372a27121a098407653637287a1a27121a081737653637287a1a27121a08173a27121a0a271403184a021a0849043a7a073807387a175a1a471a371a271a051)) = box27686_31_gram2286_run0 := by decide +kernel

private def box27686_31_gram2286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2286_run0.bind (run row27686Orientation.signs 3 0x52a121a07653))).map Grid.toRows)
private def box27686_31_gram2286_run32 : Option (Grid 12) := box27686_31_gram2286_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2286_run32_eq : (box27686_31_gram2286_run0.bind (run row27686Orientation.signs 3 0x52a121a07653)) = box27686_31_gram2286_run32 := by decide +kernel

private theorem box27686_31_gram2286_run : box27686_31_gram2285_left.bind (run row27686Orientation.signs 35 0x52a121a076536372a27121a098407653637287a1a27121a081737653637287a1a27121a08173a27121a0a271403184a021a0849043a7a073807387a175a1a471a371a271a051) = box27686_31_gram2286_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52a121a076536372a27121a098407653637287a1a27121a081737653637287a1a27121a08173a27121a0a271403184a021a0849043a7a073807387a175a1a471a371a271a051 box27686_31_gram2286_run0_eq (box27686_31_gram2286_run32_eq)

private def box27686_31_gram2286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2286_run32 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2286_left : Option (Grid 12) := box27686_31_gram2286_leftRows.map Grid.ofRows
private theorem box27686_31_gram2286_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2286_run32 0 0 1 7 (-46737551794285) false = box27686_31_gram2286_left := by decide +kernel

private def box27686_31_gram2286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2286_run32 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2286_right : Option (Grid 12) := box27686_31_gram2286_rightRows.map Grid.ofRows
private theorem box27686_31_gram2286_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2286_run32 0 0 1 7 (-46737551794285) true = box27686_31_gram2286_right := by decide +kernel

private def box27686_31_gram2287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2286_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637585739753984385a19571537195418541762184a021a096b843a761a5a675617587a397838673a07380739843914363526152763287a175a184a154a1a471a37163714371a271527132717031))).map Grid.toRows)
private def box27686_31_gram2287_run0 : Option (Grid 12) := box27686_31_gram2287_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2287_run0_eq : (box27686_31_gram2286_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637585739753984385a19571537195418541762184a021a096b843a761a5a675617587a397838673a07380739843914363526152763287a175a184a154a1a471a37163714371a271527132717031)) = box27686_31_gram2287_run0 := by decide +kernel

private def box27686_31_gram2287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2287_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696758675637585739753984385a195715371))).map Grid.toRows)
private def box27686_31_gram2287_run32 : Option (Grid 12) := box27686_31_gram2287_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2287_run32_eq : (box27686_31_gram2287_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696758675637585739753984385a195715371)) = box27686_31_gram2287_run32 := by decide +kernel

private theorem box27686_31_gram2287_run : box27686_31_gram2286_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b696758675637585739753984385a19571537195418541762184a021a096b843a761a5a675617587a397838673a07380739843914363526152763287a175a184a154a1a471a37163714371a271527132717031) = box27686_31_gram2287_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b696758675637585739753984385a19571537195418541762184a021a096b843a761a5a675617587a397838673a07380739843914363526152763287a175a184a154a1a471a37163714371a271527132717031 box27686_31_gram2287_run0_eq (box27686_31_gram2287_run32_eq)

def box27686_31_gram2287 : Tree 12 := .close 45 0x63b996b8b39898b696758675637585739753984385a19571537195418541762184a021a096b843a761a5a675617587a397838673a07380739843914363526152763287a175a184a154a1a471a37163714371a271527132717031
private theorem box27686_31_gram2287_checked : box27686_31_gram2287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2286_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2287_run (by decide +kernel)

private def box27686_31_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2286_right.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b896756175978386738273807397539843635252a16371537152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031))).map Grid.toRows)
private def box27686_31_gram2288_run0 : Option (Grid 12) := box27686_31_gram2288_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2288_run0_eq : (box27686_31_gram2286_right.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b896756175978386738273807397539843635252a16371537152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031)) = box27686_31_gram2288_run0 := by decide +kernel

private def box27686_31_gram2288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2288_run0.bind (run row27686Orientation.signs 14 0x862182a0618086b960a996b896756175978386738273807397539843))).map Grid.toRows)
private def box27686_31_gram2288_run32 : Option (Grid 12) := box27686_31_gram2288_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2288_run32_eq : (box27686_31_gram2288_run0.bind (run row27686Orientation.signs 14 0x862182a0618086b960a996b896756175978386738273807397539843)) = box27686_31_gram2288_run32 := by decide +kernel

private theorem box27686_31_gram2288_run : box27686_31_gram2286_right.bind (run row27686Orientation.signs 46 0x862182a0618086b960a996b896756175978386738273807397539843635252a16371537152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031) = box27686_31_gram2288_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a0618086b960a996b896756175978386738273807397539843635252a16371537152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031 box27686_31_gram2288_run0_eq (box27686_31_gram2288_run32_eq)

def box27686_31_gram2288 : Tree 12 := .close 46 0x862182a0618086b960a996b896756175978386738273807397539843635252a16371537152719541762184a021a03270a94043a761a5a67587a3a983a073807391439043a0726072615275a154a1a4715471a3714371a27152717031
private theorem box27686_31_gram2288_checked : box27686_31_gram2288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2286_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2288_run (by decide +kernel)

def box27686_31_gram2286 : Tree 12 := .split 35 0x52a121a076536372a27121a098407653637287a1a27121a081737653637287a1a27121a08173a27121a0a271403184a021a0849043a7a073807387a175a1a471a371a271a051 1 7 (-46737551794285) box27686_31_gram2287 box27686_31_gram2288
private theorem box27686_31_gram2286_checked : box27686_31_gram2286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2285_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2286_run box27686_31_gram2286_left_eq box27686_31_gram2286_right_eq box27686_31_gram2287_checked box27686_31_gram2288_checked

private def box27686_31_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2285_right.bind (run row27686Orientation.signs 24 0x637252a121a07653a27121a06372a27121a09840403184a0849043a7a07380737653637287a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram2289_run0 : Option (Grid 12) := box27686_31_gram2289_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2289_run0_eq : (box27686_31_gram2285_right.bind (run row27686Orientation.signs 24 0x637252a121a07653a27121a06372a27121a09840403184a0849043a7a07380737653637287a175a1a471a371a271a051)) = box27686_31_gram2289_run0 := by decide +kernel

private theorem box27686_31_gram2289_run : box27686_31_gram2285_right.bind (run row27686Orientation.signs 24 0x637252a121a07653a27121a06372a27121a09840403184a0849043a7a07380737653637287a175a1a471a371a271a051) = box27686_31_gram2289_run0 :=
  box27686_31_gram2289_run0_eq

private def box27686_31_gram2289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2289_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2289_left : Option (Grid 12) := box27686_31_gram2289_leftRows.map Grid.ofRows
private theorem box27686_31_gram2289_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2289_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2289_left := by decide +kernel

private def box27686_31_gram2289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2289_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2289_right : Option (Grid 12) := box27686_31_gram2289_rightRows.map Grid.ofRows
private theorem box27686_31_gram2289_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2289_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2289_right := by decide +kernel

private def box27686_31_gram2290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2289_left.bind (run row27686Orientation.signs 32 0x762176806180213086b960a996b896758675617597838673857381738073984397419541762184a021a03270a94043a761a5a67587a3a983a0738073a6539143a0726072635287a175a154a1a471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_31_gram2290_run0 : Option (Grid 12) := box27686_31_gram2290_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2290_run0_eq : (box27686_31_gram2289_left.bind (run row27686Orientation.signs 32 0x762176806180213086b960a996b896758675617597838673857381738073984397419541762184a021a03270a94043a761a5a67587a3a983a0738073a6539143a0726072635287a175a154a1a471a371637153714371a271527132717031)) = box27686_31_gram2290_run0 := by decide +kernel

private def box27686_31_gram2290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2290_run0.bind (run row27686Orientation.signs 15 0x762176806180213086b960a996b896758675617597838673857381738073))).map Grid.toRows)
private def box27686_31_gram2290_run32 : Option (Grid 12) := box27686_31_gram2290_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2290_run32_eq : (box27686_31_gram2290_run0.bind (run row27686Orientation.signs 15 0x762176806180213086b960a996b896758675617597838673857381738073)) = box27686_31_gram2290_run32 := by decide +kernel

private theorem box27686_31_gram2290_run : box27686_31_gram2289_left.bind (run row27686Orientation.signs 47 0x762176806180213086b960a996b896758675617597838673857381738073984397419541762184a021a03270a94043a761a5a67587a3a983a0738073a6539143a0726072635287a175a154a1a471a371637153714371a271527132717031) = box27686_31_gram2290_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x762176806180213086b960a996b896758675617597838673857381738073984397419541762184a021a03270a94043a761a5a67587a3a983a0738073a6539143a0726072635287a175a154a1a471a371637153714371a271527132717031 box27686_31_gram2290_run0_eq (box27686_31_gram2290_run32_eq)

def box27686_31_gram2290 : Tree 12 := .close 47 0x762176806180213086b960a996b896758675617597838673857381738073984397419541762184a021a03270a94043a761a5a67587a3a983a0738073a6539143a0726072635287a175a154a1a471a371637153714371a271527132717031
private theorem box27686_31_gram2290_checked : box27686_31_gram2290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2289_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2290_run (by decide +kernel)

private def box27686_31_gram2291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2289_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783867382739843635252719541762184a021a0327043a732a787a3a07376539143a072615275a154a1a471a37163714371a27152717031))).map Grid.toRows)
private def box27686_31_gram2291_run0 : Option (Grid 12) := box27686_31_gram2291_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2291_run0_eq : (box27686_31_gram2289_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783867382739843635252719541762184a021a0327043a732a787a3a07376539143a072615275a154a1a471a37163714371a27152717031)) = box27686_31_gram2291_run0 := by decide +kernel

private def box27686_31_gram2291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2291_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_31_gram2291_run32 : Option (Grid 12) := box27686_31_gram2291_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2291_run32_eq : (box27686_31_gram2291_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_31_gram2291_run32 := by decide +kernel

private theorem box27686_31_gram2291_run : box27686_31_gram2289_right.bind (run row27686Orientation.signs 33 0x826186b996b8967561759783867382739843635252719541762184a021a0327043a732a787a3a07376539143a072615275a154a1a471a37163714371a27152717031) = box27686_31_gram2291_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x826186b996b8967561759783867382739843635252719541762184a021a0327043a732a787a3a07376539143a072615275a154a1a471a37163714371a27152717031 box27686_31_gram2291_run0_eq (box27686_31_gram2291_run32_eq)

def box27686_31_gram2291 : Tree 12 := .close 33 0x826186b996b8967561759783867382739843635252719541762184a021a0327043a732a787a3a07376539143a072615275a154a1a471a37163714371a27152717031
private theorem box27686_31_gram2291_checked : box27686_31_gram2291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2289_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2291_run (by decide +kernel)

def box27686_31_gram2289 : Tree 12 := .split 24 0x637252a121a07653a27121a06372a27121a09840403184a0849043a7a07380737653637287a175a1a471a371a271a051 1 7 (-46737551794285) box27686_31_gram2290 box27686_31_gram2291
private theorem box27686_31_gram2289_checked : box27686_31_gram2289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2285_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2289_run box27686_31_gram2289_left_eq box27686_31_gram2289_right_eq box27686_31_gram2290_checked box27686_31_gram2291_checked

def box27686_31_gram2285 : Tree 12 := .split 6 0x21305031327087a353717031 1 10 (103255660246078) box27686_31_gram2286 box27686_31_gram2289
private theorem box27686_31_gram2285_checked : box27686_31_gram2285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2284_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2285_run box27686_31_gram2285_left_eq box27686_31_gram2285_right_eq box27686_31_gram2286_checked box27686_31_gram2289_checked

private def box27686_31_gram2292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2284_right.bind (run row27686Orientation.signs 15 0x2130914390435031403184a0327043a787a3a07380735371437132717031))).map Grid.toRows)
private def box27686_31_gram2292_run0 : Option (Grid 12) := box27686_31_gram2292_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2292_run0_eq : (box27686_31_gram2284_right.bind (run row27686Orientation.signs 15 0x2130914390435031403184a0327043a787a3a07380735371437132717031)) = box27686_31_gram2292_run0 := by decide +kernel

private theorem box27686_31_gram2292_run : box27686_31_gram2284_right.bind (run row27686Orientation.signs 15 0x2130914390435031403184a0327043a787a3a07380735371437132717031) = box27686_31_gram2292_run0 :=
  box27686_31_gram2292_run0_eq

private def box27686_31_gram2292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2292_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2292_left : Option (Grid 12) := box27686_31_gram2292_leftRows.map Grid.ofRows
private theorem box27686_31_gram2292_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2292_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2292_left := by decide +kernel

private def box27686_31_gram2292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2292_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2292_right : Option (Grid 12) := box27686_31_gram2292_rightRows.map Grid.ofRows
private theorem box27686_31_gram2292_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2292_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2292_right := by decide +kernel

private def box27686_31_gram2293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2292_left.bind (run row27686Orientation.signs 32 0x98b69675867195717621984086b996b8967586756175978387a185a18621762184a082a021a08490984081738073975376536372615287a152a15371a27152719541854184a021a08173a07380737653637287a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram2293_run0 : Option (Grid 12) := box27686_31_gram2293_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2293_run0_eq : (box27686_31_gram2292_left.bind (run row27686Orientation.signs 32 0x98b69675867195717621984086b996b8967586756175978387a185a18621762184a082a021a08490984081738073975376536372615287a152a15371a27152719541854184a021a08173a07380737653637287a175a154a1a471a371a271a051)) = box27686_31_gram2293_run0 := by decide +kernel

private def box27686_31_gram2293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2293_run0.bind (run row27686Orientation.signs 16 0x98b69675867195717621984086b996b8967586756175978387a185a186217621))).map Grid.toRows)
private def box27686_31_gram2293_run32 : Option (Grid 12) := box27686_31_gram2293_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2293_run32_eq : (box27686_31_gram2293_run0.bind (run row27686Orientation.signs 16 0x98b69675867195717621984086b996b8967586756175978387a185a186217621)) = box27686_31_gram2293_run32 := by decide +kernel

private theorem box27686_31_gram2293_run : box27686_31_gram2292_left.bind (run row27686Orientation.signs 48 0x98b69675867195717621984086b996b8967586756175978387a185a18621762184a082a021a08490984081738073975376536372615287a152a15371a27152719541854184a021a08173a07380737653637287a175a154a1a471a371a271a051) = box27686_31_gram2293_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69675867195717621984086b996b8967586756175978387a185a18621762184a082a021a08490984081738073975376536372615287a152a15371a27152719541854184a021a08173a07380737653637287a175a154a1a471a371a271a051 box27686_31_gram2293_run0_eq (box27686_31_gram2293_run32_eq)

def box27686_31_gram2293 : Tree 12 := .close 48 0x98b69675867195717621984086b996b8967586756175978387a185a18621762184a082a021a08490984081738073975376536372615287a152a15371a27152719541854184a021a08173a07380737653637287a175a154a1a471a371a271a051
private theorem box27686_31_gram2293_checked : box27686_31_gram2293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2292_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2293_run (by decide +kernel)

private def box27686_31_gram2294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2292_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586717621984086b996b896758675617597838573807387a185a195718621762184a082a021a08490984085738173807397537653914390436372615287a152a15371a27152719541403184a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram2294_run0 : Option (Grid 12) := box27686_31_gram2294_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2294_run0_eq : (box27686_31_gram2292_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586717621984086b996b896758675617597838573807387a185a195718621762184a082a021a08490984085738173807397537653914390436372615287a152a15371a27152719541403184a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051)) = box27686_31_gram2294_run0 := by decide +kernel

private def box27686_31_gram2294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2294_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69675637586717621984086b996b896758675617597838573807387a185a195718621762184a082a021a084909840))).map Grid.toRows)
private def box27686_31_gram2294_run32 : Option (Grid 12) := box27686_31_gram2294_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2294_run32_eq : (box27686_31_gram2294_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69675637586717621984086b996b896758675617597838573807387a185a195718621762184a082a021a084909840)) = box27686_31_gram2294_run32 := by decide +kernel

private theorem box27686_31_gram2294_run : box27686_31_gram2292_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b69675637586717621984086b996b896758675617597838573807387a185a195718621762184a082a021a08490984085738173807397537653914390436372615287a152a15371a27152719541403184a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051) = box27686_31_gram2294_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b69675637586717621984086b996b896758675617597838573807387a185a195718621762184a082a021a08490984085738173807397537653914390436372615287a152a15371a27152719541403184a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051 box27686_31_gram2294_run0_eq (box27686_31_gram2294_run32_eq)

def box27686_31_gram2294 : Tree 12 := .close 59 0x63b996b8b39898b69675637586717621984086b996b896758675617597838573807387a185a195718621762184a082a021a08490984085738173807397537653914390436372615287a152a15371a27152719541403184a021a0849043a78173a07380737653637287a175a154a1a471a371a271a051
private theorem box27686_31_gram2294_checked : box27686_31_gram2294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2292_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2294_run (by decide +kernel)

def box27686_31_gram2292 : Tree 12 := .split 15 0x2130914390435031403184a0327043a787a3a07380735371437132717031 1 10 (103255660246078) box27686_31_gram2293 box27686_31_gram2294
private theorem box27686_31_gram2292_checked : box27686_31_gram2292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2284_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2292_run box27686_31_gram2292_left_eq box27686_31_gram2292_right_eq box27686_31_gram2293_checked box27686_31_gram2294_checked

def box27686_31_gram2284 : Tree 12 := .split 5 0xa273504375a1a471a371 3 7 (110109546295297) box27686_31_gram2285 box27686_31_gram2292
private theorem box27686_31_gram2284_checked : box27686_31_gram2284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2283_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2284_run box27686_31_gram2284_left_eq box27686_31_gram2284_right_eq box27686_31_gram2285_checked box27686_31_gram2292_checked

private def box27686_31_gram2295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2283_right.bind (run row27686Orientation.signs 3 0x507375a17031))).map Grid.toRows)
private def box27686_31_gram2295_run0 : Option (Grid 12) := box27686_31_gram2295_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2295_run0_eq : (box27686_31_gram2283_right.bind (run row27686Orientation.signs 3 0x507375a17031)) = box27686_31_gram2295_run0 := by decide +kernel

private theorem box27686_31_gram2295_run : box27686_31_gram2283_right.bind (run row27686Orientation.signs 3 0x507375a17031) = box27686_31_gram2295_run0 :=
  box27686_31_gram2295_run0_eq

private def box27686_31_gram2295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2295_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram2295_left : Option (Grid 12) := box27686_31_gram2295_leftRows.map Grid.ofRows
private theorem box27686_31_gram2295_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2295_run0 0 0 3 7 (110109546295297) false = box27686_31_gram2295_left := by decide +kernel

private def box27686_31_gram2295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2295_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram2295_right : Option (Grid 12) := box27686_31_gram2295_rightRows.map Grid.ofRows
private theorem box27686_31_gram2295_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2295_run0 0 0 3 7 (110109546295297) true = box27686_31_gram2295_right := by decide +kernel

private def box27686_31_gram2296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2295_left.bind (run row27686Orientation.signs 8 0x3270213032a7a273a072a37153717031))).map Grid.toRows)
private def box27686_31_gram2296_run0 : Option (Grid 12) := box27686_31_gram2296_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2296_run0_eq : (box27686_31_gram2295_left.bind (run row27686Orientation.signs 8 0x3270213032a7a273a072a37153717031)) = box27686_31_gram2296_run0 := by decide +kernel

private theorem box27686_31_gram2296_run : box27686_31_gram2295_left.bind (run row27686Orientation.signs 8 0x3270213032a7a273a072a37153717031) = box27686_31_gram2296_run0 :=
  box27686_31_gram2296_run0_eq

private def box27686_31_gram2296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2296_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2296_left : Option (Grid 12) := box27686_31_gram2296_leftRows.map Grid.ofRows
private theorem box27686_31_gram2296_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2296_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2296_left := by decide +kernel

private def box27686_31_gram2296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2296_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2296_right : Option (Grid 12) := box27686_31_gram2296_rightRows.map Grid.ofRows
private theorem box27686_31_gram2296_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2296_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2296_right := by decide +kernel

private def box27686_31_gram2297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2296_left.bind (run row27686Orientation.signs 27 0x637252a121a09830765391436372a27121a052738073765363725371a271405121a043a7a0737653637287a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2297_run0 : Option (Grid 12) := box27686_31_gram2297_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2297_run0_eq : (box27686_31_gram2296_left.bind (run row27686Orientation.signs 27 0x637252a121a09830765391436372a27121a052738073765363725371a271405121a043a7a0737653637287a175a154a150a1a471a371)) = box27686_31_gram2297_run0 := by decide +kernel

private theorem box27686_31_gram2297_run : box27686_31_gram2296_left.bind (run row27686Orientation.signs 27 0x637252a121a09830765391436372a27121a052738073765363725371a271405121a043a7a0737653637287a175a154a150a1a471a371) = box27686_31_gram2297_run0 :=
  box27686_31_gram2297_run0_eq

private def box27686_31_gram2297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2297_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2297_left : Option (Grid 12) := box27686_31_gram2297_leftRows.map Grid.ofRows
private theorem box27686_31_gram2297_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2297_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2297_left := by decide +kernel

private def box27686_31_gram2297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2297_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2297_right : Option (Grid 12) := box27686_31_gram2297_rightRows.map Grid.ofRows
private theorem box27686_31_gram2297_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2297_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2297_right := by decide +kernel

private def box27686_31_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2297_left.bind (run row27686Orientation.signs 32 0x826121a086b996b8967586756175978386738573827381739843637153714371a2719541762184a021a0327043a732a761a5a67587a3a0738073a653a072635287a175a154a1a4715471a3715371a2717031))).map Grid.toRows)
private def box27686_31_gram2298_run0 : Option (Grid 12) := box27686_31_gram2298_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2298_run0_eq : (box27686_31_gram2297_left.bind (run row27686Orientation.signs 32 0x826121a086b996b8967586756175978386738573827381739843637153714371a2719541762184a021a0327043a732a761a5a67587a3a0738073a653a072635287a175a154a1a4715471a3715371a2717031)) = box27686_31_gram2298_run0 := by decide +kernel

private def box27686_31_gram2298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2298_run0.bind (run row27686Orientation.signs 9 0x826121a086b996b896758675617597838673))).map Grid.toRows)
private def box27686_31_gram2298_run32 : Option (Grid 12) := box27686_31_gram2298_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2298_run32_eq : (box27686_31_gram2298_run0.bind (run row27686Orientation.signs 9 0x826121a086b996b896758675617597838673)) = box27686_31_gram2298_run32 := by decide +kernel

private theorem box27686_31_gram2298_run : box27686_31_gram2297_left.bind (run row27686Orientation.signs 41 0x826121a086b996b8967586756175978386738573827381739843637153714371a2719541762184a021a0327043a732a761a5a67587a3a0738073a653a072635287a175a154a1a4715471a3715371a2717031) = box27686_31_gram2298_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826121a086b996b8967586756175978386738573827381739843637153714371a2719541762184a021a0327043a732a761a5a67587a3a0738073a653a072635287a175a154a1a4715471a3715371a2717031 box27686_31_gram2298_run0_eq (box27686_31_gram2298_run32_eq)

def box27686_31_gram2298 : Tree 12 := .close 41 0x826121a086b996b8967586756175978386738573827381739843637153714371a2719541762184a021a0327043a732a761a5a67587a3a0738073a653a072635287a175a154a1a4715471a3715371a2717031
private theorem box27686_31_gram2298_checked : box27686_31_gram2298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2297_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2298_run (by decide +kernel)

private def box27686_31_gram2299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2297_right.bind (run row27686Orientation.signs 32 0xa09898b696759753a97186719571762196b821a78675617598a38673857381738073975391437632a971957163715371a27121a063703270a94032a7617587a3a0737653a072607275a1a37153714371a271974197317031))).map Grid.toRows)
private def box27686_31_gram2299_run0 : Option (Grid 12) := box27686_31_gram2299_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2299_run0_eq : (box27686_31_gram2297_right.bind (run row27686Orientation.signs 32 0xa09898b696759753a97186719571762196b821a78675617598a38673857381738073975391437632a971957163715371a27121a063703270a94032a7617587a3a0737653a072607275a1a37153714371a271974197317031)) = box27686_31_gram2299_run0 := by decide +kernel

private def box27686_31_gram2299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2299_run0.bind (run row27686Orientation.signs 12 0xa09898b696759753a97186719571762196b821a786756175))).map Grid.toRows)
private def box27686_31_gram2299_run32 : Option (Grid 12) := box27686_31_gram2299_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2299_run32_eq : (box27686_31_gram2299_run0.bind (run row27686Orientation.signs 12 0xa09898b696759753a97186719571762196b821a786756175)) = box27686_31_gram2299_run32 := by decide +kernel

private theorem box27686_31_gram2299_run : box27686_31_gram2297_right.bind (run row27686Orientation.signs 44 0xa09898b696759753a97186719571762196b821a78675617598a38673857381738073975391437632a971957163715371a27121a063703270a94032a7617587a3a0737653a072607275a1a37153714371a271974197317031) = box27686_31_gram2299_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa09898b696759753a97186719571762196b821a78675617598a38673857381738073975391437632a971957163715371a27121a063703270a94032a7617587a3a0737653a072607275a1a37153714371a271974197317031 box27686_31_gram2299_run0_eq (box27686_31_gram2299_run32_eq)

def box27686_31_gram2299 : Tree 12 := .close 44 0xa09898b696759753a97186719571762196b821a78675617598a38673857381738073975391437632a971957163715371a27121a063703270a94032a7617587a3a0737653a072607275a1a37153714371a271974197317031
private theorem box27686_31_gram2299_checked : box27686_31_gram2299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2297_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2299_run (by decide +kernel)

def box27686_31_gram2297 : Tree 12 := .split 27 0x637252a121a09830765391436372a27121a052738073765363725371a271405121a043a7a0737653637287a175a154a150a1a471a371 1 7 (-35863253350089) box27686_31_gram2298 box27686_31_gram2299
private theorem box27686_31_gram2297_checked : box27686_31_gram2297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2296_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2297_run box27686_31_gram2297_left_eq box27686_31_gram2297_right_eq box27686_31_gram2298_checked box27686_31_gram2299_checked

private def box27686_31_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2296_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b89675617597538671974195417621983061757621765391436352615252738073637252a15371213043a732a787a37653637275a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2300_run0 : Option (Grid 12) := box27686_31_gram2300_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2300_run0_eq : (box27686_31_gram2296_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b89675617597538671974195417621983061757621765391436352615252738073637252a15371213043a732a787a37653637275a154a1a471a371)) = box27686_31_gram2300_run0 := by decide +kernel

private def box27686_31_gram2300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2300_run0.bind (run row27686Orientation.signs 4 0x96b898b696718671))).map Grid.toRows)
private def box27686_31_gram2300_run32 : Option (Grid 12) := box27686_31_gram2300_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2300_run32_eq : (box27686_31_gram2300_run0.bind (run row27686Orientation.signs 4 0x96b898b696718671)) = box27686_31_gram2300_run32 := by decide +kernel

private theorem box27686_31_gram2300_run : box27686_31_gram2296_right.bind (run row27686Orientation.signs 36 0x96b898b696718671762186b996b89675617597538671974195417621983061757621765391436352615252738073637252a15371213043a732a787a37653637275a154a1a471a371) = box27686_31_gram2300_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696718671762186b996b89675617597538671974195417621983061757621765391436352615252738073637252a15371213043a732a787a37653637275a154a1a471a371 box27686_31_gram2300_run0_eq (box27686_31_gram2300_run32_eq)

def box27686_31_gram2300 : Tree 12 := .close 36 0x96b898b696718671762186b996b89675617597538671974195417621983061757621765391436352615252738073637252a15371213043a732a787a37653637275a154a1a471a371
private theorem box27686_31_gram2300_checked : box27686_31_gram2300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2296_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2300_run (by decide +kernel)

def box27686_31_gram2296 : Tree 12 := .split 8 0x3270213032a7a273a072a37153717031 1 10 (103255660246078) box27686_31_gram2297 box27686_31_gram2300
private theorem box27686_31_gram2296_checked : box27686_31_gram2296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2295_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2296_run box27686_31_gram2296_left_eq box27686_31_gram2296_right_eq box27686_31_gram2297_checked box27686_31_gram2300_checked

private def box27686_31_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2295_right.bind (run row27686Orientation.signs 8 0x3270213032a7a273a0726072a3717031))).map Grid.toRows)
private def box27686_31_gram2301_run0 : Option (Grid 12) := box27686_31_gram2301_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2301_run0_eq : (box27686_31_gram2295_right.bind (run row27686Orientation.signs 8 0x3270213032a7a273a0726072a3717031)) = box27686_31_gram2301_run0 := by decide +kernel

private theorem box27686_31_gram2301_run : box27686_31_gram2295_right.bind (run row27686Orientation.signs 8 0x3270213032a7a273a0726072a3717031) = box27686_31_gram2301_run0 :=
  box27686_31_gram2301_run0_eq

private def box27686_31_gram2301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2301_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2301_left : Option (Grid 12) := box27686_31_gram2301_leftRows.map Grid.ofRows
private theorem box27686_31_gram2301_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2301_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2301_left := by decide +kernel

private def box27686_31_gram2301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2301_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2301_right : Option (Grid 12) := box27686_31_gram2301_rightRows.map Grid.ofRows
private theorem box27686_31_gram2301_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2301_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2301_right := by decide +kernel

private def box27686_31_gram2302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2301_left.bind (run row27686Orientation.signs 26 0x765363727653637276536372615252a121a04390a27121a05273765363725371a271405121a0a07387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2302_run0 : Option (Grid 12) := box27686_31_gram2302_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2302_run0_eq : (box27686_31_gram2301_left.bind (run row27686Orientation.signs 26 0x765363727653637276536372615252a121a04390a27121a05273765363725371a271405121a0a07387a175a154a1a471a371a271)) = box27686_31_gram2302_run0 := by decide +kernel

private theorem box27686_31_gram2302_run : box27686_31_gram2301_left.bind (run row27686Orientation.signs 26 0x765363727653637276536372615252a121a04390a27121a05273765363725371a271405121a0a07387a175a154a1a471a371a271) = box27686_31_gram2302_run0 :=
  box27686_31_gram2302_run0_eq

private def box27686_31_gram2302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2302_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2302_left : Option (Grid 12) := box27686_31_gram2302_leftRows.map Grid.ofRows
private theorem box27686_31_gram2302_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2302_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2302_left := by decide +kernel

private def box27686_31_gram2302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2302_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2302_right : Option (Grid 12) := box27686_31_gram2302_rightRows.map Grid.ofRows
private theorem box27686_31_gram2302_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2302_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2302_right := by decide +kernel

private def box27686_31_gram2303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2302_left.bind (run row27686Orientation.signs 32 0x862182a021a0618086b996b8967586756175857382738173807360739753984363715371a27197419541762198a084a021a03270a94043a732a761a5617587a3a0738073a653765391436072635287a175a154a1a4715471a3715371437152717031))).map Grid.toRows)
private def box27686_31_gram2303_run0 : Option (Grid 12) := box27686_31_gram2303_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2303_run0_eq : (box27686_31_gram2302_left.bind (run row27686Orientation.signs 32 0x862182a021a0618086b996b8967586756175857382738173807360739753984363715371a27197419541762198a084a021a03270a94043a732a761a5617587a3a0738073a653765391436072635287a175a154a1a4715471a3715371437152717031)) = box27686_31_gram2303_run0 := by decide +kernel

private def box27686_31_gram2303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2303_run0.bind (run row27686Orientation.signs 17 0x862182a021a0618086b996b896758675617585738273817380736073975398436371))).map Grid.toRows)
private def box27686_31_gram2303_run32 : Option (Grid 12) := box27686_31_gram2303_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2303_run32_eq : (box27686_31_gram2303_run0.bind (run row27686Orientation.signs 17 0x862182a021a0618086b996b896758675617585738273817380736073975398436371)) = box27686_31_gram2303_run32 := by decide +kernel

private theorem box27686_31_gram2303_run : box27686_31_gram2302_left.bind (run row27686Orientation.signs 49 0x862182a021a0618086b996b8967586756175857382738173807360739753984363715371a27197419541762198a084a021a03270a94043a732a761a5617587a3a0738073a653765391436072635287a175a154a1a4715471a3715371437152717031) = box27686_31_gram2303_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862182a021a0618086b996b8967586756175857382738173807360739753984363715371a27197419541762198a084a021a03270a94043a732a761a5617587a3a0738073a653765391436072635287a175a154a1a4715471a3715371437152717031 box27686_31_gram2303_run0_eq (box27686_31_gram2303_run32_eq)

def box27686_31_gram2303 : Tree 12 := .close 49 0x862182a021a0618086b996b8967586756175857382738173807360739753984363715371a27197419541762198a084a021a03270a94043a732a761a5617587a3a0738073a653765391436072635287a175a154a1a4715471a3715371437152717031
private theorem box27686_31_gram2303_checked : box27686_31_gram2303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2302_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2303_run (by decide +kernel)

private def box27686_31_gram2304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2302_right.bind (run row27686Orientation.signs 31 0xa09898b696a5a675967598a380739043a971a67186719571974195419731762198a021a0a940617587a3a07380739143a07275a15471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2304_run0 : Option (Grid 12) := box27686_31_gram2304_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2304_run0_eq : (box27686_31_gram2302_right.bind (run row27686Orientation.signs 31 0xa09898b696a5a675967598a380739043a971a67186719571974195419731762198a021a0a940617587a3a07380739143a07275a15471a371437170317621)) = box27686_31_gram2304_run0 := by decide +kernel

private theorem box27686_31_gram2304_run : box27686_31_gram2302_right.bind (run row27686Orientation.signs 31 0xa09898b696a5a675967598a380739043a971a67186719571974195419731762198a021a0a940617587a3a07380739143a07275a15471a371437170317621) = box27686_31_gram2304_run0 :=
  box27686_31_gram2304_run0_eq

def box27686_31_gram2304 : Tree 12 := .close 31 0xa09898b696a5a675967598a380739043a971a67186719571974195419731762198a021a0a940617587a3a07380739143a07275a15471a371437170317621
private theorem box27686_31_gram2304_checked : box27686_31_gram2304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2302_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2304_run (by decide +kernel)

def box27686_31_gram2302 : Tree 12 := .split 26 0x765363727653637276536372615252a121a04390a27121a05273765363725371a271405121a0a07387a175a154a1a471a371a271 1 7 (-35863253350089) box27686_31_gram2303 box27686_31_gram2304
private theorem box27686_31_gram2302_checked : box27686_31_gram2302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2301_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2302_run box27686_31_gram2302_left_eq box27686_31_gram2302_right_eq box27686_31_gram2303_checked box27686_31_gram2304_checked

private def box27686_31_gram2305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2301_right.bind (run row27686Orientation.signs 25 0x86b996b898b696718671974197317621983061757621807376539143615252a152712130632043a732a787a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2305_run0 : Option (Grid 12) := box27686_31_gram2305_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2305_run0_eq : (box27686_31_gram2301_right.bind (run row27686Orientation.signs 25 0x86b996b898b696718671974197317621983061757621807376539143615252a152712130632043a732a787a375a1a471a371)) = box27686_31_gram2305_run0 := by decide +kernel

private theorem box27686_31_gram2305_run : box27686_31_gram2301_right.bind (run row27686Orientation.signs 25 0x86b996b898b696718671974197317621983061757621807376539143615252a152712130632043a732a787a375a1a471a371) = box27686_31_gram2305_run0 :=
  box27686_31_gram2305_run0_eq

def box27686_31_gram2305 : Tree 12 := .close 25 0x86b996b898b696718671974197317621983061757621807376539143615252a152712130632043a732a787a375a1a471a371
private theorem box27686_31_gram2305_checked : box27686_31_gram2305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2301_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2305_run (by decide +kernel)

def box27686_31_gram2301 : Tree 12 := .split 8 0x3270213032a7a273a0726072a3717031 1 10 (103255660246078) box27686_31_gram2302 box27686_31_gram2305
private theorem box27686_31_gram2301_checked : box27686_31_gram2301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2295_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2301_run box27686_31_gram2301_left_eq box27686_31_gram2301_right_eq box27686_31_gram2302_checked box27686_31_gram2305_checked

def box27686_31_gram2295 : Tree 12 := .split 3 0x507375a17031 3 7 (110109546295297) box27686_31_gram2296 box27686_31_gram2301
private theorem box27686_31_gram2295_checked : box27686_31_gram2295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2283_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2295_run box27686_31_gram2295_left_eq box27686_31_gram2295_right_eq box27686_31_gram2296_checked box27686_31_gram2301_checked

def box27686_31_gram2283 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram2284 box27686_31_gram2295
theorem box27686_31_gram2283_checked : box27686_31_gram2283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2282_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2283_run box27686_31_gram2283_left_eq box27686_31_gram2283_right_eq box27686_31_gram2284_checked box27686_31_gram2295_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
