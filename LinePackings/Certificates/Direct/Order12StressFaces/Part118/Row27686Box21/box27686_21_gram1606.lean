module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1588_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_21_gram1606_run0 : Option (Grid 12) := box27686_21_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1606_run0_eq : (box27686_21_gram1588_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_21_gram1606_run0 := by decide +kernel

private theorem box27686_21_gram1606_run : box27686_21_gram1588_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_21_gram1606_run0 :=
  box27686_21_gram1606_run0_eq

private def box27686_21_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1606_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram1606_left : Option (Grid 12) := box27686_21_gram1606_leftRows.map Grid.ofRows
private theorem box27686_21_gram1606_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1606_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1606_left := by decide +kernel

private def box27686_21_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1606_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram1606_right : Option (Grid 12) := box27686_21_gram1606_rightRows.map Grid.ofRows
private theorem box27686_21_gram1606_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1606_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1606_right := by decide +kernel

private theorem box27686_21_gram1607_run : box27686_21_gram1606_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1606_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1606_left

private def box27686_21_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1606_left 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1607_left : Option (Grid 12) := box27686_21_gram1607_leftRows.map Grid.ofRows
private theorem box27686_21_gram1607_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1606_left 0 0 1 7 (-82107188418115) false = box27686_21_gram1607_left := by decide +kernel

private def box27686_21_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1606_left 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1607_right : Option (Grid 12) := box27686_21_gram1607_rightRows.map Grid.ofRows
private theorem box27686_21_gram1607_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1606_left 0 0 1 7 (-82107188418115) true = box27686_21_gram1607_right := by decide +kernel

private def box27686_21_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1607_left.bind (run row27686Orientation.signs 20 0x21306372957150313270974076536372537170514031327080735073914375a14371327175317031))).map Grid.toRows)
private def box27686_21_gram1608_run0 : Option (Grid 12) := box27686_21_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1608_run0_eq : (box27686_21_gram1607_left.bind (run row27686Orientation.signs 20 0x21306372957150313270974076536372537170514031327080735073914375a14371327175317031)) = box27686_21_gram1608_run0 := by decide +kernel

private theorem box27686_21_gram1608_run : box27686_21_gram1607_left.bind (run row27686Orientation.signs 20 0x21306372957150313270974076536372537170514031327080735073914375a14371327175317031) = box27686_21_gram1608_run0 :=
  box27686_21_gram1608_run0_eq

private def box27686_21_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1608_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1608_left : Option (Grid 12) := box27686_21_gram1608_leftRows.map Grid.ofRows
private theorem box27686_21_gram1608_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1608_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1608_left := by decide +kernel

private def box27686_21_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1608_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1608_right : Option (Grid 12) := box27686_21_gram1608_rightRows.map Grid.ofRows
private theorem box27686_21_gram1608_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1608_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1608_right := by decide +kernel

private def box27686_21_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1608_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a6213270a9409840974084a761a5a37587a390a387938493a983a273a653765363525471537143517051a341a940984084a7a37587a3527375a154a1a471a351a051))).map Grid.toRows)
private def box27686_21_gram1609_run0 : Option (Grid 12) := box27686_21_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1609_run0_eq : (box27686_21_gram1608_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a6213270a9409840974084a761a5a37587a390a387938493a983a273a653765363525471537143517051a341a940984084a7a37587a3527375a154a1a471a351a051)) = box27686_21_gram1609_run0 := by decide +kernel

private def box27686_21_gram1609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1609_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a621))).map Grid.toRows)
private def box27686_21_gram1609_run32 : Option (Grid 12) := box27686_21_gram1609_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1609_run32_eq : (box27686_21_gram1609_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a621)) = box27686_21_gram1609_run32 := by decide +kernel

private def box27686_21_gram1609_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1609_run32.bind (run row27686Orientation.signs 22 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a59675))).map Grid.toRows)
private def box27686_21_gram1609_run64 : Option (Grid 12) := box27686_21_gram1609_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1609_run64_eq : (box27686_21_gram1609_run32.bind (run row27686Orientation.signs 22 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a59675)) = box27686_21_gram1609_run64 := by decide +kernel

private theorem box27686_21_gram1609_run : box27686_21_gram1608_left.bind (run row27686Orientation.signs 86 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a6213270a9409840974084a761a5a37587a390a387938493a983a273a653765363525471537143517051a341a940984084a7a37587a3527375a154a1a471a351a051) = box27686_21_gram1609_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a6213270a9409840974084a761a5a37587a390a387938493a983a273a653765363525471537143517051a341a940984084a7a37587a3527375a154a1a471a351a051 box27686_21_gram1609_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a621 box27686_21_gram1609_run32_eq (box27686_21_gram1609_run64_eq))

def box27686_21_gram1609 : Tree 12 := .close 86 0x862182a086b996b898b661a581939873a2732173807396718261a6218621762182a032a0974086b961a5967587a390a38193a9839873a2738273217380739671a3414031a621762132a0a94097409540213061a587a390a38793a983a2739143a3514351a05150314031a6213270a9409840974084a761a5a37587a390a387938493a983a273a653765363525471537143517051a341a940984084a7a37587a3527375a154a1a471a351a051
private theorem box27686_21_gram1609_checked : box27686_21_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1608_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1609_run (by decide +kernel)

private def box27686_21_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1608_right.bind (run row27686Orientation.signs 5 0xa751753171a5753171a5))).map Grid.toRows)
private def box27686_21_gram1610_run0 : Option (Grid 12) := box27686_21_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1610_run0_eq : (box27686_21_gram1608_right.bind (run row27686Orientation.signs 5 0xa751753171a5753171a5)) = box27686_21_gram1610_run0 := by decide +kernel

private theorem box27686_21_gram1610_run : box27686_21_gram1608_right.bind (run row27686Orientation.signs 5 0xa751753171a5753171a5) = box27686_21_gram1610_run0 :=
  box27686_21_gram1610_run0_eq

def box27686_21_gram1610 : Tree 12 := .close 5 0xa751753171a5753171a5
private theorem box27686_21_gram1610_checked : box27686_21_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1608_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1610_run (by decide +kernel)

def box27686_21_gram1608 : Tree 12 := .split 20 0x21306372957150313270974076536372537170514031327080735073914375a14371327175317031 1 10 (150695091889019) box27686_21_gram1609 box27686_21_gram1610
private theorem box27686_21_gram1608_checked : box27686_21_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1607_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1608_run box27686_21_gram1608_left_eq box27686_21_gram1608_right_eq box27686_21_gram1609_checked box27686_21_gram1610_checked

private def box27686_21_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1607_right.bind (run row27686Orientation.signs 7 0x7653637250313270507353717031))).map Grid.toRows)
private def box27686_21_gram1611_run0 : Option (Grid 12) := box27686_21_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1611_run0_eq : (box27686_21_gram1607_right.bind (run row27686Orientation.signs 7 0x7653637250313270507353717031)) = box27686_21_gram1611_run0 := by decide +kernel

private theorem box27686_21_gram1611_run : box27686_21_gram1607_right.bind (run row27686Orientation.signs 7 0x7653637250313270507353717031) = box27686_21_gram1611_run0 :=
  box27686_21_gram1611_run0_eq

private def box27686_21_gram1611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1611_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1611_left : Option (Grid 12) := box27686_21_gram1611_leftRows.map Grid.ofRows
private theorem box27686_21_gram1611_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1611_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1611_left := by decide +kernel

private def box27686_21_gram1611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1611_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1611_right : Option (Grid 12) := box27686_21_gram1611_rightRows.map Grid.ofRows
private theorem box27686_21_gram1611_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1611_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1611_right := by decide +kernel

private def box27686_21_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1611_left.bind (run row27686Orientation.signs 11 0xa0515031403143a7765353717051a34175a182a1a471))).map Grid.toRows)
private def box27686_21_gram1612_run0 : Option (Grid 12) := box27686_21_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1612_run0_eq : (box27686_21_gram1611_left.bind (run row27686Orientation.signs 11 0xa0515031403143a7765353717051a34175a182a1a471)) = box27686_21_gram1612_run0 := by decide +kernel

private theorem box27686_21_gram1612_run : box27686_21_gram1611_left.bind (run row27686Orientation.signs 11 0xa0515031403143a7765353717051a34175a182a1a471) = box27686_21_gram1612_run0 :=
  box27686_21_gram1612_run0_eq

private def box27686_21_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1612_run0 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1612_left : Option (Grid 12) := box27686_21_gram1612_leftRows.map Grid.ofRows
private theorem box27686_21_gram1612_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1612_run0 0 0 3 7 (71398999615279) false = box27686_21_gram1612_left := by decide +kernel

private def box27686_21_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1612_run0 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1612_right : Option (Grid 12) := box27686_21_gram1612_rightRows.map Grid.ofRows
private theorem box27686_21_gram1612_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1612_run0 0 0 3 7 (71398999615279) true = box27686_21_gram1612_right := by decide +kernel

private def box27686_21_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1612_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b961a59671a621762161a5a62161a581939873a2738273a6536352984097408493527321738073765391439043403132a03270984084a743a787a380736372a371537170313270))).map Grid.toRows)
private def box27686_21_gram1613_run0 : Option (Grid 12) := box27686_21_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1613_run0_eq : (box27686_21_gram1612_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b961a59671a621762161a5a62161a581939873a2738273a6536352984097408493527321738073765391439043403132a03270984084a743a787a380736372a371537170313270)) = box27686_21_gram1613_run0 := by decide +kernel

private def box27686_21_gram1613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1613_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6637596718621762186b961a59671a621))).map Grid.toRows)
private def box27686_21_gram1613_run32 : Option (Grid 12) := box27686_21_gram1613_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1613_run32_eq : (box27686_21_gram1613_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6637596718621762186b961a59671a621)) = box27686_21_gram1613_run32 := by decide +kernel

private theorem box27686_21_gram1613_run : box27686_21_gram1612_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b6637596718621762186b961a59671a621762161a5a62161a581939873a2738273a6536352984097408493527321738073765391439043403132a03270984084a743a787a380736372a371537170313270) = box27686_21_gram1613_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b6637596718621762186b961a59671a621762161a5a62161a581939873a2738273a6536352984097408493527321738073765391439043403132a03270984084a743a787a380736372a371537170313270 box27686_21_gram1613_run0_eq (box27686_21_gram1613_run32_eq)

def box27686_21_gram1613 : Tree 12 := .close 44 0x63b996b8b39898b6637596718621762186b961a59671a621762161a5a62161a581939873a2738273a6536352984097408493527321738073765391439043403132a03270984084a743a787a380736372a371537170313270
private theorem box27686_21_gram1613_checked : box27686_21_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1612_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1613_run (by decide +kernel)

private def box27686_21_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1612_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762186b961a59675a621762161a596a38193987376539571a62198a082a0974061a5a27321738073a6539543914390436352957140313270a940974043a7a67587a35273914363725471a371637153714371327170313270))).map Grid.toRows)
private def box27686_21_gram1614_run0 : Option (Grid 12) := box27686_21_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1614_run0_eq : (box27686_21_gram1612_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762186b961a59675a621762161a596a38193987376539571a62198a082a0974061a5a27321738073a6539543914390436352957140313270a940974043a7a67587a35273914363725471a371637153714371327170313270)) = box27686_21_gram1614_run0 := by decide +kernel

private def box27686_21_gram1614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1614_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661a59671a6218621762186b961a59675a621762161a596a38193987376539571))).map Grid.toRows)
private def box27686_21_gram1614_run32 : Option (Grid 12) := box27686_21_gram1614_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1614_run32_eq : (box27686_21_gram1614_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661a59671a6218621762186b961a59675a621762161a596a38193987376539571)) = box27686_21_gram1614_run32 := by decide +kernel

private theorem box27686_21_gram1614_run : box27686_21_gram1612_right.bind (run row27686Orientation.signs 52 0x862186b996b898b661a59671a6218621762186b961a59675a621762161a596a38193987376539571a62198a082a0974061a5a27321738073a6539543914390436352957140313270a940974043a7a67587a35273914363725471a371637153714371327170313270) = box27686_21_gram1614_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b898b661a59671a6218621762186b961a59675a621762161a596a38193987376539571a62198a082a0974061a5a27321738073a6539543914390436352957140313270a940974043a7a67587a35273914363725471a371637153714371327170313270 box27686_21_gram1614_run0_eq (box27686_21_gram1614_run32_eq)

def box27686_21_gram1614 : Tree 12 := .close 52 0x862186b996b898b661a59671a6218621762186b961a59675a621762161a596a38193987376539571a62198a082a0974061a5a27321738073a6539543914390436352957140313270a940974043a7a67587a35273914363725471a371637153714371327170313270
private theorem box27686_21_gram1614_checked : box27686_21_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1612_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1614_run (by decide +kernel)

def box27686_21_gram1612 : Tree 12 := .split 11 0xa0515031403143a7765353717051a34175a182a1a471 3 7 (71398999615279) box27686_21_gram1613 box27686_21_gram1614
private theorem box27686_21_gram1612_checked : box27686_21_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1611_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1612_run box27686_21_gram1612_left_eq box27686_21_gram1612_right_eq box27686_21_gram1613_checked box27686_21_gram1614_checked

private def box27686_21_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1611_right.bind (run row27686Orientation.signs 32 0x84a761a587a1a62161a5a62161a5a62161a584938193a621984084a761a5807387a1a62161a58193a6536352a27352736372984084a732a787a380a3217376536372a351a05150313270974032a7765391439043637253717051403143a7a67575a1a471a371))).map Grid.toRows)
private def box27686_21_gram1615_run0 : Option (Grid 12) := box27686_21_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1615_run0_eq : (box27686_21_gram1611_right.bind (run row27686Orientation.signs 32 0x84a761a587a1a62161a5a62161a5a62161a584938193a621984084a761a5807387a1a62161a58193a6536352a27352736372984084a732a787a380a3217376536372a351a05150313270974032a7765391439043637253717051403143a7a67575a1a471a371)) = box27686_21_gram1615_run0 := by decide +kernel

private def box27686_21_gram1615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1615_run0.bind (run row27686Orientation.signs 19 0x84a761a587a1a62161a5a62161a5a62161a584938193a621984084a761a5807387a1a62161a5))).map Grid.toRows)
private def box27686_21_gram1615_run32 : Option (Grid 12) := box27686_21_gram1615_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1615_run32_eq : (box27686_21_gram1615_run0.bind (run row27686Orientation.signs 19 0x84a761a587a1a62161a5a62161a5a62161a584938193a621984084a761a5807387a1a62161a5)) = box27686_21_gram1615_run32 := by decide +kernel

private theorem box27686_21_gram1615_run : box27686_21_gram1611_right.bind (run row27686Orientation.signs 51 0x84a761a587a1a62161a5a62161a5a62161a584938193a621984084a761a5807387a1a62161a58193a6536352a27352736372984084a732a787a380a3217376536372a351a05150313270974032a7765391439043637253717051403143a7a67575a1a471a371) = box27686_21_gram1615_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x84a761a587a1a62161a5a62161a5a62161a584938193a621984084a761a5807387a1a62161a58193a6536352a27352736372984084a732a787a380a3217376536372a351a05150313270974032a7765391439043637253717051403143a7a67575a1a471a371 box27686_21_gram1615_run0_eq (box27686_21_gram1615_run32_eq)

private def box27686_21_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1615_run32 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1615_left : Option (Grid 12) := box27686_21_gram1615_leftRows.map Grid.ofRows
private theorem box27686_21_gram1615_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1615_run32 0 0 3 7 (71398999615279) false = box27686_21_gram1615_left := by decide +kernel

private def box27686_21_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1615_run32 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1615_right : Option (Grid 12) := box27686_21_gram1615_rightRows.map Grid.ofRows
private theorem box27686_21_gram1615_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1615_run32 0 0 3 7 (71398999615279) true = box27686_21_gram1615_right := by decide +kernel

private def box27686_21_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1615_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681939873967186217621974086b998b661a587a3b1938193987382732173914390439671a3414031a6218621762132709840974086b984a743a732a761a587a38193a27382732173914390439671a37143717031a621762132709840))).map Grid.toRows)
private def box27686_21_gram1616_run0 : Option (Grid 12) := box27686_21_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1616_run0_eq : (box27686_21_gram1615_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681939873967186217621974086b998b661a587a3b1938193987382732173914390439671a3414031a6218621762132709840974086b984a743a732a761a587a38193a27382732173914390439671a37143717031a621762132709840)) = box27686_21_gram1616_run0 := by decide +kernel

private def box27686_21_gram1616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1616_run0.bind (run row27686Orientation.signs 17 0x61b8b19898b681939873967186217621974086b998b661a587a3b193819398738273))).map Grid.toRows)
private def box27686_21_gram1616_run32 : Option (Grid 12) := box27686_21_gram1616_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1616_run32_eq : (box27686_21_gram1616_run0.bind (run row27686Orientation.signs 17 0x61b8b19898b681939873967186217621974086b998b661a587a3b193819398738273)) = box27686_21_gram1616_run32 := by decide +kernel

private theorem box27686_21_gram1616_run : box27686_21_gram1615_left.bind (run row27686Orientation.signs 49 0x61b8b19898b681939873967186217621974086b998b661a587a3b1938193987382732173914390439671a3414031a6218621762132709840974086b984a743a732a761a587a38193a27382732173914390439671a37143717031a621762132709840) = box27686_21_gram1616_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61b8b19898b681939873967186217621974086b998b661a587a3b1938193987382732173914390439671a3414031a6218621762132709840974086b984a743a732a761a587a38193a27382732173914390439671a37143717031a621762132709840 box27686_21_gram1616_run0_eq (box27686_21_gram1616_run32_eq)

def box27686_21_gram1616 : Tree 12 := .close 49 0x61b8b19898b681939873967186217621974086b998b661a587a3b1938193987382732173914390439671a3414031a6218621762132709840974086b984a743a732a761a587a38193a27382732173914390439671a37143717031a621762132709840
private theorem box27686_21_gram1616_checked : box27686_21_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1615_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1616_run (by decide +kernel)

private def box27686_21_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1615_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740213086b996b832a798b661a587a3819398738273a65391439043a6719671a351403186217621327098409740213086b943a732a761a587a3819382738073a6539671a371637153713271705175317031a621762132709840))).map Grid.toRows)
private def box27686_21_gram1617_run0 : Option (Grid 12) := box27686_21_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1617_run0_eq : (box27686_21_gram1615_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740213086b996b832a798b661a587a3819398738273a65391439043a6719671a351403186217621327098409740213086b943a732a761a587a3819382738073a6539671a371637153713271705175317031a621762132709840)) = box27686_21_gram1617_run0 := by decide +kernel

private def box27686_21_gram1617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1617_run0.bind (run row27686Orientation.signs 18 0x98b698739671862176219740213086b996b832a798b661a587a3819398738273a6539143))).map Grid.toRows)
private def box27686_21_gram1617_run32 : Option (Grid 12) := box27686_21_gram1617_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1617_run32_eq : (box27686_21_gram1617_run0.bind (run row27686Orientation.signs 18 0x98b698739671862176219740213086b996b832a798b661a587a3819398738273a6539143)) = box27686_21_gram1617_run32 := by decide +kernel

private theorem box27686_21_gram1617_run : box27686_21_gram1615_right.bind (run row27686Orientation.signs 50 0x98b698739671862176219740213086b996b832a798b661a587a3819398738273a65391439043a6719671a351403186217621327098409740213086b943a732a761a587a3819382738073a6539671a371637153713271705175317031a621762132709840) = box27686_21_gram1617_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b698739671862176219740213086b996b832a798b661a587a3819398738273a65391439043a6719671a351403186217621327098409740213086b943a732a761a587a3819382738073a6539671a371637153713271705175317031a621762132709840 box27686_21_gram1617_run0_eq (box27686_21_gram1617_run32_eq)

def box27686_21_gram1617 : Tree 12 := .close 50 0x98b698739671862176219740213086b996b832a798b661a587a3819398738273a65391439043a6719671a351403186217621327098409740213086b943a732a761a587a3819382738073a6539671a371637153713271705175317031a621762132709840
private theorem box27686_21_gram1617_checked : box27686_21_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1615_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1617_run (by decide +kernel)

def box27686_21_gram1615 : Tree 12 := .split 51 0x84a761a587a1a62161a5a62161a5a62161a584938193a621984084a761a5807387a1a62161a58193a6536352a27352736372984084a732a787a380a3217376536372a351a05150313270974032a7765391439043637253717051403143a7a67575a1a471a371 3 7 (71398999615279) box27686_21_gram1616 box27686_21_gram1617
private theorem box27686_21_gram1615_checked : box27686_21_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1611_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1615_run box27686_21_gram1615_left_eq box27686_21_gram1615_right_eq box27686_21_gram1616_checked box27686_21_gram1617_checked

def box27686_21_gram1611 : Tree 12 := .split 7 0x7653637250313270507353717031 1 10 (150695091889019) box27686_21_gram1612 box27686_21_gram1615
private theorem box27686_21_gram1611_checked : box27686_21_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1607_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1611_run box27686_21_gram1611_left_eq box27686_21_gram1611_right_eq box27686_21_gram1612_checked box27686_21_gram1615_checked

def box27686_21_gram1607 : Tree 12 := .split 0 0x0 1 7 (-82107188418115) box27686_21_gram1608 box27686_21_gram1611
private theorem box27686_21_gram1607_checked : box27686_21_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1606_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1607_run box27686_21_gram1607_left_eq box27686_21_gram1607_right_eq box27686_21_gram1608_checked box27686_21_gram1611_checked

private def box27686_21_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1606_right.bind (run row27686Orientation.signs 3 0x507332717531))).map Grid.toRows)
private def box27686_21_gram1618_run0 : Option (Grid 12) := box27686_21_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1618_run0_eq : (box27686_21_gram1606_right.bind (run row27686Orientation.signs 3 0x507332717531)) = box27686_21_gram1618_run0 := by decide +kernel

private theorem box27686_21_gram1618_run : box27686_21_gram1606_right.bind (run row27686Orientation.signs 3 0x507332717531) = box27686_21_gram1618_run0 :=
  box27686_21_gram1618_run0_eq

private def box27686_21_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1618_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1618_left : Option (Grid 12) := box27686_21_gram1618_leftRows.map Grid.ofRows
private theorem box27686_21_gram1618_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1618_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1618_left := by decide +kernel

private def box27686_21_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1618_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1618_right : Option (Grid 12) := box27686_21_gram1618_rightRows.map Grid.ofRows
private theorem box27686_21_gram1618_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1618_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1618_right := by decide +kernel

private def box27686_21_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1618_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_21_gram1619_run0 : Option (Grid 12) := box27686_21_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1619_run0_eq : (box27686_21_gram1618_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_21_gram1619_run0 := by decide +kernel

private theorem box27686_21_gram1619_run : box27686_21_gram1618_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_21_gram1619_run0 :=
  box27686_21_gram1619_run0_eq

def box27686_21_gram1619 : Tree 12 := .close 2 0xa1757531
private theorem box27686_21_gram1619_checked : box27686_21_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1618_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1619_run (by decide +kernel)

private def box27686_21_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1618_right.bind (run row27686Orientation.signs 15 0x637250313270765363725371705154314031327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram1620_run0 : Option (Grid 12) := box27686_21_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1620_run0_eq : (box27686_21_gram1618_right.bind (run row27686Orientation.signs 15 0x637250313270765363725371705154314031327043a775a1a471a3717031)) = box27686_21_gram1620_run0 := by decide +kernel

private theorem box27686_21_gram1620_run : box27686_21_gram1618_right.bind (run row27686Orientation.signs 15 0x637250313270765363725371705154314031327043a775a1a471a3717031) = box27686_21_gram1620_run0 :=
  box27686_21_gram1620_run0_eq

private def box27686_21_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1620_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1620_left : Option (Grid 12) := box27686_21_gram1620_leftRows.map Grid.ofRows
private theorem box27686_21_gram1620_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1620_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1620_left := by decide +kernel

private def box27686_21_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1620_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1620_right : Option (Grid 12) := box27686_21_gram1620_rightRows.map Grid.ofRows
private theorem box27686_21_gram1620_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1620_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1620_right := by decide +kernel

private def box27686_21_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1620_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a5807391439043a45154314031a62121a043a761a587a3a2732173a6536352a451a3514351a05154315031327043a75273765354715371a4517051543143a775a1a471a351))).map Grid.toRows)
private def box27686_21_gram1621_run0 : Option (Grid 12) := box27686_21_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1621_run0_eq : (box27686_21_gram1620_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a5807391439043a45154314031a62121a043a761a587a3a2732173a6536352a451a3514351a05154315031327043a75273765354715371a4517051543143a775a1a471a351)) = box27686_21_gram1621_run0 := by decide +kernel

private def box27686_21_gram1621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1621_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a580739143))).map Grid.toRows)
private def box27686_21_gram1621_run32 : Option (Grid 12) := box27686_21_gram1621_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1621_run32_eq : (box27686_21_gram1621_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a580739143)) = box27686_21_gram1621_run32 := by decide +kernel

private def box27686_21_gram1621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1621_run32.bind (run row27686Orientation.signs 24 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a59675819398439543))).map Grid.toRows)
private def box27686_21_gram1621_run64 : Option (Grid 12) := box27686_21_gram1621_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1621_run64_eq : (box27686_21_gram1621_run32.bind (run row27686Orientation.signs 24 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a59675819398439543)) = box27686_21_gram1621_run64 := by decide +kernel

private theorem box27686_21_gram1621_run : box27686_21_gram1620_left.bind (run row27686Orientation.signs 88 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a5807391439043a45154314031a62121a043a761a587a3a2732173a6536352a451a3514351a05154315031327043a75273765354715371a4517051543143a775a1a471a351) = box27686_21_gram1621_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a5807391439043a45154314031a62121a043a761a587a3a2732173a6536352a451a3514351a05154315031327043a75273765354715371a4517051543143a775a1a471a351 box27686_21_gram1621_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a580739143 box27686_21_gram1621_run32_eq (box27686_21_gram1621_run64_eq))

def box27686_21_gram1621 : Tree 12 := .close 88 0xa283a273a382826186b996b898b661a581939843a67196718621762186b996b884a743a798b661a5967581939843954391438732a67195718261a45154318621762184a0974086b943a79675617584938193954391439571a45154314031762198a082a0a940974043a761a5807391439043a45154314031a62121a043a761a587a3a2732173a6536352a451a3514351a05154315031327043a75273765354715371a4517051543143a775a1a471a351
private theorem box27686_21_gram1621_checked : box27686_21_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1620_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1621_run (by decide +kernel)

private def box27686_21_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1620_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740213084a743a761a5a37587a390a3a2738073a65376539143635254715371a45170515431403132a0a94043a732a7a675a375a273527375a1a471a451a351a051))).map Grid.toRows)
private def box27686_21_gram1622_run0 : Option (Grid 12) := box27686_21_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1622_run0_eq : (box27686_21_gram1620_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740213084a743a761a5a37587a390a3a2738073a65376539143635254715371a45170515431403132a0a94043a732a7a675a375a273527375a1a471a451a351a051)) = box27686_21_gram1622_run0 := by decide +kernel

private def box27686_21_gram1622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1622_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740))).map Grid.toRows)
private def box27686_21_gram1622_run32 : Option (Grid 12) := box27686_21_gram1622_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1622_run32_eq : (box27686_21_gram1622_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740)) = box27686_21_gram1622_run32 := by decide +kernel

private def box27686_21_gram1622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1622_run32.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_21_gram1622_run64 : Option (Grid 12) := box27686_21_gram1622_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1622_run64_eq : (box27686_21_gram1622_run32.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_21_gram1622_run64 := by decide +kernel

private theorem box27686_21_gram1622_run : box27686_21_gram1620_right.bind (run row27686Orientation.signs 66 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740213084a743a761a5a37587a390a3a2738073a65376539143635254715371a45170515431403132a0a94043a732a7a675a375a273527375a1a471a451a351a051) = box27686_21_gram1622_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740213084a743a761a5a37587a390a3a2738073a65376539143635254715371a45170515431403132a0a94043a732a7a675a375a273527375a1a471a451a351a051 box27686_21_gram1622_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740 box27686_21_gram1622_run32_eq (box27686_21_gram1622_run64_eq))

def box27686_21_gram1622 : Tree 12 := .close 66 0x86b996b898b69675957186217621984097409540213086b984a732a796756175975487a390a3819382738073954391439571a351435150314031762132a0a94098409740213084a743a761a5a37587a390a3a2738073a65376539143635254715371a45170515431403132a0a94043a732a7a675a375a273527375a1a471a451a351a051
private theorem box27686_21_gram1622_checked : box27686_21_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1620_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1622_run (by decide +kernel)

def box27686_21_gram1620 : Tree 12 := .split 15 0x637250313270765363725371705154314031327043a775a1a471a3717031 1 10 (150695091889019) box27686_21_gram1621 box27686_21_gram1622
private theorem box27686_21_gram1620_checked : box27686_21_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1618_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1620_run box27686_21_gram1620_left_eq box27686_21_gram1620_right_eq box27686_21_gram1621_checked box27686_21_gram1622_checked

def box27686_21_gram1618 : Tree 12 := .split 3 0x507332717531 1 7 (-82107188418115) box27686_21_gram1619 box27686_21_gram1620
private theorem box27686_21_gram1618_checked : box27686_21_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1606_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1618_run box27686_21_gram1618_left_eq box27686_21_gram1618_right_eq box27686_21_gram1619_checked box27686_21_gram1620_checked

def box27686_21_gram1606 : Tree 12 := .split 1 0x75a1 3 7 (77331724767431) box27686_21_gram1607 box27686_21_gram1618
theorem box27686_21_gram1606_checked : box27686_21_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1588_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1606_run box27686_21_gram1606_left_eq box27686_21_gram1606_right_eq box27686_21_gram1607_checked box27686_21_gram1618_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
