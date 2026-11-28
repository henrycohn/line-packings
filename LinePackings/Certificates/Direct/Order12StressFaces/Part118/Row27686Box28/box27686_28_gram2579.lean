module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2578_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_28_gram2579_run0 : Option (Grid 12) := box27686_28_gram2579_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2579_run0_eq : (box27686_28_gram2578_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_28_gram2579_run0 := by decide +kernel

private theorem box27686_28_gram2579_run : box27686_28_gram2578_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_28_gram2579_run0 :=
  box27686_28_gram2579_run0_eq

private def box27686_28_gram2579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2579_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2579_left : Option (Grid 12) := box27686_28_gram2579_leftRows.map Grid.ofRows
private theorem box27686_28_gram2579_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2579_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2579_left := by decide +kernel

private def box27686_28_gram2579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2579_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2579_right : Option (Grid 12) := box27686_28_gram2579_rightRows.map Grid.ofRows
private theorem box27686_28_gram2579_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2579_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2579_right := by decide +kernel

private def box27686_28_gram2580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2579_left.bind (run row27686Orientation.signs 12 0x984084a08073a051403184a787a3507375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2580_run0 : Option (Grid 12) := box27686_28_gram2580_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2580_run0_eq : (box27686_28_gram2579_left.bind (run row27686Orientation.signs 12 0x984084a08073a051403184a787a3507375a1a471a3717031)) = box27686_28_gram2580_run0 := by decide +kernel

private theorem box27686_28_gram2580_run : box27686_28_gram2579_left.bind (run row27686Orientation.signs 12 0x984084a08073a051403184a787a3507375a1a471a3717031) = box27686_28_gram2580_run0 :=
  box27686_28_gram2580_run0_eq

private def box27686_28_gram2580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2580_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2580_left : Option (Grid 12) := box27686_28_gram2580_leftRows.map Grid.ofRows
private theorem box27686_28_gram2580_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2580_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2580_left := by decide +kernel

private def box27686_28_gram2580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2580_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2580_right : Option (Grid 12) := box27686_28_gram2580_rightRows.map Grid.ofRows
private theorem box27686_28_gram2580_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2580_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2580_right := by decide +kernel

private def box27686_28_gram2581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2580_left.bind (run row27686Orientation.signs 16 0x81938073984084718193637221733270984087a384939143a371537143717031))).map Grid.toRows)
private def box27686_28_gram2581_run0 : Option (Grid 12) := box27686_28_gram2581_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2581_run0_eq : (box27686_28_gram2580_left.bind (run row27686Orientation.signs 16 0x81938073984084718193637221733270984087a384939143a371537143717031)) = box27686_28_gram2581_run0 := by decide +kernel

private theorem box27686_28_gram2581_run : box27686_28_gram2580_left.bind (run row27686Orientation.signs 16 0x81938073984084718193637221733270984087a384939143a371537143717031) = box27686_28_gram2581_run0 :=
  box27686_28_gram2581_run0_eq

private def box27686_28_gram2581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2581_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2581_left : Option (Grid 12) := box27686_28_gram2581_leftRows.map Grid.ofRows
private theorem box27686_28_gram2581_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2581_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2581_left := by decide +kernel

private def box27686_28_gram2581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2581_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2581_right : Option (Grid 12) := box27686_28_gram2581_rightRows.map Grid.ofRows
private theorem box27686_28_gram2581_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2581_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2581_right := by decide +kernel

private def box27686_28_gram2582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2581_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a595749783827387a195718741a6218621a940984061a58493819391738073a653635253719031403132a09174a9839783a27382735273a073984387a175a184a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2582_run0 : Option (Grid 12) := box27686_28_gram2582_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2582_run0_eq : (box27686_28_gram2581_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a595749783827387a195718741a6218621a940984061a58493819391738073a653635253719031403132a09174a9839783a27382735273a073984387a175a184a154a182a1a471a371a051)) = box27686_28_gram2582_run0 := by decide +kernel

private def box27686_28_gram2582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2582_run0.bind (run row27686Orientation.signs 10 0x826186b996b896a561a595749783827387a19571))).map Grid.toRows)
private def box27686_28_gram2582_run32 : Option (Grid 12) := box27686_28_gram2582_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2582_run32_eq : (box27686_28_gram2582_run0.bind (run row27686Orientation.signs 10 0x826186b996b896a561a595749783827387a19571)) = box27686_28_gram2582_run32 := by decide +kernel

private theorem box27686_28_gram2582_run : box27686_28_gram2581_left.bind (run row27686Orientation.signs 42 0x826186b996b896a561a595749783827387a195718741a6218621a940984061a58493819391738073a653635253719031403132a09174a9839783a27382735273a073984387a175a184a154a182a1a471a371a051) = box27686_28_gram2582_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b896a561a595749783827387a195718741a6218621a940984061a58493819391738073a653635253719031403132a09174a9839783a27382735273a073984387a175a184a154a182a1a471a371a051 box27686_28_gram2582_run0_eq (box27686_28_gram2582_run32_eq)

def box27686_28_gram2582 : Tree 12 := .close 42 0x826186b996b896a561a595749783827387a195718741a6218621a940984061a58493819391738073a653635253719031403132a09174a9839783a27382735273a073984387a175a184a154a182a1a471a371a051
private theorem box27686_28_gram2582_checked : box27686_28_gram2582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2581_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2582_run (by decide +kernel)

private def box27686_28_gram2583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2581_right.bind (run row27686Orientation.signs 32 0x98b696759671957186217621984096b861a598a397838273807387a184a1a6218621a940974061a5849381939783a2738273a65376539143904363525371403143a7a9835273a07387a175a1a471a371a0519840))).map Grid.toRows)
private def box27686_28_gram2583_run0 : Option (Grid 12) := box27686_28_gram2583_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2583_run0_eq : (box27686_28_gram2581_right.bind (run row27686Orientation.signs 32 0x98b696759671957186217621984096b861a598a397838273807387a184a1a6218621a940974061a5849381939783a2738273a65376539143904363525371403143a7a9835273a07387a175a1a471a371a0519840)) = box27686_28_gram2583_run0 := by decide +kernel

private def box27686_28_gram2583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2583_run0.bind (run row27686Orientation.signs 10 0x98b696759671957186217621984096b861a598a3))).map Grid.toRows)
private def box27686_28_gram2583_run32 : Option (Grid 12) := box27686_28_gram2583_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2583_run32_eq : (box27686_28_gram2583_run0.bind (run row27686Orientation.signs 10 0x98b696759671957186217621984096b861a598a3)) = box27686_28_gram2583_run32 := by decide +kernel

private theorem box27686_28_gram2583_run : box27686_28_gram2581_right.bind (run row27686Orientation.signs 42 0x98b696759671957186217621984096b861a598a397838273807387a184a1a6218621a940974061a5849381939783a2738273a65376539143904363525371403143a7a9835273a07387a175a1a471a371a0519840) = box27686_28_gram2583_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b696759671957186217621984096b861a598a397838273807387a184a1a6218621a940974061a5849381939783a2738273a65376539143904363525371403143a7a9835273a07387a175a1a471a371a0519840 box27686_28_gram2583_run0_eq (box27686_28_gram2583_run32_eq)

def box27686_28_gram2583 : Tree 12 := .close 42 0x98b696759671957186217621984096b861a598a397838273807387a184a1a6218621a940974061a5849381939783a2738273a65376539143904363525371403143a7a9835273a07387a175a1a471a371a0519840
private theorem box27686_28_gram2583_checked : box27686_28_gram2583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2581_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2583_run (by decide +kernel)

def box27686_28_gram2581 : Tree 12 := .split 16 0x81938073984084718193637221733270984087a384939143a371537143717031 1 10 (124597981196696) box27686_28_gram2582 box27686_28_gram2583
private theorem box27686_28_gram2581_checked : box27686_28_gram2581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2580_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2581_run box27686_28_gram2581_left_eq box27686_28_gram2581_right_eq box27686_28_gram2582_checked box27686_28_gram2583_checked

private def box27686_28_gram2584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2580_right.bind (run row27686Orientation.signs 20 0x8193217398439143637284a03270984043a78493a073807376536372a37153714371327170313270))).map Grid.toRows)
private def box27686_28_gram2584_run0 : Option (Grid 12) := box27686_28_gram2584_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2584_run0_eq : (box27686_28_gram2580_right.bind (run row27686Orientation.signs 20 0x8193217398439143637284a03270984043a78493a073807376536372a37153714371327170313270)) = box27686_28_gram2584_run0 := by decide +kernel

private theorem box27686_28_gram2584_run : box27686_28_gram2580_right.bind (run row27686Orientation.signs 20 0x8193217398439143637284a03270984043a78493a073807376536372a37153714371327170313270) = box27686_28_gram2584_run0 :=
  box27686_28_gram2584_run0_eq

private def box27686_28_gram2584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2584_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2584_left : Option (Grid 12) := box27686_28_gram2584_leftRows.map Grid.ofRows
private theorem box27686_28_gram2584_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2584_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2584_left := by decide +kernel

private def box27686_28_gram2584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2584_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2584_right : Option (Grid 12) := box27686_28_gram2584_rightRows.map Grid.ofRows
private theorem box27686_28_gram2584_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2584_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2584_right := by decide +kernel

private def box27686_28_gram2585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2584_left.bind (run row27686Orientation.signs 32 0x805385628261862121a086b996b896a561a59574978385738273984387a184a19571a0515031a6218621a94061a58193a273827352739173a6536352537197319031403132a043a79174a9839783527387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2585_run0 : Option (Grid 12) := box27686_28_gram2585_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2585_run0_eq : (box27686_28_gram2584_left.bind (run row27686Orientation.signs 32 0x805385628261862121a086b996b896a561a59574978385738273984387a184a19571a0515031a6218621a94061a58193a273827352739173a6536352537197319031403132a043a79174a9839783527387a175a154a182a1a471a371a051)) = box27686_28_gram2585_run0 := by decide +kernel

private def box27686_28_gram2585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2585_run0.bind (run row27686Orientation.signs 15 0x805385628261862121a086b996b896a561a59574978385738273984387a1))).map Grid.toRows)
private def box27686_28_gram2585_run32 : Option (Grid 12) := box27686_28_gram2585_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2585_run32_eq : (box27686_28_gram2585_run0.bind (run row27686Orientation.signs 15 0x805385628261862121a086b996b896a561a59574978385738273984387a1)) = box27686_28_gram2585_run32 := by decide +kernel

private theorem box27686_28_gram2585_run : box27686_28_gram2584_left.bind (run row27686Orientation.signs 47 0x805385628261862121a086b996b896a561a59574978385738273984387a184a19571a0515031a6218621a94061a58193a273827352739173a6536352537197319031403132a043a79174a9839783527387a175a154a182a1a471a371a051) = box27686_28_gram2585_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x805385628261862121a086b996b896a561a59574978385738273984387a184a19571a0515031a6218621a94061a58193a273827352739173a6536352537197319031403132a043a79174a9839783527387a175a154a182a1a471a371a051 box27686_28_gram2585_run0_eq (box27686_28_gram2585_run32_eq)

def box27686_28_gram2585 : Tree 12 := .close 47 0x805385628261862121a086b996b896a561a59574978385738273984387a184a19571a0515031a6218621a94061a58193a273827352739173a6536352537197319031403132a043a79174a9839783527387a175a154a182a1a471a371a051
private theorem box27686_28_gram2585_checked : box27686_28_gram2585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2584_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2585_run (by decide +kernel)

private def box27686_28_gram2586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2584_right.bind (run row27686Orientation.signs 32 0x98b6967597839671957187418621762121a0984096b861a59783827380737653984387a184a1a0515031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2586_run0 : Option (Grid 12) := box27686_28_gram2586_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2586_run0_eq : (box27686_28_gram2584_right.bind (run row27686Orientation.signs 32 0x98b6967597839671957187418621762121a0984096b861a59783827380737653984387a184a1a0515031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a182a1a471a371a051)) = box27686_28_gram2586_run0 := by decide +kernel

private def box27686_28_gram2586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2586_run0.bind (run row27686Orientation.signs 12 0x98b6967597839671957187418621762121a0984096b861a5))).map Grid.toRows)
private def box27686_28_gram2586_run32 : Option (Grid 12) := box27686_28_gram2586_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2586_run32_eq : (box27686_28_gram2586_run0.bind (run row27686Orientation.signs 12 0x98b6967597839671957187418621762121a0984096b861a5)) = box27686_28_gram2586_run32 := by decide +kernel

private theorem box27686_28_gram2586_run : box27686_28_gram2584_right.bind (run row27686Orientation.signs 44 0x98b6967597839671957187418621762121a0984096b861a59783827380737653984387a184a1a0515031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a182a1a471a371a051) = box27686_28_gram2586_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967597839671957187418621762121a0984096b861a59783827380737653984387a184a1a0515031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a182a1a471a371a051 box27686_28_gram2586_run0_eq (box27686_28_gram2586_run32_eq)

def box27686_28_gram2586 : Tree 12 := .close 44 0x98b6967597839671957187418621762121a0984096b861a59783827380737653984387a184a1a0515031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a182a1a471a371a051
private theorem box27686_28_gram2586_checked : box27686_28_gram2586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2584_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2586_run (by decide +kernel)

def box27686_28_gram2584 : Tree 12 := .split 20 0x8193217398439143637284a03270984043a78493a073807376536372a37153714371327170313270 1 10 (124597981196696) box27686_28_gram2585 box27686_28_gram2586
private theorem box27686_28_gram2584_checked : box27686_28_gram2584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2580_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2584_run box27686_28_gram2584_left_eq box27686_28_gram2584_right_eq box27686_28_gram2585_checked box27686_28_gram2586_checked

def box27686_28_gram2580 : Tree 12 := .split 12 0x984084a08073a051403184a787a3507375a1a471a3717031 3 7 (73883828969325) box27686_28_gram2581 box27686_28_gram2584
private theorem box27686_28_gram2580_checked : box27686_28_gram2580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2579_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2580_run box27686_28_gram2580_left_eq box27686_28_gram2580_right_eq box27686_28_gram2581_checked box27686_28_gram2584_checked

private def box27686_28_gram2587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2579_right.bind (run row27686Orientation.signs 8 0x5073403187a375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2587_run0 : Option (Grid 12) := box27686_28_gram2587_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2587_run0_eq : (box27686_28_gram2579_right.bind (run row27686Orientation.signs 8 0x5073403187a375a1a471a37143717031)) = box27686_28_gram2587_run0 := by decide +kernel

private theorem box27686_28_gram2587_run : box27686_28_gram2579_right.bind (run row27686Orientation.signs 8 0x5073403187a375a1a471a37143717031) = box27686_28_gram2587_run0 :=
  box27686_28_gram2587_run0_eq

private def box27686_28_gram2587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2587_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2587_left : Option (Grid 12) := box27686_28_gram2587_leftRows.map Grid.ofRows
private theorem box27686_28_gram2587_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2587_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2587_left := by decide +kernel

private def box27686_28_gram2587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2587_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2587_right : Option (Grid 12) := box27686_28_gram2587_rightRows.map Grid.ofRows
private theorem box27686_28_gram2587_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2587_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2587_right := by decide +kernel

private def box27686_28_gram2588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2587_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617596718621762161a5a62161a5a621984061a58471a62161a58273807387a1a62161a58193a6537653984363528471973184a084938193a27352732173807391439043637240313270984084a743a787a3a073807376536372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2588_run0 : Option (Grid 12) := box27686_28_gram2588_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2588_run0_eq : (box27686_28_gram2587_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617596718621762161a5a62161a5a621984061a58471a62161a58273807387a1a62161a58193a6537653984363528471973184a084938193a27352732173807391439043637240313270984084a743a787a3a073807376536372a3715371437170313270)) = box27686_28_gram2588_run0 := by decide +kernel

private def box27686_28_gram2588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2588_run0.bind (run row27686Orientation.signs 24 0x98b696718621762186b996b8617596718621762161a5a62161a5a621984061a58471a62161a58273807387a1a62161a5))).map Grid.toRows)
private def box27686_28_gram2588_run32 : Option (Grid 12) := box27686_28_gram2588_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2588_run32_eq : (box27686_28_gram2588_run0.bind (run row27686Orientation.signs 24 0x98b696718621762186b996b8617596718621762161a5a62161a5a621984061a58471a62161a58273807387a1a62161a5)) = box27686_28_gram2588_run32 := by decide +kernel

private theorem box27686_28_gram2588_run : box27686_28_gram2587_left.bind (run row27686Orientation.signs 56 0x98b696718621762186b996b8617596718621762161a5a62161a5a621984061a58471a62161a58273807387a1a62161a58193a6537653984363528471973184a084938193a27352732173807391439043637240313270984084a743a787a3a073807376536372a3715371437170313270) = box27686_28_gram2588_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b696718621762186b996b8617596718621762161a5a62161a5a621984061a58471a62161a58273807387a1a62161a58193a6537653984363528471973184a084938193a27352732173807391439043637240313270984084a743a787a3a073807376536372a3715371437170313270 box27686_28_gram2588_run0_eq (box27686_28_gram2588_run32_eq)

def box27686_28_gram2588 : Tree 12 := .close 56 0x98b696718621762186b996b8617596718621762161a5a62161a5a621984061a58471a62161a58273807387a1a62161a58193a6537653984363528471973184a084938193a27352732173807391439043637240313270984084a743a787a3a073807376536372a3715371437170313270
private theorem box27686_28_gram2588_checked : box27686_28_gram2588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2587_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2588_run (by decide +kernel)

private def box27686_28_gram2589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2587_right.bind (run row27686Orientation.signs 21 0x98408471637284938193217380739143403184a03270984084a743a787a3a0738073a072a37153717031))).map Grid.toRows)
private def box27686_28_gram2589_run0 : Option (Grid 12) := box27686_28_gram2589_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2589_run0_eq : (box27686_28_gram2587_right.bind (run row27686Orientation.signs 21 0x98408471637284938193217380739143403184a03270984084a743a787a3a0738073a072a37153717031)) = box27686_28_gram2589_run0 := by decide +kernel

private theorem box27686_28_gram2589_run : box27686_28_gram2587_right.bind (run row27686Orientation.signs 21 0x98408471637284938193217380739143403184a03270984084a743a787a3a0738073a072a37153717031) = box27686_28_gram2589_run0 :=
  box27686_28_gram2589_run0_eq

private def box27686_28_gram2589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2589_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2589_left : Option (Grid 12) := box27686_28_gram2589_leftRows.map Grid.ofRows
private theorem box27686_28_gram2589_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2589_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2589_left := by decide +kernel

private def box27686_28_gram2589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2589_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2589_right : Option (Grid 12) := box27686_28_gram2589_rightRows.map Grid.ofRows
private theorem box27686_28_gram2589_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2589_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2589_right := by decide +kernel

private def box27686_28_gram2590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2589_left.bind (run row27686Orientation.signs 27 0x826186b996b896756175978396719571973186217621984061a5a65376539143904363528471537143a78273527387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram2590_run0 : Option (Grid 12) := box27686_28_gram2590_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2590_run0_eq : (box27686_28_gram2589_left.bind (run row27686Orientation.signs 27 0x826186b996b896756175978396719571973186217621984061a5a65376539143904363528471537143a78273527387a175a1a471a371)) = box27686_28_gram2590_run0 := by decide +kernel

private theorem box27686_28_gram2590_run : box27686_28_gram2589_left.bind (run row27686Orientation.signs 27 0x826186b996b896756175978396719571973186217621984061a5a65376539143904363528471537143a78273527387a175a1a471a371) = box27686_28_gram2590_run0 :=
  box27686_28_gram2590_run0_eq

def box27686_28_gram2590 : Tree 12 := .close 27 0x826186b996b896756175978396719571973186217621984061a5a65376539143904363528471537143a78273527387a175a1a471a371
private theorem box27686_28_gram2590_checked : box27686_28_gram2590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2589_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2590_run (by decide +kernel)

private def box27686_28_gram2591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2589_right.bind (run row27686Orientation.signs 32 0x826121a086b996b89675617598a39783827387a196719571a05195419731503186217621a94061a58193a2738273a65376539143904363525371403132a043a75273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2591_run0 : Option (Grid 12) := box27686_28_gram2591_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2591_run0_eq : (box27686_28_gram2589_right.bind (run row27686Orientation.signs 32 0x826121a086b996b89675617598a39783827387a196719571a05195419731503186217621a94061a58193a2738273a65376539143904363525371403132a043a75273a07387a175a154a182a1a471a371)) = box27686_28_gram2591_run0 := by decide +kernel

private def box27686_28_gram2591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2591_run0.bind (run row27686Orientation.signs 8 0x826121a086b996b89675617598a39783))).map Grid.toRows)
private def box27686_28_gram2591_run32 : Option (Grid 12) := box27686_28_gram2591_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2591_run32_eq : (box27686_28_gram2591_run0.bind (run row27686Orientation.signs 8 0x826121a086b996b89675617598a39783)) = box27686_28_gram2591_run32 := by decide +kernel

private theorem box27686_28_gram2591_run : box27686_28_gram2589_right.bind (run row27686Orientation.signs 40 0x826121a086b996b89675617598a39783827387a196719571a05195419731503186217621a94061a58193a2738273a65376539143904363525371403132a043a75273a07387a175a154a182a1a471a371) = box27686_28_gram2591_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826121a086b996b89675617598a39783827387a196719571a05195419731503186217621a94061a58193a2738273a65376539143904363525371403132a043a75273a07387a175a154a182a1a471a371 box27686_28_gram2591_run0_eq (box27686_28_gram2591_run32_eq)

def box27686_28_gram2591 : Tree 12 := .close 40 0x826121a086b996b89675617598a39783827387a196719571a05195419731503186217621a94061a58193a2738273a65376539143904363525371403132a043a75273a07387a175a154a182a1a471a371
private theorem box27686_28_gram2591_checked : box27686_28_gram2591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2589_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2591_run (by decide +kernel)

def box27686_28_gram2589 : Tree 12 := .split 21 0x98408471637284938193217380739143403184a03270984084a743a787a3a0738073a072a37153717031 1 10 (124597981196696) box27686_28_gram2590 box27686_28_gram2591
private theorem box27686_28_gram2589_checked : box27686_28_gram2589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2587_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2589_run box27686_28_gram2589_left_eq box27686_28_gram2589_right_eq box27686_28_gram2590_checked box27686_28_gram2591_checked

def box27686_28_gram2587 : Tree 12 := .split 8 0x5073403187a375a1a471a37143717031 3 7 (73883828969325) box27686_28_gram2588 box27686_28_gram2589
private theorem box27686_28_gram2587_checked : box27686_28_gram2587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2579_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2587_run box27686_28_gram2587_left_eq box27686_28_gram2587_right_eq box27686_28_gram2588_checked box27686_28_gram2589_checked

def box27686_28_gram2579 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-62104447762052) box27686_28_gram2580 box27686_28_gram2587
theorem box27686_28_gram2579_checked : box27686_28_gram2579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2578_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2579_run box27686_28_gram2579_left_eq box27686_28_gram2579_right_eq box27686_28_gram2580_checked box27686_28_gram2587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
