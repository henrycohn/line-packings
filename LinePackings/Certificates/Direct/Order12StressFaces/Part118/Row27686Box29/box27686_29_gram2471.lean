module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2470_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371))).map Grid.toRows)
private def box27686_29_gram2471_run0 : Option (Grid 12) := box27686_29_gram2471_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2471_run0_eq : (box27686_29_gram2470_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371)) = box27686_29_gram2471_run0 := by decide +kernel

private theorem box27686_29_gram2471_run : box27686_29_gram2470_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371) = box27686_29_gram2471_run0 :=
  box27686_29_gram2471_run0_eq

private def box27686_29_gram2471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2471_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2471_left : Option (Grid 12) := box27686_29_gram2471_leftRows.map Grid.ofRows
private theorem box27686_29_gram2471_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2471_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2471_left := by decide +kernel

private def box27686_29_gram2471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2471_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2471_right : Option (Grid 12) := box27686_29_gram2471_rightRows.map Grid.ofRows
private theorem box27686_29_gram2471_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2471_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2471_right := by decide +kernel

private def box27686_29_gram2472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2471_left.bind (run row27686Orientation.signs 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2472_run0 : Option (Grid 12) := box27686_29_gram2472_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2472_run0_eq : (box27686_29_gram2471_left.bind (run row27686Orientation.signs 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031)) = box27686_29_gram2472_run0 := by decide +kernel

private theorem box27686_29_gram2472_run : box27686_29_gram2471_left.bind (run row27686Orientation.signs 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031) = box27686_29_gram2472_run0 :=
  box27686_29_gram2472_run0_eq

private def box27686_29_gram2472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2472_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2472_left : Option (Grid 12) := box27686_29_gram2472_leftRows.map Grid.ofRows
private theorem box27686_29_gram2472_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2472_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2472_left := by decide +kernel

private def box27686_29_gram2472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2472_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2472_right : Option (Grid 12) := box27686_29_gram2472_rightRows.map Grid.ofRows
private theorem box27686_29_gram2472_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2472_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2472_right := by decide +kernel

private def box27686_29_gram2473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2472_left.bind (run row27686Orientation.signs 32 0x409898b698a3a983a3829671847182618621762186b996b861a581939671a62186217621984061a581938273807387a18471a621984061a581938471a621a94098409740914061a59783a27381732173a0738073a65376539043635284714031327087a38493527381739143a37153714371973170313270))).map Grid.toRows)
private def box27686_29_gram2473_run0 : Option (Grid 12) := box27686_29_gram2473_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2473_run0_eq : (box27686_29_gram2472_left.bind (run row27686Orientation.signs 32 0x409898b698a3a983a3829671847182618621762186b996b861a581939671a62186217621984061a581938273807387a18471a621984061a581938471a621a94098409740914061a59783a27381732173a0738073a65376539043635284714031327087a38493527381739143a37153714371973170313270)) = box27686_29_gram2473_run0 := by decide +kernel

private def box27686_29_gram2473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2473_run0.bind (run row27686Orientation.signs 28 0x409898b698a3a983a3829671847182618621762186b996b861a581939671a62186217621984061a581938273807387a18471a621984061a5))).map Grid.toRows)
private def box27686_29_gram2473_run32 : Option (Grid 12) := box27686_29_gram2473_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2473_run32_eq : (box27686_29_gram2473_run0.bind (run row27686Orientation.signs 28 0x409898b698a3a983a3829671847182618621762186b996b861a581939671a62186217621984061a581938273807387a18471a621984061a5)) = box27686_29_gram2473_run32 := by decide +kernel

private theorem box27686_29_gram2473_run : box27686_29_gram2472_left.bind (run row27686Orientation.signs 60 0x409898b698a3a983a3829671847182618621762186b996b861a581939671a62186217621984061a581938273807387a18471a621984061a581938471a621a94098409740914061a59783a27381732173a0738073a65376539043635284714031327087a38493527381739143a37153714371973170313270) = box27686_29_gram2473_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x409898b698a3a983a3829671847182618621762186b996b861a581939671a62186217621984061a581938273807387a18471a621984061a581938471a621a94098409740914061a59783a27381732173a0738073a65376539043635284714031327087a38493527381739143a37153714371973170313270 box27686_29_gram2473_run0_eq (box27686_29_gram2473_run32_eq)

def box27686_29_gram2473 : Tree 12 := .close 60 0x409898b698a3a983a3829671847182618621762186b996b861a581939671a62186217621984061a581938273807387a18471a621984061a581938471a621a94098409740914061a59783a27381732173a0738073a65376539043635284714031327087a38493527381739143a37153714371973170313270
private theorem box27686_29_gram2473_checked : box27686_29_gram2473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2472_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2473_run (by decide +kernel)

private def box27686_29_gram2474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2472_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b86175978396718621762161a5819382737692a62196b861a598a3a6218621984061a587a18471a62161a592a381938273a62192a0a94098409740914061a5a27321738073a653635284719731403184a0327087a38493a9835273a073807391439043a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2474_run0 : Option (Grid 12) := box27686_29_gram2474_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2474_run0_eq : (box27686_29_gram2472_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b86175978396718621762161a5819382737692a62196b861a598a3a6218621984061a587a18471a62161a592a381938273a62192a0a94098409740914061a5a27321738073a653635284719731403184a0327087a38493a9835273a073807391439043a3715371437170313270)) = box27686_29_gram2474_run0 := by decide +kernel

private def box27686_29_gram2474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2474_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b696718621762186b996b86175978396718621762161a5819382737692a62196b861a598a3a6218621984061a587a18471a62161a592a3))).map Grid.toRows)
private def box27686_29_gram2474_run32 : Option (Grid 12) := box27686_29_gram2474_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2474_run32_eq : (box27686_29_gram2474_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b696718621762186b996b86175978396718621762161a5819382737692a62196b861a598a3a6218621984061a587a18471a62161a592a3)) = box27686_29_gram2474_run32 := by decide +kernel

private theorem box27686_29_gram2474_run : box27686_29_gram2472_right.bind (run row27686Orientation.signs 63 0x63b996b8b39898b696718621762186b996b86175978396718621762161a5819382737692a62196b861a598a3a6218621984061a587a18471a62161a592a381938273a62192a0a94098409740914061a5a27321738073a653635284719731403184a0327087a38493a9835273a073807391439043a3715371437170313270) = box27686_29_gram2474_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b39898b696718621762186b996b86175978396718621762161a5819382737692a62196b861a598a3a6218621984061a587a18471a62161a592a381938273a62192a0a94098409740914061a5a27321738073a653635284719731403184a0327087a38493a9835273a073807391439043a3715371437170313270 box27686_29_gram2474_run0_eq (box27686_29_gram2474_run32_eq)

def box27686_29_gram2474 : Tree 12 := .close 63 0x63b996b8b39898b696718621762186b996b86175978396718621762161a5819382737692a62196b861a598a3a6218621984061a587a18471a62161a592a381938273a62192a0a94098409740914061a5a27321738073a653635284719731403184a0327087a38493a9835273a073807391439043a3715371437170313270
private theorem box27686_29_gram2474_checked : box27686_29_gram2474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2472_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2474_run (by decide +kernel)

def box27686_29_gram2472 : Tree 12 := .split 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031 3 7 (50748420181868) box27686_29_gram2473 box27686_29_gram2474
private theorem box27686_29_gram2472_checked : box27686_29_gram2472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2471_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2472_run box27686_29_gram2472_left_eq box27686_29_gram2472_right_eq box27686_29_gram2473_checked box27686_29_gram2474_checked

private def box27686_29_gram2475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2471_right.bind (run row27686Orientation.signs 12 0x70515073637253714031327043a787a375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2475_run0 : Option (Grid 12) := box27686_29_gram2475_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2475_run0_eq : (box27686_29_gram2471_right.bind (run row27686Orientation.signs 12 0x70515073637253714031327043a787a375a1a471a3717031)) = box27686_29_gram2475_run0 := by decide +kernel

private theorem box27686_29_gram2475_run : box27686_29_gram2471_right.bind (run row27686Orientation.signs 12 0x70515073637253714031327043a787a375a1a471a3717031) = box27686_29_gram2475_run0 :=
  box27686_29_gram2475_run0_eq

private def box27686_29_gram2475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2475_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2475_left : Option (Grid 12) := box27686_29_gram2475_leftRows.map Grid.ofRows
private theorem box27686_29_gram2475_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2475_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2475_left := by decide +kernel

private def box27686_29_gram2475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2475_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2475_right : Option (Grid 12) := box27686_29_gram2475_rightRows.map Grid.ofRows
private theorem box27686_29_gram2475_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2475_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2475_right := by decide +kernel

private def box27686_29_gram2476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2475_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b861a59671a6218621762198406175827381738073635287a1847197317621914084a761a58493a273527381732173a653765391439043635287a140313270984084a743a787a352738073a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2476_run0 : Option (Grid 12) := box27686_29_gram2476_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2476_run0_eq : (box27686_29_gram2475_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b861a59671a6218621762198406175827381738073635287a1847197317621914084a761a58493a273527381732173a653765391439043635287a140313270984084a743a787a352738073a3715371437170313270)) = box27686_29_gram2476_run0 := by decide +kernel

private def box27686_29_gram2476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2476_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b696718621762186b996b861a59671a6218621762198406175827381738073))).map Grid.toRows)
private def box27686_29_gram2476_run32 : Option (Grid 12) := box27686_29_gram2476_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2476_run32_eq : (box27686_29_gram2476_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b696718621762186b996b861a59671a6218621762198406175827381738073)) = box27686_29_gram2476_run32 := by decide +kernel

private theorem box27686_29_gram2476_run : box27686_29_gram2475_left.bind (run row27686Orientation.signs 51 0x63b996b8b39898b696718621762186b996b861a59671a6218621762198406175827381738073635287a1847197317621914084a761a58493a273527381732173a653765391439043635287a140313270984084a743a787a352738073a3715371437170313270) = box27686_29_gram2476_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b696718621762186b996b861a59671a6218621762198406175827381738073635287a1847197317621914084a761a58493a273527381732173a653765391439043635287a140313270984084a743a787a352738073a3715371437170313270 box27686_29_gram2476_run0_eq (box27686_29_gram2476_run32_eq)

def box27686_29_gram2476 : Tree 12 := .close 51 0x63b996b8b39898b696718621762186b996b861a59671a6218621762198406175827381738073635287a1847197317621914084a761a58493a273527381732173a653765391439043635287a140313270984084a743a787a352738073a3715371437170313270
private theorem box27686_29_gram2476_checked : box27686_29_gram2476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2475_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2476_run (by decide +kernel)

private def box27686_29_gram2477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2475_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b8617596718621762198406175827384719731762184a761a58493817321738073a653765391439043635287a13270984084a743a787a352738073a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2477_run0 : Option (Grid 12) := box27686_29_gram2477_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2477_run0_eq : (box27686_29_gram2475_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b8617596718621762198406175827384719731762184a761a58493817321738073a653765391439043635287a13270984084a743a787a352738073a3715371437170313270)) = box27686_29_gram2477_run0 := by decide +kernel

private def box27686_29_gram2477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2477_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6967186217621632186b996b861759671))).map Grid.toRows)
private def box27686_29_gram2477_run32 : Option (Grid 12) := box27686_29_gram2477_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2477_run32_eq : (box27686_29_gram2477_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6967186217621632186b996b861759671)) = box27686_29_gram2477_run32 := by decide +kernel

private theorem box27686_29_gram2477_run : box27686_29_gram2475_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b6967186217621632186b996b8617596718621762198406175827384719731762184a761a58493817321738073a653765391439043635287a13270984084a743a787a352738073a3715371437170313270) = box27686_29_gram2477_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b6967186217621632186b996b8617596718621762198406175827384719731762184a761a58493817321738073a653765391439043635287a13270984084a743a787a352738073a3715371437170313270 box27686_29_gram2477_run0_eq (box27686_29_gram2477_run32_eq)

def box27686_29_gram2477 : Tree 12 := .close 44 0x63b996b8b39898b6967186217621632186b996b8617596718621762198406175827384719731762184a761a58493817321738073a653765391439043635287a13270984084a743a787a352738073a3715371437170313270
private theorem box27686_29_gram2477_checked : box27686_29_gram2477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2475_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2477_run (by decide +kernel)

def box27686_29_gram2475 : Tree 12 := .split 12 0x70515073637253714031327043a787a375a1a471a3717031 3 7 (50748420181868) box27686_29_gram2476 box27686_29_gram2477
private theorem box27686_29_gram2475_checked : box27686_29_gram2475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2471_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2475_run box27686_29_gram2475_left_eq box27686_29_gram2475_right_eq box27686_29_gram2476_checked box27686_29_gram2477_checked

def box27686_29_gram2471 : Tree 12 := .split 4 0x43a787a1a471a371 1 7 (-62419363790849) box27686_29_gram2472 box27686_29_gram2475
theorem box27686_29_gram2471_checked : box27686_29_gram2471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2470_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2471_run box27686_29_gram2471_left_eq box27686_29_gram2471_right_eq box27686_29_gram2472_checked box27686_29_gram2475_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
