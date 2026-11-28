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
private theorem box27686_29_gram2636_run : box27686_29_gram2616_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2616_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2616_right

private def box27686_29_gram2636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2616_right 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2636_left : Option (Grid 12) := box27686_29_gram2636_leftRows.map Grid.ofRows
private theorem box27686_29_gram2636_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2616_right 0 0 1 7 (-62419363790849) false = box27686_29_gram2636_left := by decide +kernel

private def box27686_29_gram2636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2616_right 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2636_right : Option (Grid 12) := box27686_29_gram2636_rightRows.map Grid.ofRows
private theorem box27686_29_gram2636_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2616_right 0 0 1 7 (-62419363790849) true = box27686_29_gram2636_right := by decide +kernel

private def box27686_29_gram2637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2636_left.bind (run row27686Orientation.signs 7 0x63723270a675507375a1a4717031))).map Grid.toRows)
private def box27686_29_gram2637_run0 : Option (Grid 12) := box27686_29_gram2637_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2637_run0_eq : (box27686_29_gram2636_left.bind (run row27686Orientation.signs 7 0x63723270a675507375a1a4717031)) = box27686_29_gram2637_run0 := by decide +kernel

private theorem box27686_29_gram2637_run : box27686_29_gram2636_left.bind (run row27686Orientation.signs 7 0x63723270a675507375a1a4717031) = box27686_29_gram2637_run0 :=
  box27686_29_gram2637_run0_eq

private def box27686_29_gram2637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2637_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2637_left : Option (Grid 12) := box27686_29_gram2637_leftRows.map Grid.ofRows
private theorem box27686_29_gram2637_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2637_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2637_left := by decide +kernel

private def box27686_29_gram2637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2637_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2637_right : Option (Grid 12) := box27686_29_gram2637_rightRows.map Grid.ofRows
private theorem box27686_29_gram2637_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2637_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2637_right := by decide +kernel

private def box27686_29_gram2638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2637_left.bind (run row27686Orientation.signs 32 0x8691986186b996b898b686b996b898b696718621762186b998b661a59671a621862186b998b661a59671a6218621762186b961a59671a621762121a7617597a3a2738273762132a0a9409840974061a521738073a653765391439043635287a18471a05150314031327084a743a787a381a35273a072a3715371973170313270))).map Grid.toRows)
private def box27686_29_gram2638_run0 : Option (Grid 12) := box27686_29_gram2638_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2638_run0_eq : (box27686_29_gram2637_left.bind (run row27686Orientation.signs 32 0x8691986186b996b898b686b996b898b696718621762186b998b661a59671a621862186b998b661a59671a6218621762186b961a59671a621762121a7617597a3a2738273762132a0a9409840974061a521738073a653765391439043635287a18471a05150314031327084a743a787a381a35273a072a3715371973170313270)) = box27686_29_gram2638_run0 := by decide +kernel

private def box27686_29_gram2638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2638_run0.bind (run row27686Orientation.signs 32 0x8691986186b996b898b686b996b898b696718621762186b998b661a59671a621862186b998b661a59671a6218621762186b961a59671a621762121a7617597a3))).map Grid.toRows)
private def box27686_29_gram2638_run32 : Option (Grid 12) := box27686_29_gram2638_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2638_run32_eq : (box27686_29_gram2638_run0.bind (run row27686Orientation.signs 32 0x8691986186b996b898b686b996b898b696718621762186b998b661a59671a621862186b998b661a59671a6218621762186b961a59671a621762121a7617597a3)) = box27686_29_gram2638_run32 := by decide +kernel

private theorem box27686_29_gram2638_run : box27686_29_gram2637_left.bind (run row27686Orientation.signs 64 0x8691986186b996b898b686b996b898b696718621762186b998b661a59671a621862186b998b661a59671a6218621762186b961a59671a621762121a7617597a3a2738273762132a0a9409840974061a521738073a653765391439043635287a18471a05150314031327084a743a787a381a35273a072a3715371973170313270) = box27686_29_gram2638_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x8691986186b996b898b686b996b898b696718621762186b998b661a59671a621862186b998b661a59671a6218621762186b961a59671a621762121a7617597a3a2738273762132a0a9409840974061a521738073a653765391439043635287a18471a05150314031327084a743a787a381a35273a072a3715371973170313270 box27686_29_gram2638_run0_eq (box27686_29_gram2638_run32_eq)

def box27686_29_gram2638 : Tree 12 := .close 64 0x8691986186b996b898b686b996b898b696718621762186b998b661a59671a621862186b998b661a59671a6218621762186b961a59671a621762121a7617597a3a2738273762132a0a9409840974061a521738073a653765391439043635287a18471a05150314031327084a743a787a381a35273a072a3715371973170313270
private theorem box27686_29_gram2638_checked : box27686_29_gram2638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2637_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2638_run (by decide +kernel)

private def box27686_29_gram2639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2637_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1a62161758193957176219840974084a721a761a5a273827321738073a653765391439043635287a14031327043a732a787a381a35273a3715371973170313270))).map Grid.toRows)
private def box27686_29_gram2639_run0 : Option (Grid 12) := box27686_29_gram2639_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2639_run0_eq : (box27686_29_gram2637_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1a62161758193957176219840974084a721a761a5a273827321738073a653765391439043635287a14031327043a732a787a381a35273a3715371973170313270)) = box27686_29_gram2639_run0 := by decide +kernel

private def box27686_29_gram2639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2639_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1))).map Grid.toRows)
private def box27686_29_gram2639_run32 : Option (Grid 12) := box27686_29_gram2639_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2639_run32_eq : (box27686_29_gram2639_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1)) = box27686_29_gram2639_run32 := by decide +kernel

private def box27686_29_gram2639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2639_run32.bind (run row27686Orientation.signs 23 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a621))).map Grid.toRows)
private def box27686_29_gram2639_run64 : Option (Grid 12) := box27686_29_gram2639_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2639_run64_eq : (box27686_29_gram2639_run32.bind (run row27686Orientation.signs 23 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a621)) = box27686_29_gram2639_run64 := by decide +kernel

private theorem box27686_29_gram2639_run : box27686_29_gram2637_right.bind (run row27686Orientation.signs 87 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1a62161758193957176219840974084a721a761a5a273827321738073a653765391439043635287a14031327043a732a787a381a35273a3715371973170313270) = box27686_29_gram2639_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1a62161758193957176219840974084a721a761a5a273827321738073a653765391439043635287a14031327043a732a787a381a35273a3715371973170313270 box27686_29_gram2639_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1 box27686_29_gram2639_run32_eq (box27686_29_gram2639_run64_eq))

private def box27686_29_gram2639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2639_run64 0 0 1 10 (158703775689130) false).map Grid.toRows)
private def box27686_29_gram2639_left : Option (Grid 12) := box27686_29_gram2639_leftRows.map Grid.ofRows
private theorem box27686_29_gram2639_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2639_run64 0 0 1 10 (158703775689130) false = box27686_29_gram2639_left := by decide +kernel

private def box27686_29_gram2639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2639_run64 0 0 1 10 (158703775689130) true).map Grid.toRows)
private def box27686_29_gram2639_right : Option (Grid 12) := box27686_29_gram2639_rightRows.map Grid.ofRows
private theorem box27686_29_gram2639_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2639_run64 0 0 1 10 (158703775689130) true = box27686_29_gram2639_right := by decide +kernel

private def box27686_29_gram2640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2639_left.bind (run row27686Orientation.signs 3 0x9765763275a1))).map Grid.toRows)
private def box27686_29_gram2640_run0 : Option (Grid 12) := box27686_29_gram2640_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2640_run0_eq : (box27686_29_gram2639_left.bind (run row27686Orientation.signs 3 0x9765763275a1)) = box27686_29_gram2640_run0 := by decide +kernel

private theorem box27686_29_gram2640_run : box27686_29_gram2639_left.bind (run row27686Orientation.signs 3 0x9765763275a1) = box27686_29_gram2640_run0 :=
  box27686_29_gram2640_run0_eq

def box27686_29_gram2640 : Tree 12 := .close 3 0x9765763275a1
private theorem box27686_29_gram2640_checked : box27686_29_gram2640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2639_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2640_run (by decide +kernel)

private def box27686_29_gram2641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2639_right.bind (run row27686Orientation.signs 8 0xa165619491646493a673763263716431))).map Grid.toRows)
private def box27686_29_gram2641_run0 : Option (Grid 12) := box27686_29_gram2641_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2641_run0_eq : (box27686_29_gram2639_right.bind (run row27686Orientation.signs 8 0xa165619491646493a673763263716431)) = box27686_29_gram2641_run0 := by decide +kernel

private theorem box27686_29_gram2641_run : box27686_29_gram2639_right.bind (run row27686Orientation.signs 8 0xa165619491646493a673763263716431) = box27686_29_gram2641_run0 :=
  box27686_29_gram2641_run0_eq

def box27686_29_gram2641 : Tree 12 := .close 8 0xa165619491646493a673763263716431
private theorem box27686_29_gram2641_checked : box27686_29_gram2641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2639_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2641_run (by decide +kernel)

def box27686_29_gram2639 : Tree 12 := .split 87 0x63b996b8b39898b686b996b898b686b996b898b686b996b898b6967186217621984086b998b661a580739671a6218621762186b998b661a5819396716471a62186217621984086b984a798b661a587a19671a6218621762186b961a581939671a6217621984084a761a5807387a1a62161758193957176219840974084a721a761a5a273827321738073a653765391439043635287a14031327043a732a787a381a35273a3715371973170313270 1 10 (158703775689130) box27686_29_gram2640 box27686_29_gram2641
private theorem box27686_29_gram2639_checked : box27686_29_gram2639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2637_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2639_run box27686_29_gram2639_left_eq box27686_29_gram2639_right_eq box27686_29_gram2640_checked box27686_29_gram2641_checked

def box27686_29_gram2637 : Tree 12 := .split 7 0x63723270a675507375a1a4717031 3 7 (62495161038212) box27686_29_gram2638 box27686_29_gram2639
private theorem box27686_29_gram2637_checked : box27686_29_gram2637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2636_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2637_run box27686_29_gram2637_left_eq box27686_29_gram2637_right_eq box27686_29_gram2638_checked box27686_29_gram2639_checked

private def box27686_29_gram2642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2636_right.bind (run row27686Orientation.signs 32 0x61a5a62161a52173a62121a761a5a273a62132a0a94061a5a62121a761a5a273217332a0a27332a0a27350736372a0314031327032a7a67587a3a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2642_run0 : Option (Grid 12) := box27686_29_gram2642_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2642_run0_eq : (box27686_29_gram2636_right.bind (run row27686Orientation.signs 32 0x61a5a62161a52173a62121a761a5a273a62132a0a94061a5a62121a761a5a273217332a0a27332a0a27350736372a0314031327032a7a67587a3a07287a175a1a471a37143717031)) = box27686_29_gram2642_run0 := by decide +kernel

private def box27686_29_gram2642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2642_run0.bind (run row27686Orientation.signs 4 0x61a5a62161a52173))).map Grid.toRows)
private def box27686_29_gram2642_run32 : Option (Grid 12) := box27686_29_gram2642_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2642_run32_eq : (box27686_29_gram2642_run0.bind (run row27686Orientation.signs 4 0x61a5a62161a52173)) = box27686_29_gram2642_run32 := by decide +kernel

private theorem box27686_29_gram2642_run : box27686_29_gram2636_right.bind (run row27686Orientation.signs 36 0x61a5a62161a52173a62121a761a5a273a62132a0a94061a5a62121a761a5a273217332a0a27332a0a27350736372a0314031327032a7a67587a3a07287a175a1a471a37143717031) = box27686_29_gram2642_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a62161a52173a62121a761a5a273a62132a0a94061a5a62121a761a5a273217332a0a27332a0a27350736372a0314031327032a7a67587a3a07287a175a1a471a37143717031 box27686_29_gram2642_run0_eq (box27686_29_gram2642_run32_eq)

private def box27686_29_gram2642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2642_run32 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2642_left : Option (Grid 12) := box27686_29_gram2642_leftRows.map Grid.ofRows
private theorem box27686_29_gram2642_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2642_run32 0 0 3 7 (62495161038212) false = box27686_29_gram2642_left := by decide +kernel

private def box27686_29_gram2642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2642_run32 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2642_right : Option (Grid 12) := box27686_29_gram2642_rightRows.map Grid.ofRows
private theorem box27686_29_gram2642_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2642_run32 0 0 3 7 (62495161038212) true = box27686_29_gram2642_right := by decide +kernel

private def box27686_29_gram2643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2642_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b898b661a597a38273217381a2967184719731a6218621762132a0984021a761a590a3a2738273817321738073914387a18471a62132a0a940213084a743a732a721a787a381a390a3a273a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2643_run0 : Option (Grid 12) := box27686_29_gram2643_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2643_run0_eq : (box27686_29_gram2642_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b898b661a597a38273217381a2967184719731a6218621762132a0984021a761a590a3a2738273817321738073914387a18471a62132a0a940213084a743a732a721a787a381a390a3a273a072a37143717031)) = box27686_29_gram2643_run0 := by decide +kernel

private def box27686_29_gram2643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2643_run0.bind (run row27686Orientation.signs 17 0x96b898b6967186217621984086b996b898b661a597a38273217381a2967184719731))).map Grid.toRows)
private def box27686_29_gram2643_run32 : Option (Grid 12) := box27686_29_gram2643_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2643_run32_eq : (box27686_29_gram2643_run0.bind (run row27686Orientation.signs 17 0x96b898b6967186217621984086b996b898b661a597a38273217381a2967184719731)) = box27686_29_gram2643_run32 := by decide +kernel

private theorem box27686_29_gram2643_run : box27686_29_gram2642_left.bind (run row27686Orientation.signs 49 0x96b898b6967186217621984086b996b898b661a597a38273217381a2967184719731a6218621762132a0984021a761a590a3a2738273817321738073914387a18471a62132a0a940213084a743a732a721a787a381a390a3a273a072a37143717031) = box27686_29_gram2643_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b6967186217621984086b996b898b661a597a38273217381a2967184719731a6218621762132a0984021a761a590a3a2738273817321738073914387a18471a62132a0a940213084a743a732a721a787a381a390a3a273a072a37143717031 box27686_29_gram2643_run0_eq (box27686_29_gram2643_run32_eq)

def box27686_29_gram2643 : Tree 12 := .close 49 0x96b898b6967186217621984086b996b898b661a597a38273217381a2967184719731a6218621762132a0984021a761a590a3a2738273817321738073914387a18471a62132a0a940213084a743a732a721a787a381a390a3a273a072a37143717031
private theorem box27686_29_gram2643_checked : box27686_29_gram2643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2642_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2643_run (by decide +kernel)

private def box27686_29_gram2644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2642_right.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a287a180a19671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a381a390a3a2738273a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2644_run0 : Option (Grid 12) := box27686_29_gram2644_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2644_run0_eq : (box27686_29_gram2642_right.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a287a180a19671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a381a390a3a2738273a07380739143a072a371537143717031)) = box27686_29_gram2644_run0 := by decide +kernel

private def box27686_29_gram2644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2644_run0.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a2))).map Grid.toRows)
private def box27686_29_gram2644_run32 : Option (Grid 12) := box27686_29_gram2644_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2644_run32_eq : (box27686_29_gram2644_run0.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a2)) = box27686_29_gram2644_run32 := by decide +kernel

private def box27686_29_gram2644_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2644_run32.bind (run row27686Orientation.signs 4 0x63212130321063b9))).map Grid.toRows)
private def box27686_29_gram2644_run64 : Option (Grid 12) := box27686_29_gram2644_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2644_run64_eq : (box27686_29_gram2644_run32.bind (run row27686Orientation.signs 4 0x63212130321063b9)) = box27686_29_gram2644_run64 := by decide +kernel

private theorem box27686_29_gram2644_run : box27686_29_gram2642_right.bind (run row27686Orientation.signs 68 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a287a180a19671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a381a390a3a2738273a07380739143a072a371537143717031) = box27686_29_gram2644_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a287a180a19671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a381a390a3a2738273a07380739143a072a371537143717031 box27686_29_gram2644_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a2 box27686_29_gram2644_run32_eq (box27686_29_gram2644_run64_eq))

def box27686_29_gram2644 : Tree 12 := .close 68 0x63212130321063b996b832a721a798b6b3a661a5b384a273a37296719731a62186217621a3216321984097402130321086b984a721a798b661a590a3a27382738073914381a270a287a180a19671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a381a390a3a2738273a07380739143a072a371537143717031
private theorem box27686_29_gram2644_checked : box27686_29_gram2644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2642_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2644_run (by decide +kernel)

def box27686_29_gram2642 : Tree 12 := .split 36 0x61a5a62161a52173a62121a761a5a273a62132a0a94061a5a62121a761a5a273217332a0a27332a0a27350736372a0314031327032a7a67587a3a07287a175a1a471a37143717031 3 7 (62495161038212) box27686_29_gram2643 box27686_29_gram2644
private theorem box27686_29_gram2642_checked : box27686_29_gram2642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2636_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2642_run box27686_29_gram2642_left_eq box27686_29_gram2642_right_eq box27686_29_gram2643_checked box27686_29_gram2644_checked

def box27686_29_gram2636 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram2637 box27686_29_gram2642
theorem box27686_29_gram2636_checked : box27686_29_gram2636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2616_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2636_run box27686_29_gram2636_left_eq box27686_29_gram2636_right_eq box27686_29_gram2637_checked box27686_29_gram2642_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
