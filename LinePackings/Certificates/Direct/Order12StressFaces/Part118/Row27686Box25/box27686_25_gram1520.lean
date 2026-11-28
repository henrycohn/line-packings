module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1519_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371))).map Grid.toRows)
private def box27686_25_gram1520_run0 : Option (Grid 12) := box27686_25_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1520_run0_eq : (box27686_25_gram1519_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371)) = box27686_25_gram1520_run0 := by decide +kernel

private theorem box27686_25_gram1520_run : box27686_25_gram1519_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371) = box27686_25_gram1520_run0 :=
  box27686_25_gram1520_run0_eq

private def box27686_25_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1520_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1520_left : Option (Grid 12) := box27686_25_gram1520_leftRows.map Grid.ofRows
private theorem box27686_25_gram1520_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1520_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1520_left := by decide +kernel

private def box27686_25_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1520_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1520_right : Option (Grid 12) := box27686_25_gram1520_rightRows.map Grid.ofRows
private theorem box27686_25_gram1520_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1520_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1520_right := by decide +kernel

private def box27686_25_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1520_left.bind (run row27686Orientation.signs 9 0x84a0403143a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1521_run0 : Option (Grid 12) := box27686_25_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1521_run0_eq : (box27686_25_gram1520_left.bind (run row27686Orientation.signs 9 0x84a0403143a7a073807387a175a1a471a371)) = box27686_25_gram1521_run0 := by decide +kernel

private theorem box27686_25_gram1521_run : box27686_25_gram1520_left.bind (run row27686Orientation.signs 9 0x84a0403143a7a073807387a175a1a471a371) = box27686_25_gram1521_run0 :=
  box27686_25_gram1521_run0_eq

private def box27686_25_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1521_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1521_left : Option (Grid 12) := box27686_25_gram1521_leftRows.map Grid.ofRows
private theorem box27686_25_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1521_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1521_left := by decide +kernel

private def box27686_25_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1521_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1521_right : Option (Grid 12) := box27686_25_gram1521_rightRows.map Grid.ofRows
private theorem box27686_25_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1521_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1521_right := by decide +kernel

private def box27686_25_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1521_left.bind (run row27686Orientation.signs 23 0x6372b398984084a0807376536472637287a184938193914340313270984043a7a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1522_run0 : Option (Grid 12) := box27686_25_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1522_run0_eq : (box27686_25_gram1521_left.bind (run row27686Orientation.signs 23 0x6372b398984084a0807376536472637287a184938193914340313270984043a7a0738073a072a371537143717031)) = box27686_25_gram1522_run0 := by decide +kernel

private theorem box27686_25_gram1522_run : box27686_25_gram1521_left.bind (run row27686Orientation.signs 23 0x6372b398984084a0807376536472637287a184938193914340313270984043a7a0738073a072a371537143717031) = box27686_25_gram1522_run0 :=
  box27686_25_gram1522_run0_eq

private def box27686_25_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1522_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1522_left : Option (Grid 12) := box27686_25_gram1522_leftRows.map Grid.ofRows
private theorem box27686_25_gram1522_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1522_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1522_left := by decide +kernel

private def box27686_25_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1522_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1522_right : Option (Grid 12) := box27686_25_gram1522_rightRows.map Grid.ofRows
private theorem box27686_25_gram1522_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1522_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1522_right := by decide +kernel

private def box27686_25_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1522_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b281762182a0b198b597b297b19761a591749783b18382732173a6539843b792635287a1b7819571973184a092a0b18063703270a940b740b398b098b18487a384938193a9839783b083a2735273a07380737653984391439043607287a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1523_run0 : Option (Grid 12) := box27686_25_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1523_run0_eq : (box27686_25_gram1522_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b281762182a0b198b597b297b19761a591749783b18382732173a6539843b792635287a1b7819571973184a092a0b18063703270a940b740b398b098b18487a384938193a9839783b083a2735273a07380737653984391439043607287a175a1a4718471a371537143717031)) = box27686_25_gram1523_run0 := by decide +kernel

private def box27686_25_gram1523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1523_run0.bind (run row27686Orientation.signs 26 0x21b66175b265b562b281762182a0b198b597b297b19761a591749783b18382732173a6539843b792635287a1b7819571973184a0))).map Grid.toRows)
private def box27686_25_gram1523_run32 : Option (Grid 12) := box27686_25_gram1523_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1523_run32_eq : (box27686_25_gram1523_run0.bind (run row27686Orientation.signs 26 0x21b66175b265b562b281762182a0b198b597b297b19761a591749783b18382732173a6539843b792635287a1b7819571973184a0)) = box27686_25_gram1523_run32 := by decide +kernel

private theorem box27686_25_gram1523_run : box27686_25_gram1522_left.bind (run row27686Orientation.signs 58 0x21b66175b265b562b281762182a0b198b597b297b19761a591749783b18382732173a6539843b792635287a1b7819571973184a092a0b18063703270a940b740b398b098b18487a384938193a9839783b083a2735273a07380737653984391439043607287a175a1a4718471a371537143717031) = box27686_25_gram1523_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21b66175b265b562b281762182a0b198b597b297b19761a591749783b18382732173a6539843b792635287a1b7819571973184a092a0b18063703270a940b740b398b098b18487a384938193a9839783b083a2735273a07380737653984391439043607287a175a1a4718471a371537143717031 box27686_25_gram1523_run0_eq (box27686_25_gram1523_run32_eq)

def box27686_25_gram1523 : Tree 12 := .close 58 0x21b66175b265b562b281762182a0b198b597b297b19761a591749783b18382732173a6539843b792635287a1b7819571973184a092a0b18063703270a940b740b398b098b18487a384938193a9839783b083a2735273a07380737653984391439043607287a175a1a4718471a371537143717031
private theorem box27686_25_gram1523_checked : box27686_25_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1522_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1523_run (by decide +kernel)

private def box27686_25_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1522_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838073984387a1857195418541762184a096b861a5817321738073a6539843635287a1547153719731403184a03270864087a3849381935273a073807364539143a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram1524_run0 : Option (Grid 12) := box27686_25_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1524_run0_eq : (box27686_25_gram1522_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838073984387a1857195418541762184a096b861a5817321738073a6539843635287a1547153719731403184a03270864087a3849381935273a073807364539143a072607275a1a4715471a3716371537143717031)) = box27686_25_gram1524_run0 := by decide +kernel

private def box27686_25_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1524_run0.bind (run row27686Orientation.signs 15 0x409898b69675867597838073984387a1857195418541762184a096b861a5))).map Grid.toRows)
private def box27686_25_gram1524_run32 : Option (Grid 12) := box27686_25_gram1524_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1524_run32_eq : (box27686_25_gram1524_run0.bind (run row27686Orientation.signs 15 0x409898b69675867597838073984387a1857195418541762184a096b861a5)) = box27686_25_gram1524_run32 := by decide +kernel

private theorem box27686_25_gram1524_run : box27686_25_gram1522_right.bind (run row27686Orientation.signs 47 0x409898b69675867597838073984387a1857195418541762184a096b861a5817321738073a6539843635287a1547153719731403184a03270864087a3849381935273a073807364539143a072607275a1a4715471a3716371537143717031) = box27686_25_gram1524_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409898b69675867597838073984387a1857195418541762184a096b861a5817321738073a6539843635287a1547153719731403184a03270864087a3849381935273a073807364539143a072607275a1a4715471a3716371537143717031 box27686_25_gram1524_run0_eq (box27686_25_gram1524_run32_eq)

def box27686_25_gram1524 : Tree 12 := .close 47 0x409898b69675867597838073984387a1857195418541762184a096b861a5817321738073a6539843635287a1547153719731403184a03270864087a3849381935273a073807364539143a072607275a1a4715471a3716371537143717031
private theorem box27686_25_gram1524_checked : box27686_25_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1522_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1524_run (by decide +kernel)

def box27686_25_gram1522 : Tree 12 := .split 23 0x6372b398984084a0807376536472637287a184938193914340313270984043a7a0738073a072a371537143717031 1 7 (-44146443623975) box27686_25_gram1523 box27686_25_gram1524
private theorem box27686_25_gram1522_checked : box27686_25_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1521_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1522_run box27686_25_gram1522_left_eq box27686_25_gram1522_right_eq box27686_25_gram1523_checked box27686_25_gram1524_checked

private def box27686_25_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1521_right.bind (run row27686Orientation.signs 11 0x76536372765363724031327098408073537143717031))).map Grid.toRows)
private def box27686_25_gram1525_run0 : Option (Grid 12) := box27686_25_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1525_run0_eq : (box27686_25_gram1521_right.bind (run row27686Orientation.signs 11 0x76536372765363724031327098408073537143717031)) = box27686_25_gram1525_run0 := by decide +kernel

private theorem box27686_25_gram1525_run : box27686_25_gram1521_right.bind (run row27686Orientation.signs 11 0x76536372765363724031327098408073537143717031) = box27686_25_gram1525_run0 :=
  box27686_25_gram1525_run0_eq

private def box27686_25_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1525_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1525_left : Option (Grid 12) := box27686_25_gram1525_leftRows.map Grid.ofRows
private theorem box27686_25_gram1525_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1525_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1525_left := by decide +kernel

private def box27686_25_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1525_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1525_right : Option (Grid 12) := box27686_25_gram1525_rightRows.map Grid.ofRows
private theorem box27686_25_gram1525_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1525_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1525_right := by decide +kernel

private def box27686_25_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1525_left.bind (run row27686Orientation.signs 32 0x409898b696758675978387a195718571954185419731762184a0984096b861a5917497838673817321738073a653765398439043635287a15471537152718731403184a021a06370327084938193a273527381732173a0738073765391436372a072607287a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_25_gram1526_run0 : Option (Grid 12) := box27686_25_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1526_run0_eq : (box27686_25_gram1525_left.bind (run row27686Orientation.signs 32 0x409898b696758675978387a195718571954185419731762184a0984096b861a5917497838673817321738073a653765398439043635287a15471537152718731403184a021a06370327084938193a273527381732173a0738073765391436372a072607287a175a1a471a37163715371437132717031)) = box27686_25_gram1526_run0 := by decide +kernel

private def box27686_25_gram1526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1526_run0.bind (run row27686Orientation.signs 27 0x409898b696758675978387a195718571954185419731762184a0984096b861a5917497838673817321738073a6537653984390436352))).map Grid.toRows)
private def box27686_25_gram1526_run32 : Option (Grid 12) := box27686_25_gram1526_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1526_run32_eq : (box27686_25_gram1526_run0.bind (run row27686Orientation.signs 27 0x409898b696758675978387a195718571954185419731762184a0984096b861a5917497838673817321738073a6537653984390436352)) = box27686_25_gram1526_run32 := by decide +kernel

private theorem box27686_25_gram1526_run : box27686_25_gram1525_left.bind (run row27686Orientation.signs 59 0x409898b696758675978387a195718571954185419731762184a0984096b861a5917497838673817321738073a653765398439043635287a15471537152718731403184a021a06370327084938193a273527381732173a0738073765391436372a072607287a175a1a471a37163715371437132717031) = box27686_25_gram1526_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x409898b696758675978387a195718571954185419731762184a0984096b861a5917497838673817321738073a653765398439043635287a15471537152718731403184a021a06370327084938193a273527381732173a0738073765391436372a072607287a175a1a471a37163715371437132717031 box27686_25_gram1526_run0_eq (box27686_25_gram1526_run32_eq)

def box27686_25_gram1526 : Tree 12 := .close 59 0x409898b696758675978387a195718571954185419731762184a0984096b861a5917497838673817321738073a653765398439043635287a15471537152718731403184a021a06370327084938193a273527381732173a0738073765391436372a072607287a175a1a471a37163715371437132717031
private theorem box27686_25_gram1526_checked : box27686_25_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1525_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1526_run (by decide +kernel)

private def box27686_25_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1525_right.bind (run row27686Orientation.signs 32 0x86b996b896758675978386739753984387a1857195418541762184a061a584938193817321738073a6539143635287a15471537140316370327043a781935273a073765391436372a072607275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram1527_run0 : Option (Grid 12) := box27686_25_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1527_run0_eq : (box27686_25_gram1525_right.bind (run row27686Orientation.signs 32 0x86b996b896758675978386739753984387a1857195418541762184a061a584938193817321738073a6539143635287a15471537140316370327043a781935273a073765391436372a072607275a1a471a3716371537143717031)) = box27686_25_gram1527_run0 := by decide +kernel

private def box27686_25_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1527_run0.bind (run row27686Orientation.signs 13 0x86b996b896758675978386739753984387a18571954185417621))).map Grid.toRows)
private def box27686_25_gram1527_run32 : Option (Grid 12) := box27686_25_gram1527_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1527_run32_eq : (box27686_25_gram1527_run0.bind (run row27686Orientation.signs 13 0x86b996b896758675978386739753984387a18571954185417621)) = box27686_25_gram1527_run32 := by decide +kernel

private theorem box27686_25_gram1527_run : box27686_25_gram1525_right.bind (run row27686Orientation.signs 45 0x86b996b896758675978386739753984387a1857195418541762184a061a584938193817321738073a6539143635287a15471537140316370327043a781935273a073765391436372a072607275a1a471a3716371537143717031) = box27686_25_gram1527_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b896758675978386739753984387a1857195418541762184a061a584938193817321738073a6539143635287a15471537140316370327043a781935273a073765391436372a072607275a1a471a3716371537143717031 box27686_25_gram1527_run0_eq (box27686_25_gram1527_run32_eq)

def box27686_25_gram1527 : Tree 12 := .close 45 0x86b996b896758675978386739753984387a1857195418541762184a061a584938193817321738073a6539143635287a15471537140316370327043a781935273a073765391436372a072607275a1a471a3716371537143717031
private theorem box27686_25_gram1527_checked : box27686_25_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1525_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1527_run (by decide +kernel)

def box27686_25_gram1525 : Tree 12 := .split 11 0x76536372765363724031327098408073537143717031 1 7 (-44146443623975) box27686_25_gram1526 box27686_25_gram1527
private theorem box27686_25_gram1525_checked : box27686_25_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1521_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1525_run box27686_25_gram1525_left_eq box27686_25_gram1525_right_eq box27686_25_gram1526_checked box27686_25_gram1527_checked

def box27686_25_gram1521 : Tree 12 := .split 9 0x84a0403143a7a073807387a175a1a471a371 3 7 (96427529165306) box27686_25_gram1522 box27686_25_gram1525
private theorem box27686_25_gram1521_checked : box27686_25_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1520_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1521_run box27686_25_gram1521_left_eq box27686_25_gram1521_right_eq box27686_25_gram1522_checked box27686_25_gram1525_checked

private def box27686_25_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1520_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_25_gram1528_run0 : Option (Grid 12) := box27686_25_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1528_run0_eq : (box27686_25_gram1520_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_25_gram1528_run0 := by decide +kernel

private theorem box27686_25_gram1528_run : box27686_25_gram1520_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_25_gram1528_run0 :=
  box27686_25_gram1528_run0_eq

private def box27686_25_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1528_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1528_left : Option (Grid 12) := box27686_25_gram1528_leftRows.map Grid.ofRows
private theorem box27686_25_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1528_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1528_left := by decide +kernel

private def box27686_25_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1528_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1528_right : Option (Grid 12) := box27686_25_gram1528_rightRows.map Grid.ofRows
private theorem box27686_25_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1528_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1528_right := by decide +kernel

private def box27686_25_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1528_left.bind (run row27686Orientation.signs 15 0x637276536372765363729840403184a0327043a7a0738073a37153717031))).map Grid.toRows)
private def box27686_25_gram1529_run0 : Option (Grid 12) := box27686_25_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1529_run0_eq : (box27686_25_gram1528_left.bind (run row27686Orientation.signs 15 0x637276536372765363729840403184a0327043a7a0738073a37153717031)) = box27686_25_gram1529_run0 := by decide +kernel

private theorem box27686_25_gram1529_run : box27686_25_gram1528_left.bind (run row27686Orientation.signs 15 0x637276536372765363729840403184a0327043a7a0738073a37153717031) = box27686_25_gram1529_run0 :=
  box27686_25_gram1529_run0_eq

private def box27686_25_gram1529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1529_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1529_left : Option (Grid 12) := box27686_25_gram1529_leftRows.map Grid.ofRows
private theorem box27686_25_gram1529_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1529_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1529_left := by decide +kernel

private def box27686_25_gram1529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1529_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1529_right : Option (Grid 12) := box27686_25_gram1529_rightRows.map Grid.ofRows
private theorem box27686_25_gram1529_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1529_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1529_right := by decide +kernel

private def box27686_25_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1529_left.bind (run row27686Orientation.signs 32 0x409898b696758675978385739843954197318621762184a061a5827321738073a653635287a19571857154715371403132a0327087a381935273a0739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1530_run0 : Option (Grid 12) := box27686_25_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1530_run0_eq : (box27686_25_gram1529_left.bind (run row27686Orientation.signs 32 0x409898b696758675978385739843954197318621762184a061a5827321738073a653635287a19571857154715371403132a0327087a381935273a0739143a07275a1a471a371537143717031)) = box27686_25_gram1530_run0 := by decide +kernel

private def box27686_25_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1530_run0.bind (run row27686Orientation.signs 6 0x409898b69675867597838573))).map Grid.toRows)
private def box27686_25_gram1530_run32 : Option (Grid 12) := box27686_25_gram1530_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1530_run32_eq : (box27686_25_gram1530_run0.bind (run row27686Orientation.signs 6 0x409898b69675867597838573)) = box27686_25_gram1530_run32 := by decide +kernel

private theorem box27686_25_gram1530_run : box27686_25_gram1529_left.bind (run row27686Orientation.signs 38 0x409898b696758675978385739843954197318621762184a061a5827321738073a653635287a19571857154715371403132a0327087a381935273a0739143a07275a1a471a371537143717031) = box27686_25_gram1530_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b696758675978385739843954197318621762184a061a5827321738073a653635287a19571857154715371403132a0327087a381935273a0739143a07275a1a471a371537143717031 box27686_25_gram1530_run0_eq (box27686_25_gram1530_run32_eq)

def box27686_25_gram1530 : Tree 12 := .close 38 0x409898b696758675978385739843954197318621762184a061a5827321738073a653635287a19571857154715371403132a0327087a381935273a0739143a07275a1a471a371537143717031
private theorem box27686_25_gram1530_checked : box27686_25_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1529_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1530_run (by decide +kernel)

private def box27686_25_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1529_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843954185419731762184a086a561a58493857321738073a6539143635254715371327032a787a35273a07375a1a371537143717031))).map Grid.toRows)
private def box27686_25_gram1531_run0 : Option (Grid 12) := box27686_25_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1531_run0_eq : (box27686_25_gram1529_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843954185419731762184a086a561a58493857321738073a6539143635254715371327032a787a35273a07375a1a371537143717031)) = box27686_25_gram1531_run0 := by decide +kernel

private def box27686_25_gram1531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1531_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_25_gram1531_run32 : Option (Grid 12) := box27686_25_gram1531_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1531_run32_eq : (box27686_25_gram1531_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_25_gram1531_run32 := by decide +kernel

private theorem box27686_25_gram1531_run : box27686_25_gram1529_right.bind (run row27686Orientation.signs 34 0x63b996b8b39898b69675867563759843954185419731762184a086a561a58493857321738073a6539143635254715371327032a787a35273a07375a1a371537143717031) = box27686_25_gram1531_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b69675867563759843954185419731762184a086a561a58493857321738073a6539143635254715371327032a787a35273a07375a1a371537143717031 box27686_25_gram1531_run0_eq (box27686_25_gram1531_run32_eq)

def box27686_25_gram1531 : Tree 12 := .close 34 0x63b996b8b39898b69675867563759843954185419731762184a086a561a58493857321738073a6539143635254715371327032a787a35273a07375a1a371537143717031
private theorem box27686_25_gram1531_checked : box27686_25_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1529_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1531_run (by decide +kernel)

def box27686_25_gram1529 : Tree 12 := .split 15 0x637276536372765363729840403184a0327043a7a0738073a37153717031 1 7 (-44146443623975) box27686_25_gram1530 box27686_25_gram1531
private theorem box27686_25_gram1529_checked : box27686_25_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1528_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1529_run box27686_25_gram1529_left_eq box27686_25_gram1529_right_eq box27686_25_gram1530_checked box27686_25_gram1531_checked

private def box27686_25_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1528_right.bind (run row27686Orientation.signs 15 0x76536372765363729840403184a0327043a732a7a0738073a37153717031))).map Grid.toRows)
private def box27686_25_gram1532_run0 : Option (Grid 12) := box27686_25_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1532_run0_eq : (box27686_25_gram1528_right.bind (run row27686Orientation.signs 15 0x76536372765363729840403184a0327043a732a7a0738073a37153717031)) = box27686_25_gram1532_run0 := by decide +kernel

private theorem box27686_25_gram1532_run : box27686_25_gram1528_right.bind (run row27686Orientation.signs 15 0x76536372765363729840403184a0327043a732a7a0738073a37153717031) = box27686_25_gram1532_run0 :=
  box27686_25_gram1532_run0_eq

private def box27686_25_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1532_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1532_left : Option (Grid 12) := box27686_25_gram1532_leftRows.map Grid.ofRows
private theorem box27686_25_gram1532_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1532_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1532_left := by decide +kernel

private def box27686_25_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1532_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1532_right : Option (Grid 12) := box27686_25_gram1532_rightRows.map Grid.ofRows
private theorem box27686_25_gram1532_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1532_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1532_right := by decide +kernel

private def box27686_25_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1532_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675867561759783867385739843763295718571954184a063702173807391437692967287a15471537197414031602192a021a03270a940612043a732a7a6758193a983a2732173a07391439043a072607275a1a471a371637143717031))).map Grid.toRows)
private def box27686_25_gram1533_run0 : Option (Grid 12) := box27686_25_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1533_run0_eq : (box27686_25_gram1532_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675867561759783867385739843763295718571954184a063702173807391437692967287a15471537197414031602192a021a03270a940612043a732a7a6758193a983a2732173a07391439043a072607275a1a471a371637143717031)) = box27686_25_gram1533_run0 := by decide +kernel

private def box27686_25_gram1533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1533_run0.bind (run row27686Orientation.signs 21 0x76217680618086b960a996b89675867561759783867385739843763295718571954184a0637021738073))).map Grid.toRows)
private def box27686_25_gram1533_run32 : Option (Grid 12) := box27686_25_gram1533_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1533_run32_eq : (box27686_25_gram1533_run0.bind (run row27686Orientation.signs 21 0x76217680618086b960a996b89675867561759783867385739843763295718571954184a0637021738073)) = box27686_25_gram1533_run32 := by decide +kernel

private theorem box27686_25_gram1533_run : box27686_25_gram1532_left.bind (run row27686Orientation.signs 53 0x76217680618086b960a996b89675867561759783867385739843763295718571954184a063702173807391437692967287a15471537197414031602192a021a03270a940612043a732a7a6758193a983a2732173a07391439043a072607275a1a471a371637143717031) = box27686_25_gram1533_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x76217680618086b960a996b89675867561759783867385739843763295718571954184a063702173807391437692967287a15471537197414031602192a021a03270a940612043a732a7a6758193a983a2732173a07391439043a072607275a1a471a371637143717031 box27686_25_gram1533_run0_eq (box27686_25_gram1533_run32_eq)

def box27686_25_gram1533 : Tree 12 := .close 53 0x76217680618086b960a996b89675867561759783867385739843763295718571954184a063702173807391437692967287a15471537197414031602192a021a03270a940612043a732a7a6758193a983a2732173a07391439043a072607275a1a471a371637143717031
private theorem box27686_25_gram1533_checked : box27686_25_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1532_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1533_run (by decide +kernel)

private def box27686_25_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1532_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759843954197318621762184a061a584938573827321738073a6539143635254715371327032a787a35273637275a1a371537143717031))).map Grid.toRows)
private def box27686_25_gram1534_run0 : Option (Grid 12) := box27686_25_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1534_run0_eq : (box27686_25_gram1532_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759843954197318621762184a061a584938573827321738073a6539143635254715371327032a787a35273637275a1a371537143717031)) = box27686_25_gram1534_run0 := by decide +kernel

private theorem box27686_25_gram1534_run : box27686_25_gram1532_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759843954197318621762184a061a584938573827321738073a6539143635254715371327032a787a35273637275a1a371537143717031) = box27686_25_gram1534_run0 :=
  box27686_25_gram1534_run0_eq

def box27686_25_gram1534 : Tree 12 := .close 32 0x86b996b898b6967586759843954197318621762184a061a584938573827321738073a6539143635254715371327032a787a35273637275a1a371537143717031
private theorem box27686_25_gram1534_checked : box27686_25_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1532_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1534_run (by decide +kernel)

def box27686_25_gram1532 : Tree 12 := .split 15 0x76536372765363729840403184a0327043a732a7a0738073a37153717031 1 7 (-44146443623975) box27686_25_gram1533 box27686_25_gram1534
private theorem box27686_25_gram1532_checked : box27686_25_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1528_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1532_run box27686_25_gram1532_left_eq box27686_25_gram1532_right_eq box27686_25_gram1533_checked box27686_25_gram1534_checked

def box27686_25_gram1528 : Tree 12 := .split 2 0x75a1a471 3 7 (96427529165306) box27686_25_gram1529 box27686_25_gram1532
private theorem box27686_25_gram1528_checked : box27686_25_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1520_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1528_run box27686_25_gram1528_left_eq box27686_25_gram1528_right_eq box27686_25_gram1529_checked box27686_25_gram1532_checked

def box27686_25_gram1520 : Tree 12 := .split 4 0x84a787a3a471a371 1 10 (106521794291261) box27686_25_gram1521 box27686_25_gram1528
theorem box27686_25_gram1520_checked : box27686_25_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1519_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1520_run box27686_25_gram1520_left_eq box27686_25_gram1520_right_eq box27686_25_gram1521_checked box27686_25_gram1528_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
