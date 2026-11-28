module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1108_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_13_gram1109_run0 : Option (Grid 12) := box27686_13_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1109_run0_eq : (box27686_13_gram1108_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_13_gram1109_run0 := by decide +kernel

private theorem box27686_13_gram1109_run : box27686_13_gram1108_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_13_gram1109_run0 :=
  box27686_13_gram1109_run0_eq

private def box27686_13_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1109_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1109_left : Option (Grid 12) := box27686_13_gram1109_leftRows.map Grid.ofRows
private theorem box27686_13_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1109_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1109_left := by decide +kernel

private def box27686_13_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1109_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1109_right : Option (Grid 12) := box27686_13_gram1109_rightRows.map Grid.ofRows
private theorem box27686_13_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1109_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1109_right := by decide +kernel

private def box27686_13_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1109_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_13_gram1110_run0 : Option (Grid 12) := box27686_13_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1110_run0_eq : (box27686_13_gram1109_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_13_gram1110_run0 := by decide +kernel

private theorem box27686_13_gram1110_run : box27686_13_gram1109_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_13_gram1110_run0 :=
  box27686_13_gram1110_run0_eq

private def box27686_13_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1110_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1110_left : Option (Grid 12) := box27686_13_gram1110_leftRows.map Grid.ofRows
private theorem box27686_13_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1110_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1110_left := by decide +kernel

private def box27686_13_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1110_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1110_right : Option (Grid 12) := box27686_13_gram1110_rightRows.map Grid.ofRows
private theorem box27686_13_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1110_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1110_right := by decide +kernel

private def box27686_13_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1110_left.bind (run row27686Orientation.signs 32 0x819387419840807387a18471819398408471874181939840849398a084a0a94091408493a98321738073987197314031327087a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1111_run0 : Option (Grid 12) := box27686_13_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1111_run0_eq : (box27686_13_gram1110_left.bind (run row27686Orientation.signs 32 0x819387419840807387a18471819398408471874181939840849398a084a0a94091408493a98321738073987197314031327087a3a0739143a072a471a37143717031)) = box27686_13_gram1111_run0 := by decide +kernel

private def box27686_13_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1111_run0.bind (run row27686Orientation.signs 1 0x8193))).map Grid.toRows)
private def box27686_13_gram1111_run32 : Option (Grid 12) := box27686_13_gram1111_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1111_run32_eq : (box27686_13_gram1111_run0.bind (run row27686Orientation.signs 1 0x8193)) = box27686_13_gram1111_run32 := by decide +kernel

private theorem box27686_13_gram1111_run : box27686_13_gram1110_left.bind (run row27686Orientation.signs 33 0x819387419840807387a18471819398408471874181939840849398a084a0a94091408493a98321738073987197314031327087a3a0739143a072a471a37143717031) = box27686_13_gram1111_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x819387419840807387a18471819398408471874181939840849398a084a0a94091408493a98321738073987197314031327087a3a0739143a072a471a37143717031 box27686_13_gram1111_run0_eq (box27686_13_gram1111_run32_eq)

private def box27686_13_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1111_run32 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1111_left : Option (Grid 12) := box27686_13_gram1111_leftRows.map Grid.ofRows
private theorem box27686_13_gram1111_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1111_run32 0 0 1 10 (125100074796425) false = box27686_13_gram1111_left := by decide +kernel

private def box27686_13_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1111_run32 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1111_right : Option (Grid 12) := box27686_13_gram1111_rightRows.map Grid.ofRows
private theorem box27686_13_gram1111_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1111_run32 0 0 1 10 (125100074796425) true = box27686_13_gram1111_right := by decide +kernel

private def box27686_13_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1111_left.bind (run row27686Orientation.signs 32 0x52b6b584b573b27385a184a154a1b781b481a481857187418490b398b198b1849174b793b19381939783527391738091547153718741903191809840b398917497838073984387a175a184a1a471))).map Grid.toRows)
private def box27686_13_gram1112_run0 : Option (Grid 12) := box27686_13_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1112_run0_eq : (box27686_13_gram1111_left.bind (run row27686Orientation.signs 32 0x52b6b584b573b27385a184a154a1b781b481a481857187418490b398b198b1849174b793b19381939783527391738091547153718741903191809840b398917497838073984387a175a184a1a471)) = box27686_13_gram1112_run0 := by decide +kernel

private def box27686_13_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1112_run0.bind (run row27686Orientation.signs 7 0x52b6b584b573b27385a184a154a1))).map Grid.toRows)
private def box27686_13_gram1112_run32 : Option (Grid 12) := box27686_13_gram1112_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1112_run32_eq : (box27686_13_gram1112_run0.bind (run row27686Orientation.signs 7 0x52b6b584b573b27385a184a154a1)) = box27686_13_gram1112_run32 := by decide +kernel

private theorem box27686_13_gram1112_run : box27686_13_gram1111_left.bind (run row27686Orientation.signs 39 0x52b6b584b573b27385a184a154a1b781b481a481857187418490b398b198b1849174b793b19381939783527391738091547153718741903191809840b398917497838073984387a175a184a1a471) = box27686_13_gram1112_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b584b573b27385a184a154a1b781b481a481857187418490b398b198b1849174b793b19381939783527391738091547153718741903191809840b398917497838073984387a175a184a1a471 box27686_13_gram1112_run0_eq (box27686_13_gram1112_run32_eq)

def box27686_13_gram1112 : Tree 12 := .close 39 0x52b6b584b573b27385a184a154a1b781b481a481857187418490b398b198b1849174b793b19381939783527391738091547153718741903191809840b398917497838073984387a175a184a1a471
private theorem box27686_13_gram1112_checked : box27686_13_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1111_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1112_run (by decide +kernel)

private def box27686_13_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1111_right.bind (run row27686Orientation.signs 32 0x769296b8862182a761a5a65363528741984063728471978382738073769287a192a08193978387a1a05150319840914092a384938193527350739143847153714031a940984043a7a983a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1113_run0 : Option (Grid 12) := box27686_13_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1113_run0_eq : (box27686_13_gram1111_right.bind (run row27686Orientation.signs 32 0x769296b8862182a761a5a65363528741984063728471978382738073769287a192a08193978387a1a05150319840914092a384938193527350739143847153714031a940984043a7a983a273a073807387a175a1a471a371)) = box27686_13_gram1113_run0 := by decide +kernel

private def box27686_13_gram1113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1113_run0.bind (run row27686Orientation.signs 12 0x769296b8862182a761a5a653635287419840637284719783))).map Grid.toRows)
private def box27686_13_gram1113_run32 : Option (Grid 12) := box27686_13_gram1113_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1113_run32_eq : (box27686_13_gram1113_run0.bind (run row27686Orientation.signs 12 0x769296b8862182a761a5a653635287419840637284719783)) = box27686_13_gram1113_run32 := by decide +kernel

private theorem box27686_13_gram1113_run : box27686_13_gram1111_right.bind (run row27686Orientation.signs 44 0x769296b8862182a761a5a65363528741984063728471978382738073769287a192a08193978387a1a05150319840914092a384938193527350739143847153714031a940984043a7a983a273a073807387a175a1a471a371) = box27686_13_gram1113_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x769296b8862182a761a5a65363528741984063728471978382738073769287a192a08193978387a1a05150319840914092a384938193527350739143847153714031a940984043a7a983a273a073807387a175a1a471a371 box27686_13_gram1113_run0_eq (box27686_13_gram1113_run32_eq)

private def box27686_13_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1113_run32 0 0 3 7 (68605434677223) false).map Grid.toRows)
private def box27686_13_gram1113_left : Option (Grid 12) := box27686_13_gram1113_leftRows.map Grid.ofRows
private theorem box27686_13_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1113_run32 0 0 3 7 (68605434677223) false = box27686_13_gram1113_left := by decide +kernel

private def box27686_13_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1113_run32 0 0 3 7 (68605434677223) true).map Grid.toRows)
private def box27686_13_gram1113_right : Option (Grid 12) := box27686_13_gram1113_rightRows.map Grid.ofRows
private theorem box27686_13_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1113_run32 0 0 3 7 (68605434677223) true = box27686_13_gram1113_right := by decide +kernel

private def box27686_13_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1113_left.bind (run row27686Orientation.signs 32 0x7632769196716371976176219740914063b996b8b3986175917498a397832173769287a196714031862192a03270a940974096b843a761a598a38193a9839783a27382732173a65391439043a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram1114_run0 : Option (Grid 12) := box27686_13_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1114_run0_eq : (box27686_13_gram1113_left.bind (run row27686Orientation.signs 32 0x7632769196716371976176219740914063b996b8b3986175917498a397832173769287a196714031862192a03270a940974096b843a761a598a38193a9839783a27382732173a65391439043a0726352a3715371437170313270)) = box27686_13_gram1114_run0 := by decide +kernel

private def box27686_13_gram1114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1114_run0.bind (run row27686Orientation.signs 13 0x7632769196716371976176219740914063b996b8b39861759174))).map Grid.toRows)
private def box27686_13_gram1114_run32 : Option (Grid 12) := box27686_13_gram1114_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1114_run32_eq : (box27686_13_gram1114_run0.bind (run row27686Orientation.signs 13 0x7632769196716371976176219740914063b996b8b39861759174)) = box27686_13_gram1114_run32 := by decide +kernel

private theorem box27686_13_gram1114_run : box27686_13_gram1113_left.bind (run row27686Orientation.signs 45 0x7632769196716371976176219740914063b996b8b3986175917498a397832173769287a196714031862192a03270a940974096b843a761a598a38193a9839783a27382732173a65391439043a0726352a3715371437170313270) = box27686_13_gram1114_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x7632769196716371976176219740914063b996b8b3986175917498a397832173769287a196714031862192a03270a940974096b843a761a598a38193a9839783a27382732173a65391439043a0726352a3715371437170313270 box27686_13_gram1114_run0_eq (box27686_13_gram1114_run32_eq)

def box27686_13_gram1114 : Tree 12 := .close 45 0x7632769196716371976176219740914063b996b8b3986175917498a397832173769287a196714031862192a03270a940974096b843a761a598a38193a9839783a27382732173a65391439043a0726352a3715371437170313270
private theorem box27686_13_gram1114_checked : box27686_13_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1113_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1114_run (by decide +kernel)

private def box27686_13_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1113_right.bind (run row27686Orientation.signs 32 0x862186b996b882a7617598a3819382739173217387a196718741862176213270a94061a5849381939783827391732173a653914390436352a37153714371973170313270))).map Grid.toRows)
private def box27686_13_gram1115_run0 : Option (Grid 12) := box27686_13_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1115_run0_eq : (box27686_13_gram1113_right.bind (run row27686Orientation.signs 32 0x862186b996b882a7617598a3819382739173217387a196718741862176213270a94061a5849381939783827391732173a653914390436352a37153714371973170313270)) = box27686_13_gram1115_run0 := by decide +kernel

private def box27686_13_gram1115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1115_run0.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_13_gram1115_run32 : Option (Grid 12) := box27686_13_gram1115_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1115_run32_eq : (box27686_13_gram1115_run0.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_13_gram1115_run32 := by decide +kernel

private theorem box27686_13_gram1115_run : box27686_13_gram1113_right.bind (run row27686Orientation.signs 34 0x862186b996b882a7617598a3819382739173217387a196718741862176213270a94061a5849381939783827391732173a653914390436352a37153714371973170313270) = box27686_13_gram1115_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862186b996b882a7617598a3819382739173217387a196718741862176213270a94061a5849381939783827391732173a653914390436352a37153714371973170313270 box27686_13_gram1115_run0_eq (box27686_13_gram1115_run32_eq)

def box27686_13_gram1115 : Tree 12 := .close 34 0x862186b996b882a7617598a3819382739173217387a196718741862176213270a94061a5849381939783827391732173a653914390436352a37153714371973170313270
private theorem box27686_13_gram1115_checked : box27686_13_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1113_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1115_run (by decide +kernel)

def box27686_13_gram1113 : Tree 12 := .split 44 0x769296b8862182a761a5a65363528741984063728471978382738073769287a192a08193978387a1a05150319840914092a384938193527350739143847153714031a940984043a7a983a273a073807387a175a1a471a371 3 7 (68605434677223) box27686_13_gram1114 box27686_13_gram1115
private theorem box27686_13_gram1113_checked : box27686_13_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1111_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1113_run box27686_13_gram1113_left_eq box27686_13_gram1113_right_eq box27686_13_gram1114_checked box27686_13_gram1115_checked

def box27686_13_gram1111 : Tree 12 := .split 33 0x819387419840807387a18471819398408471874181939840849398a084a0a94091408493a98321738073987197314031327087a3a0739143a072a471a37143717031 1 10 (125100074796425) box27686_13_gram1112 box27686_13_gram1113
private theorem box27686_13_gram1111_checked : box27686_13_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1110_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1111_run box27686_13_gram1111_left_eq box27686_13_gram1111_right_eq box27686_13_gram1112_checked box27686_13_gram1113_checked

private def box27686_13_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1110_right.bind (run row27686Orientation.signs 14 0x6372765363725031217353714031327087a3a07275a1a37143717031))).map Grid.toRows)
private def box27686_13_gram1116_run0 : Option (Grid 12) := box27686_13_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1116_run0_eq : (box27686_13_gram1110_right.bind (run row27686Orientation.signs 14 0x6372765363725031217353714031327087a3a07275a1a37143717031)) = box27686_13_gram1116_run0 := by decide +kernel

private theorem box27686_13_gram1116_run : box27686_13_gram1110_right.bind (run row27686Orientation.signs 14 0x6372765363725031217353714031327087a3a07275a1a37143717031) = box27686_13_gram1116_run0 :=
  box27686_13_gram1116_run0_eq

private def box27686_13_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1116_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1116_left : Option (Grid 12) := box27686_13_gram1116_leftRows.map Grid.ofRows
private theorem box27686_13_gram1116_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1116_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1116_left := by decide +kernel

private def box27686_13_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1116_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1116_right : Option (Grid 12) := box27686_13_gram1116_rightRows.map Grid.ofRows
private theorem box27686_13_gram1116_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1116_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1116_right := by decide +kernel

private def box27686_13_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1116_left.bind (run row27686Orientation.signs 32 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a27352732173a653635297313270a940984091408493a98352738073914363725371705184a0984084a743a742a787a3a07380735073765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram1117_run0 : Option (Grid 12) := box27686_13_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1117_run0_eq : (box27686_13_gram1116_left.bind (run row27686Orientation.signs 32 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a27352732173a653635297313270a940984091408493a98352738073914363725371705184a0984084a743a742a787a3a07380735073765387a175a154a1a471a371)) = box27686_13_gram1117_run0 := by decide +kernel

private def box27686_13_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1117_run0.bind (run row27686Orientation.signs 32 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a273))).map Grid.toRows)
private def box27686_13_gram1117_run32 : Option (Grid 12) := box27686_13_gram1117_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1117_run32_eq : (box27686_13_gram1117_run0.bind (run row27686Orientation.signs 32 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a273)) = box27686_13_gram1117_run32 := by decide +kernel

private def box27686_13_gram1117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1117_run32.bind (run row27686Orientation.signs 5 0x80646493649263726072))).map Grid.toRows)
private def box27686_13_gram1117_run64 : Option (Grid 12) := box27686_13_gram1117_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1117_run64_eq : (box27686_13_gram1117_run32.bind (run row27686Orientation.signs 5 0x80646493649263726072)) = box27686_13_gram1117_run64 := by decide +kernel

private theorem box27686_13_gram1117_run : box27686_13_gram1116_left.bind (run row27686Orientation.signs 69 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a27352732173a653635297313270a940984091408493a98352738073914363725371705184a0984084a743a742a787a3a07380735073765387a175a154a1a471a371) = box27686_13_gram1117_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a27352732173a653635297313270a940984091408493a98352738073914363725371705184a0984084a743a742a787a3a07380735073765387a175a154a1a471a371 box27686_13_gram1117_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a273 box27686_13_gram1117_run32_eq (box27686_13_gram1117_run64_eq))

def box27686_13_gram1117 : Tree 12 := .close 69 0x806464936492637260727681648196718471762186b963b996b8b39864a561a587a19671a621862192a042a0984061a581939783827380737653635287a184a1a62161a598a38193a27352732173a653635297313270a940984091408493a98352738073914363725371705184a0984084a743a742a787a3a07380735073765387a175a154a1a471a371
private theorem box27686_13_gram1117_checked : box27686_13_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1116_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1117_run (by decide +kernel)

private def box27686_13_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1116_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b861758193967186217621984061a5819382732173807376538471705197315031a62184a03270984061a58493819397838073a65391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1118_run0 : Option (Grid 12) := box27686_13_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1118_run0_eq : (box27686_13_gram1116_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b861758193967186217621984061a5819382732173807376538471705197315031a62184a03270984061a58493819397838073a65391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a1a471a371)) = box27686_13_gram1118_run0 := by decide +kernel

private def box27686_13_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1118_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b861758193967186217621984061a58193827321738073765384717051))).map Grid.toRows)
private def box27686_13_gram1118_run32 : Option (Grid 12) := box27686_13_gram1118_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1118_run32_eq : (box27686_13_gram1118_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b861758193967186217621984061a58193827321738073765384717051)) = box27686_13_gram1118_run32 := by decide +kernel

private theorem box27686_13_gram1118_run : box27686_13_gram1116_right.bind (run row27686Orientation.signs 51 0x70627681608186b996b861758193967186217621984061a5819382732173807376538471705197315031a62184a03270984061a58493819397838073a65391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a1a471a371) = box27686_13_gram1118_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x70627681608186b996b861758193967186217621984061a5819382732173807376538471705197315031a62184a03270984061a58493819397838073a65391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a1a471a371 box27686_13_gram1118_run0_eq (box27686_13_gram1118_run32_eq)

def box27686_13_gram1118 : Tree 12 := .close 51 0x70627681608186b996b861758193967186217621984061a5819382732173807376538471705197315031a62184a03270984061a58493819397838073a65391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a1a471a371
private theorem box27686_13_gram1118_checked : box27686_13_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1116_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1118_run (by decide +kernel)

def box27686_13_gram1116 : Tree 12 := .split 14 0x6372765363725031217353714031327087a3a07275a1a37143717031 1 10 (125100074796425) box27686_13_gram1117 box27686_13_gram1118
private theorem box27686_13_gram1116_checked : box27686_13_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1110_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1116_run box27686_13_gram1116_left_eq box27686_13_gram1116_right_eq box27686_13_gram1117_checked box27686_13_gram1118_checked

def box27686_13_gram1110 : Tree 12 := .split 1 0x9230 1 7 (-55436766490184) box27686_13_gram1111 box27686_13_gram1116
private theorem box27686_13_gram1110_checked : box27686_13_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1109_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1110_run box27686_13_gram1110_left_eq box27686_13_gram1110_right_eq box27686_13_gram1111_checked box27686_13_gram1116_checked

private def box27686_13_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1109_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_13_gram1119_run0 : Option (Grid 12) := box27686_13_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1119_run0_eq : (box27686_13_gram1109_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_13_gram1119_run0 := by decide +kernel

private theorem box27686_13_gram1119_run : box27686_13_gram1109_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_13_gram1119_run0 :=
  box27686_13_gram1119_run0_eq

private def box27686_13_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1119_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1119_left : Option (Grid 12) := box27686_13_gram1119_leftRows.map Grid.ofRows
private theorem box27686_13_gram1119_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1119_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1119_left := by decide +kernel

private def box27686_13_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1119_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1119_right : Option (Grid 12) := box27686_13_gram1119_rightRows.map Grid.ofRows
private theorem box27686_13_gram1119_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1119_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1119_right := by decide +kernel

private def box27686_13_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1119_left.bind (run row27686Orientation.signs 17 0x81939840849384a0984080734031327084a787a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1120_run0 : Option (Grid 12) := box27686_13_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1120_run0_eq : (box27686_13_gram1119_left.bind (run row27686Orientation.signs 17 0x81939840849384a0984080734031327084a787a3a0739143a072a471a37143717031)) = box27686_13_gram1120_run0 := by decide +kernel

private theorem box27686_13_gram1120_run : box27686_13_gram1119_left.bind (run row27686Orientation.signs 17 0x81939840849384a0984080734031327084a787a3a0739143a072a471a37143717031) = box27686_13_gram1120_run0 :=
  box27686_13_gram1120_run0_eq

private def box27686_13_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1120_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1120_left : Option (Grid 12) := box27686_13_gram1120_leftRows.map Grid.ofRows
private theorem box27686_13_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1120_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1120_left := by decide +kernel

private def box27686_13_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1120_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1120_right : Option (Grid 12) := box27686_13_gram1120_rightRows.map Grid.ofRows
private theorem box27686_13_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1120_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1120_right := by decide +kernel

private def box27686_13_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1120_left.bind (run row27686Orientation.signs 16 0x8174817387a1874184908193917390319180984091749783807387a184a1a471))).map Grid.toRows)
private def box27686_13_gram1121_run0 : Option (Grid 12) := box27686_13_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1121_run0_eq : (box27686_13_gram1120_left.bind (run row27686Orientation.signs 16 0x8174817387a1874184908193917390319180984091749783807387a184a1a471)) = box27686_13_gram1121_run0 := by decide +kernel

private theorem box27686_13_gram1121_run : box27686_13_gram1120_left.bind (run row27686Orientation.signs 16 0x8174817387a1874184908193917390319180984091749783807387a184a1a471) = box27686_13_gram1121_run0 :=
  box27686_13_gram1121_run0_eq

def box27686_13_gram1121 : Tree 12 := .close 16 0x8174817387a1874184908193917390319180984091749783807387a184a1a471
private theorem box27686_13_gram1121_checked : box27686_13_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1120_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1121_run (by decide +kernel)

private def box27686_13_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1120_right.bind (run row27686Orientation.signs 32 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783917387a1917481939783874184a021a0984091749783807387a1a0518741503184a0849381935273507391435371403143a7a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1122_run0 : Option (Grid 12) := box27686_13_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1122_run0_eq : (box27686_13_gram1120_right.bind (run row27686Orientation.signs 32 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783917387a1917481939783874184a021a0984091749783807387a1a0518741503184a0849381935273507391435371403143a7a273a073807387a175a1a471a371)) = box27686_13_gram1122_run0 := by decide +kernel

private def box27686_13_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1122_run0.bind (run row27686Orientation.signs 32 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783))).map Grid.toRows)
private def box27686_13_gram1122_run32 : Option (Grid 12) := box27686_13_gram1122_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1122_run32_eq : (box27686_13_gram1122_run0.bind (run row27686Orientation.signs 32 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783)) = box27686_13_gram1122_run32 := by decide +kernel

private def box27686_13_gram1122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1122_run32.bind (run row27686Orientation.signs 32 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b18391738073))).map Grid.toRows)
private def box27686_13_gram1122_run64 : Option (Grid 12) := box27686_13_gram1122_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1122_run64_eq : (box27686_13_gram1122_run32.bind (run row27686Orientation.signs 32 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b18391738073)) = box27686_13_gram1122_run64 := by decide +kernel

private def box27686_13_gram1122_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1122_run64.bind (run row27686Orientation.signs 30 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a381939783))).map Grid.toRows)
private def box27686_13_gram1122_run96 : Option (Grid 12) := box27686_13_gram1122_run96Rows.map Grid.ofRows
private theorem box27686_13_gram1122_run96_eq : (box27686_13_gram1122_run64.bind (run row27686Orientation.signs 30 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a381939783)) = box27686_13_gram1122_run96 := by decide +kernel

private theorem box27686_13_gram1122_run : box27686_13_gram1120_right.bind (run row27686Orientation.signs 126 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783917387a1917481939783874184a021a0984091749783807387a1a0518741503184a0849381935273507391435371403143a7a273a073807387a175a1a471a371) = box27686_13_gram1122_run96 :=
  run_from_eq row27686Orientation.signs 32 94 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783917387a1917481939783874184a021a0984091749783807387a1a0518741503184a0849381935273507391435371403143a7a273a073807387a175a1a471a371 box27686_13_gram1122_run0_eq (run_from_eq row27686Orientation.signs 32 62 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783 box27686_13_gram1122_run32_eq (run_from_eq row27686Orientation.signs 32 30 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b18391738073 box27686_13_gram1122_run64_eq (box27686_13_gram1122_run96_eq)))

private def box27686_13_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1122_run96 0 0 3 7 (80585304225903) false).map Grid.toRows)
private def box27686_13_gram1122_left : Option (Grid 12) := box27686_13_gram1122_leftRows.map Grid.ofRows
private theorem box27686_13_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1122_run96 0 0 3 7 (80585304225903) false = box27686_13_gram1122_left := by decide +kernel

private def box27686_13_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1122_run96 0 0 3 7 (80585304225903) true).map Grid.toRows)
private def box27686_13_gram1122_right : Option (Grid 12) := box27686_13_gram1122_rightRows.map Grid.ofRows
private theorem box27686_13_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1122_run96 0 0 3 7 (80585304225903) true = box27686_13_gram1122_right := by decide +kernel

private def box27686_13_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1122_left.bind (run row27686Orientation.signs 4 0xb182b1626152b281))).map Grid.toRows)
private def box27686_13_gram1123_run0 : Option (Grid 12) := box27686_13_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1123_run0_eq : (box27686_13_gram1122_left.bind (run row27686Orientation.signs 4 0xb182b1626152b281)) = box27686_13_gram1123_run0 := by decide +kernel

private theorem box27686_13_gram1123_run : box27686_13_gram1122_left.bind (run row27686Orientation.signs 4 0xb182b1626152b281) = box27686_13_gram1123_run0 :=
  box27686_13_gram1123_run0_eq

def box27686_13_gram1123 : Tree 12 := .close 4 0xb182b1626152b281
private theorem box27686_13_gram1123_checked : box27686_13_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1122_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1123_run (by decide +kernel)

private def box27686_13_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1122_right.bind (run row27686Orientation.signs 4 0xb182b1626152b281))).map Grid.toRows)
private def box27686_13_gram1124_run0 : Option (Grid 12) := box27686_13_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1124_run0_eq : (box27686_13_gram1122_right.bind (run row27686Orientation.signs 4 0xb182b1626152b281)) = box27686_13_gram1124_run0 := by decide +kernel

private theorem box27686_13_gram1124_run : box27686_13_gram1122_right.bind (run row27686Orientation.signs 4 0xb182b1626152b281) = box27686_13_gram1124_run0 :=
  box27686_13_gram1124_run0_eq

def box27686_13_gram1124 : Tree 12 := .close 4 0xb182b1626152b281
private theorem box27686_13_gram1124_checked : box27686_13_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1122_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1124_run (by decide +kernel)

def box27686_13_gram1122 : Tree 12 := .split 126 0x82b9b19852b6b265b184917481939783b27382739173b79287a1b781b57184718741973192a08490a980a9409840b398b198b2659174b2a3819397839173807387a1ba81b781b5718471874190319840b398b198b1849174819397839173807387a1b7818471874190319840b1849174b79381939783b1839173807387a1847187419031b398917481939783917387a18471874184a098409174819397839173807387a1874184a09174819397839173807387a18741917481939783917387a1917481939783874184a021a0984091749783807387a1a0518741503184a0849381935273507391435371403143a7a273a073807387a175a1a471a371 3 7 (80585304225903) box27686_13_gram1123 box27686_13_gram1124
private theorem box27686_13_gram1122_checked : box27686_13_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1120_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1122_run box27686_13_gram1122_left_eq box27686_13_gram1122_right_eq box27686_13_gram1123_checked box27686_13_gram1124_checked

def box27686_13_gram1120 : Tree 12 := .split 17 0x81939840849384a0984080734031327084a787a3a0739143a072a471a37143717031 1 10 (125100074796425) box27686_13_gram1121 box27686_13_gram1122
private theorem box27686_13_gram1120_checked : box27686_13_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1119_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1120_run box27686_13_gram1120_left_eq box27686_13_gram1120_right_eq box27686_13_gram1121_checked box27686_13_gram1122_checked

private def box27686_13_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1119_right.bind (run row27686Orientation.signs 25 0x8193984084a0807387a181939840849384a098408073507391434031327084a743a787a3a073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1125_run0 : Option (Grid 12) := box27686_13_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1125_run0_eq : (box27686_13_gram1119_right.bind (run row27686Orientation.signs 25 0x8193984084a0807387a181939840849384a098408073507391434031327084a743a787a3a073a07275a1a471a37143717031)) = box27686_13_gram1125_run0 := by decide +kernel

private theorem box27686_13_gram1125_run : box27686_13_gram1119_right.bind (run row27686Orientation.signs 25 0x8193984084a0807387a181939840849384a098408073507391434031327084a743a787a3a073a07275a1a471a37143717031) = box27686_13_gram1125_run0 :=
  box27686_13_gram1125_run0_eq

private def box27686_13_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1125_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1125_left : Option (Grid 12) := box27686_13_gram1125_leftRows.map Grid.ofRows
private theorem box27686_13_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1125_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1125_left := by decide +kernel

private def box27686_13_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1125_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1125_right : Option (Grid 12) := box27686_13_gram1125_rightRows.map Grid.ofRows
private theorem box27686_13_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1125_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1125_right := by decide +kernel

private def box27686_13_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1125_left.bind (run row27686Orientation.signs 32 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a184719031b398b1848193917391749783b08387a1a051503198408493819352739173847153714031b39843a79174a9839783a2738073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_13_gram1126_run0 : Option (Grid 12) := box27686_13_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1126_run0_eq : (box27686_13_gram1125_left.bind (run row27686Orientation.signs 32 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a184719031b398b1848193917391749783b08387a1a051503198408493819352739173847153714031b39843a79174a9839783a2738073984387a175a184a1a471a371)) = box27686_13_gram1126_run0 := by decide +kernel

private def box27686_13_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1126_run0.bind (run row27686Orientation.signs 32 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a18471))).map Grid.toRows)
private def box27686_13_gram1126_run32 : Option (Grid 12) := box27686_13_gram1126_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1126_run32_eq : (box27686_13_gram1126_run0.bind (run row27686Orientation.signs 32 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a18471)) = box27686_13_gram1126_run32 := by decide +kernel

private def box27686_13_gram1126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1126_run32.bind (run row27686Orientation.signs 32 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597))).map Grid.toRows)
private def box27686_13_gram1126_run64 : Option (Grid 12) := box27686_13_gram1126_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1126_run64_eq : (box27686_13_gram1126_run32.bind (run row27686Orientation.signs 32 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597)) = box27686_13_gram1126_run64 := by decide +kernel

private def box27686_13_gram1126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1126_run64.bind (run row27686Orientation.signs 17 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b2738273))).map Grid.toRows)
private def box27686_13_gram1126_run96 : Option (Grid 12) := box27686_13_gram1126_run96Rows.map Grid.ofRows
private theorem box27686_13_gram1126_run96_eq : (box27686_13_gram1126_run64.bind (run row27686Orientation.signs 17 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b2738273)) = box27686_13_gram1126_run96 := by decide +kernel

private theorem box27686_13_gram1126_run : box27686_13_gram1125_left.bind (run row27686Orientation.signs 113 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a184719031b398b1848193917391749783b08387a1a051503198408493819352739173847153714031b39843a79174a9839783a2738073984387a175a184a1a471a371) = box27686_13_gram1126_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a184719031b398b1848193917391749783b08387a1a051503198408493819352739173847153714031b39843a79174a9839783a2738073984387a175a184a1a471a371 box27686_13_gram1126_run0_eq (run_from_eq row27686Orientation.signs 32 49 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a18471 box27686_13_gram1126_run32_eq (run_from_eq row27686Orientation.signs 32 17 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597 box27686_13_gram1126_run64_eq (box27686_13_gram1126_run96_eq)))

def box27686_13_gram1126 : Tree 12 := .close 113 0xb0626052b281218082b992b8b198b09882b652b686a5b265b18491749783b27382738073a653b792635287a1b7818571903192a08490a9809840b398b59752b6b265b184b2a381939173ba81b7819571847187419731903184909840b398b198b597b184917497838073637287a1b78195718471874190319840b198b197b184819391737692b78184719731903192a0a94098409174b7939783b183807387a184719031b398b1848193917391749783b08387a1a051503198408493819352739173847153714031b39843a79174a9839783a2738073984387a175a184a1a471a371
private theorem box27686_13_gram1126_checked : box27686_13_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1125_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1126_run (by decide +kernel)

private def box27686_13_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1125_right.bind (run row27686Orientation.signs 9 0x87a18193914376a243a7a27375a1a471a371))).map Grid.toRows)
private def box27686_13_gram1127_run0 : Option (Grid 12) := box27686_13_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1127_run0_eq : (box27686_13_gram1125_right.bind (run row27686Orientation.signs 9 0x87a18193914376a243a7a27375a1a471a371)) = box27686_13_gram1127_run0 := by decide +kernel

private theorem box27686_13_gram1127_run : box27686_13_gram1125_right.bind (run row27686Orientation.signs 9 0x87a18193914376a243a7a27375a1a471a371) = box27686_13_gram1127_run0 :=
  box27686_13_gram1127_run0_eq

private def box27686_13_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1127_run0 0 0 3 7 (80585304225903) false).map Grid.toRows)
private def box27686_13_gram1127_left : Option (Grid 12) := box27686_13_gram1127_leftRows.map Grid.ofRows
private theorem box27686_13_gram1127_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1127_run0 0 0 3 7 (80585304225903) false = box27686_13_gram1127_left := by decide +kernel

private def box27686_13_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1127_run0 0 0 3 7 (80585304225903) true).map Grid.toRows)
private def box27686_13_gram1127_right : Option (Grid 12) := box27686_13_gram1127_rightRows.map Grid.ofRows
private theorem box27686_13_gram1127_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1127_run0 0 0 3 7 (80585304225903) true = box27686_13_gram1127_right := by decide +kernel

private def box27686_13_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1127_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718621762184a0984021a761a584938193a273827321738073a65376929672635287a1a05197315031403184a092a03270a94098408193a9839783a27352738073914390436372a072a371537143717031))).map Grid.toRows)
private def box27686_13_gram1128_run0 : Option (Grid 12) := box27686_13_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1128_run0_eq : (box27686_13_gram1127_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718621762184a0984021a761a584938193a273827321738073a65376929672635287a1a05197315031403184a092a03270a94098408193a9839783a27352738073914390436372a072a371537143717031)) = box27686_13_gram1128_run0 := by decide +kernel

private def box27686_13_gram1128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1128_run0.bind (run row27686Orientation.signs 16 0x409898b696759783807387a1967195718621762184a0984021a761a584938193))).map Grid.toRows)
private def box27686_13_gram1128_run32 : Option (Grid 12) := box27686_13_gram1128_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1128_run32_eq : (box27686_13_gram1128_run0.bind (run row27686Orientation.signs 16 0x409898b696759783807387a1967195718621762184a0984021a761a584938193)) = box27686_13_gram1128_run32 := by decide +kernel

private theorem box27686_13_gram1128_run : box27686_13_gram1127_left.bind (run row27686Orientation.signs 48 0x409898b696759783807387a1967195718621762184a0984021a761a584938193a273827321738073a65376929672635287a1a05197315031403184a092a03270a94098408193a9839783a27352738073914390436372a072a371537143717031) = box27686_13_gram1128_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b696759783807387a1967195718621762184a0984021a761a584938193a273827321738073a65376929672635287a1a05197315031403184a092a03270a94098408193a9839783a27352738073914390436372a072a371537143717031 box27686_13_gram1128_run0_eq (box27686_13_gram1128_run32_eq)

def box27686_13_gram1128 : Tree 12 := .close 48 0x409898b696759783807387a1967195718621762184a0984021a761a584938193a273827321738073a65376929672635287a1a05197315031403184a092a03270a94098408193a9839783a27352738073914390436372a072a371537143717031
private theorem box27686_13_gram1128_checked : box27686_13_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1127_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1128_run (by decide +kernel)

private def box27686_13_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1127_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a195719731862176219840213021a761a584938193a2738273a65391437692635284a092a03270a94043a732a797835273a07380736372a072a37153717031))).map Grid.toRows)
private def box27686_13_gram1129_run0 : Option (Grid 12) := box27686_13_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1129_run0_eq : (box27686_13_gram1127_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a195719731862176219840213021a761a584938193a2738273a65391437692635284a092a03270a94043a732a797835273a07380736372a072a37153717031)) = box27686_13_gram1129_run0 := by decide +kernel

private def box27686_13_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1129_run0.bind (run row27686Orientation.signs 5 0x409898b6967597838073))).map Grid.toRows)
private def box27686_13_gram1129_run32 : Option (Grid 12) := box27686_13_gram1129_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1129_run32_eq : (box27686_13_gram1129_run0.bind (run row27686Orientation.signs 5 0x409898b6967597838073)) = box27686_13_gram1129_run32 := by decide +kernel

private theorem box27686_13_gram1129_run : box27686_13_gram1127_right.bind (run row27686Orientation.signs 37 0x409898b696759783807387a195719731862176219840213021a761a584938193a2738273a65391437692635284a092a03270a94043a732a797835273a07380736372a072a37153717031) = box27686_13_gram1129_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b696759783807387a195719731862176219840213021a761a584938193a2738273a65391437692635284a092a03270a94043a732a797835273a07380736372a072a37153717031 box27686_13_gram1129_run0_eq (box27686_13_gram1129_run32_eq)

def box27686_13_gram1129 : Tree 12 := .close 37 0x409898b696759783807387a195719731862176219840213021a761a584938193a2738273a65391437692635284a092a03270a94043a732a797835273a07380736372a072a37153717031
private theorem box27686_13_gram1129_checked : box27686_13_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1127_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1129_run (by decide +kernel)

def box27686_13_gram1127 : Tree 12 := .split 9 0x87a18193914376a243a7a27375a1a471a371 3 7 (80585304225903) box27686_13_gram1128 box27686_13_gram1129
private theorem box27686_13_gram1127_checked : box27686_13_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1125_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1127_run box27686_13_gram1127_left_eq box27686_13_gram1127_right_eq box27686_13_gram1128_checked box27686_13_gram1129_checked

def box27686_13_gram1125 : Tree 12 := .split 25 0x8193984084a0807387a181939840849384a098408073507391434031327084a743a787a3a073a07275a1a471a37143717031 1 10 (125100074796425) box27686_13_gram1126 box27686_13_gram1127
private theorem box27686_13_gram1125_checked : box27686_13_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1119_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1125_run box27686_13_gram1125_left_eq box27686_13_gram1125_right_eq box27686_13_gram1126_checked box27686_13_gram1127_checked

def box27686_13_gram1119 : Tree 12 := .split 1 0x9230 1 7 (-55436766490184) box27686_13_gram1120 box27686_13_gram1125
private theorem box27686_13_gram1119_checked : box27686_13_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1109_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1119_run box27686_13_gram1119_left_eq box27686_13_gram1119_right_eq box27686_13_gram1120_checked box27686_13_gram1125_checked

def box27686_13_gram1109 : Tree 12 := .split 3 0x43a7a471a371 3 7 (74595369451563) box27686_13_gram1110 box27686_13_gram1119
theorem box27686_13_gram1109_checked : box27686_13_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1108_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1109_run box27686_13_gram1109_left_eq box27686_13_gram1109_right_eq box27686_13_gram1110_checked box27686_13_gram1119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
