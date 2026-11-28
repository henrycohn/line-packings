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
private def box27686_30_gram2786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2785_left.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031))).map Grid.toRows)
private def box27686_30_gram2786_run0 : Option (Grid 12) := box27686_30_gram2786_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2786_run0_eq : (box27686_30_gram2785_left.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031)) = box27686_30_gram2786_run0 := by decide +kernel

private theorem box27686_30_gram2786_run : box27686_30_gram2785_left.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031) = box27686_30_gram2786_run0 :=
  box27686_30_gram2786_run0_eq

private def box27686_30_gram2786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2786_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2786_left : Option (Grid 12) := box27686_30_gram2786_leftRows.map Grid.ofRows
private theorem box27686_30_gram2786_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2786_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2786_left := by decide +kernel

private def box27686_30_gram2786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2786_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2786_right : Option (Grid 12) := box27686_30_gram2786_rightRows.map Grid.ofRows
private theorem box27686_30_gram2786_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2786_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2786_right := by decide +kernel

private def box27686_30_gram2787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2786_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a352736372a3715371973170313270))).map Grid.toRows)
private def box27686_30_gram2787_run0 : Option (Grid 12) := box27686_30_gram2787_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2787_run0_eq : (box27686_30_gram2786_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a352736372a3715371973170313270)) = box27686_30_gram2787_run0 := by decide +kernel

private def box27686_30_gram2787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2787_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_30_gram2787_run32 : Option (Grid 12) := box27686_30_gram2787_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2787_run32_eq : (box27686_30_gram2787_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_30_gram2787_run32 := by decide +kernel

private theorem box27686_30_gram2787_run : box27686_30_gram2786_left.bind (run row27686Orientation.signs 33 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a352736372a3715371973170313270) = box27686_30_gram2787_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a352736372a3715371973170313270 box27686_30_gram2787_run0_eq (box27686_30_gram2787_run32_eq)

private def box27686_30_gram2787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2787_run32 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2787_left : Option (Grid 12) := box27686_30_gram2787_leftRows.map Grid.ofRows
private theorem box27686_30_gram2787_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2787_run32 0 0 1 10 (147763657034532) false = box27686_30_gram2787_left := by decide +kernel

private def box27686_30_gram2787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2787_run32 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2787_right : Option (Grid 12) := box27686_30_gram2787_rightRows.map Grid.ofRows
private theorem box27686_30_gram2787_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2787_run32 0 0 1 10 (147763657034532) true = box27686_30_gram2787_right := by decide +kernel

private def box27686_30_gram2788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2787_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68193987387328261862186b998b661a581939671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2788_run0 : Option (Grid 12) := box27686_30_gram2788_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2788_run0_eq : (box27686_30_gram2787_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68193987387328261862186b998b661a581939671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_30_gram2788_run0 := by decide +kernel

private def box27686_30_gram2788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2788_run0.bind (run row27686Orientation.signs 11 0xa283a273a382826186b996b898b68193987387328261))).map Grid.toRows)
private def box27686_30_gram2788_run32 : Option (Grid 12) := box27686_30_gram2788_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2788_run32_eq : (box27686_30_gram2788_run0.bind (run row27686Orientation.signs 11 0xa283a273a382826186b996b898b68193987387328261)) = box27686_30_gram2788_run32 := by decide +kernel

private theorem box27686_30_gram2788_run : box27686_30_gram2787_left.bind (run row27686Orientation.signs 43 0xa283a273a382826186b996b898b68193987387328261862186b998b661a581939671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_30_gram2788_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa283a273a382826186b996b898b68193987387328261862186b998b661a581939671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_30_gram2788_run0_eq (box27686_30_gram2788_run32_eq)

def box27686_30_gram2788 : Tree 12 := .close 43 0xa283a273a382826186b996b898b68193987387328261862186b998b661a581939671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_30_gram2788_checked : box27686_30_gram2788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2787_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2788_run (by decide +kernel)

private def box27686_30_gram2789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2787_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b681938261862186b996b898b661a58193987396719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2789_run0 : Option (Grid 12) := box27686_30_gram2789_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2789_run0_eq : (box27686_30_gram2787_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b681938261862186b996b898b661a58193987396719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_30_gram2789_run0 := by decide +kernel

private def box27686_30_gram2789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2789_run0.bind (run row27686Orientation.signs 11 0x8691862186b996b898b681938261862186b996b898b6))).map Grid.toRows)
private def box27686_30_gram2789_run32 : Option (Grid 12) := box27686_30_gram2789_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2789_run32_eq : (box27686_30_gram2789_run0.bind (run row27686Orientation.signs 11 0x8691862186b996b898b681938261862186b996b898b6)) = box27686_30_gram2789_run32 := by decide +kernel

private theorem box27686_30_gram2789_run : box27686_30_gram2787_right.bind (run row27686Orientation.signs 43 0x8691862186b996b898b681938261862186b996b898b661a58193987396719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_30_gram2789_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8691862186b996b898b681938261862186b996b898b661a58193987396719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_30_gram2789_run0_eq (box27686_30_gram2789_run32_eq)

def box27686_30_gram2789 : Tree 12 := .close 43 0x8691862186b996b898b681938261862186b996b898b661a58193987396719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_30_gram2789_checked : box27686_30_gram2789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2787_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2789_run (by decide +kernel)

def box27686_30_gram2787 : Tree 12 := .split 33 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a352736372a3715371973170313270 1 10 (147763657034532) box27686_30_gram2788 box27686_30_gram2789
private theorem box27686_30_gram2787_checked : box27686_30_gram2787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2786_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2787_run box27686_30_gram2787_left_eq box27686_30_gram2787_right_eq box27686_30_gram2788_checked box27686_30_gram2789_checked

private def box27686_30_gram2790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2786_right.bind (run row27686Orientation.signs 32 0x84a761a587a1a62161a58193a621984084a761a5807387a1a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270))).map Grid.toRows)
private def box27686_30_gram2790_run0 : Option (Grid 12) := box27686_30_gram2790_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2790_run0_eq : (box27686_30_gram2786_right.bind (run row27686Orientation.signs 32 0x84a761a587a1a62161a58193a621984084a761a5807387a1a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270)) = box27686_30_gram2790_run0 := by decide +kernel

private def box27686_30_gram2790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2790_run0.bind (run row27686Orientation.signs 5 0x84a761a587a1a62161a5))).map Grid.toRows)
private def box27686_30_gram2790_run32 : Option (Grid 12) := box27686_30_gram2790_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2790_run32_eq : (box27686_30_gram2790_run0.bind (run row27686Orientation.signs 5 0x84a761a587a1a62161a5)) = box27686_30_gram2790_run32 := by decide +kernel

private theorem box27686_30_gram2790_run : box27686_30_gram2786_right.bind (run row27686Orientation.signs 37 0x84a761a587a1a62161a58193a621984084a761a5807387a1a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270) = box27686_30_gram2790_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x84a761a587a1a62161a58193a621984084a761a5807387a1a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270 box27686_30_gram2790_run0_eq (box27686_30_gram2790_run32_eq)

private def box27686_30_gram2790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2790_run32 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2790_left : Option (Grid 12) := box27686_30_gram2790_leftRows.map Grid.ofRows
private theorem box27686_30_gram2790_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2790_run32 0 0 1 10 (147763657034532) false = box27686_30_gram2790_left := by decide +kernel

private def box27686_30_gram2790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2790_run32 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2790_right : Option (Grid 12) := box27686_30_gram2790_rightRows.map Grid.ofRows
private theorem box27686_30_gram2790_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2790_run32 0 0 1 10 (147763657034532) true = box27686_30_gram2790_right := by decide +kernel

private def box27686_30_gram2791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2790_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a581939873873296718261a6218621984086b984a798b661a5819387a196719741a621862176219840974086b984a761a58193827380739143904387a196714031a6217621984084a743a761a587a38193a273807387a1a471a371a6219840))).map Grid.toRows)
private def box27686_30_gram2791_run0 : Option (Grid 12) := box27686_30_gram2791_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2791_run0_eq : (box27686_30_gram2790_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a581939873873296718261a6218621984086b984a798b661a5819387a196719741a621862176219840974086b984a761a58193827380739143904387a196714031a6217621984084a743a761a587a38193a273807387a1a471a371a6219840)) = box27686_30_gram2791_run0 := by decide +kernel

private def box27686_30_gram2791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2791_run0.bind (run row27686Orientation.signs 23 0xa283a273a382826186b996b898b661a581939873873296718261a6218621984086b984a798b661a5819387a19671))).map Grid.toRows)
private def box27686_30_gram2791_run32 : Option (Grid 12) := box27686_30_gram2791_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2791_run32_eq : (box27686_30_gram2791_run0.bind (run row27686Orientation.signs 23 0xa283a273a382826186b996b898b661a581939873873296718261a6218621984086b984a798b661a5819387a19671)) = box27686_30_gram2791_run32 := by decide +kernel

private theorem box27686_30_gram2791_run : box27686_30_gram2790_left.bind (run row27686Orientation.signs 55 0xa283a273a382826186b996b898b661a581939873873296718261a6218621984086b984a798b661a5819387a196719741a621862176219840974086b984a761a58193827380739143904387a196714031a6217621984084a743a761a587a38193a273807387a1a471a371a6219840) = box27686_30_gram2791_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa283a273a382826186b996b898b661a581939873873296718261a6218621984086b984a798b661a5819387a196719741a621862176219840974086b984a761a58193827380739143904387a196714031a6217621984084a743a761a587a38193a273807387a1a471a371a6219840 box27686_30_gram2791_run0_eq (box27686_30_gram2791_run32_eq)

def box27686_30_gram2791 : Tree 12 := .close 55 0xa283a273a382826186b996b898b661a581939873873296718261a6218621984086b984a798b661a5819387a196719741a621862176219840974086b984a761a58193827380739143904387a196714031a6217621984084a743a761a587a38193a273807387a1a471a371a6219840
private theorem box27686_30_gram2791_checked : box27686_30_gram2791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2790_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2791_run (by decide +kernel)

private def box27686_30_gram2792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2790_right.bind (run row27686Orientation.signs 32 0x869186b996b898b6987387329671826186b996b898b68621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193a273827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2792_run0 : Option (Grid 12) := box27686_30_gram2792_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2792_run0_eq : (box27686_30_gram2790_right.bind (run row27686Orientation.signs 32 0x869186b996b898b6987387329671826186b996b898b68621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193a273827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371a621)) = box27686_30_gram2792_run0 := by decide +kernel

private def box27686_30_gram2792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2792_run0.bind (run row27686Orientation.signs 19 0x869186b996b898b6987387329671826186b996b898b68621984086b984a798b661a581938073))).map Grid.toRows)
private def box27686_30_gram2792_run32 : Option (Grid 12) := box27686_30_gram2792_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2792_run32_eq : (box27686_30_gram2792_run0.bind (run row27686Orientation.signs 19 0x869186b996b898b6987387329671826186b996b898b68621984086b984a798b661a581938073)) = box27686_30_gram2792_run32 := by decide +kernel

private theorem box27686_30_gram2792_run : box27686_30_gram2790_right.bind (run row27686Orientation.signs 51 0x869186b996b898b6987387329671826186b996b898b68621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193a273827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371a621) = box27686_30_gram2792_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x869186b996b898b6987387329671826186b996b898b68621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193a273827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371a621 box27686_30_gram2792_run0_eq (box27686_30_gram2792_run32_eq)

def box27686_30_gram2792 : Tree 12 := .close 51 0x869186b996b898b6987387329671826186b996b898b68621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193a273827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371a621
private theorem box27686_30_gram2792_checked : box27686_30_gram2792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2790_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2792_run (by decide +kernel)

def box27686_30_gram2790 : Tree 12 := .split 37 0x84a761a587a1a62161a58193a621984084a761a5807387a1a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270 1 10 (147763657034532) box27686_30_gram2791 box27686_30_gram2792
private theorem box27686_30_gram2790_checked : box27686_30_gram2790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2786_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2790_run box27686_30_gram2790_left_eq box27686_30_gram2790_right_eq box27686_30_gram2791_checked box27686_30_gram2792_checked

def box27686_30_gram2786 : Tree 12 := .split 5 0x7653637275a1a4717031 3 7 (62869152204140) box27686_30_gram2787 box27686_30_gram2790
theorem box27686_30_gram2786_checked : box27686_30_gram2786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2785_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2786_run box27686_30_gram2786_left_eq box27686_30_gram2786_right_eq box27686_30_gram2787_checked box27686_30_gram2790_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
