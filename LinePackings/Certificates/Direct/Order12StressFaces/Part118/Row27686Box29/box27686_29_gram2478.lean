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
private def box27686_29_gram2478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2470_right.bind (run row27686Orientation.signs 4 0x43a787a1a471a371))).map Grid.toRows)
private def box27686_29_gram2478_run0 : Option (Grid 12) := box27686_29_gram2478_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2478_run0_eq : (box27686_29_gram2470_right.bind (run row27686Orientation.signs 4 0x43a787a1a471a371)) = box27686_29_gram2478_run0 := by decide +kernel

private theorem box27686_29_gram2478_run : box27686_29_gram2470_right.bind (run row27686Orientation.signs 4 0x43a787a1a471a371) = box27686_29_gram2478_run0 :=
  box27686_29_gram2478_run0_eq

private def box27686_29_gram2478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2478_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2478_left : Option (Grid 12) := box27686_29_gram2478_leftRows.map Grid.ofRows
private theorem box27686_29_gram2478_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2478_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2478_left := by decide +kernel

private def box27686_29_gram2478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2478_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2478_right : Option (Grid 12) := box27686_29_gram2478_rightRows.map Grid.ofRows
private theorem box27686_29_gram2478_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2478_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2478_right := by decide +kernel

private def box27686_29_gram2479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2478_left.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_29_gram2479_run0 : Option (Grid 12) := box27686_29_gram2479_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2479_run0_eq : (box27686_29_gram2478_left.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_29_gram2479_run0 := by decide +kernel

private theorem box27686_29_gram2479_run : box27686_29_gram2478_left.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_29_gram2479_run0 :=
  box27686_29_gram2479_run0_eq

private def box27686_29_gram2479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2479_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2479_left : Option (Grid 12) := box27686_29_gram2479_leftRows.map Grid.ofRows
private theorem box27686_29_gram2479_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2479_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2479_left := by decide +kernel

private def box27686_29_gram2479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2479_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2479_right : Option (Grid 12) := box27686_29_gram2479_rightRows.map Grid.ofRows
private theorem box27686_29_gram2479_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2479_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2479_right := by decide +kernel

private def box27686_29_gram2480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2479_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a073807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2480_run0 : Option (Grid 12) := box27686_29_gram2480_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2480_run0_eq : (box27686_29_gram2479_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a073807391436372a3715371437170313270)) = box27686_29_gram2480_run0 := by decide +kernel

private def box27686_29_gram2480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2480_run0.bind (run row27686Orientation.signs 12 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_29_gram2480_run32 : Option (Grid 12) := box27686_29_gram2480_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2480_run32_eq : (box27686_29_gram2480_run0.bind (run row27686Orientation.signs 12 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a621)) = box27686_29_gram2480_run32 := by decide +kernel

private theorem box27686_29_gram2480_run : box27686_29_gram2479_left.bind (run row27686Orientation.signs 44 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a073807391436372a3715371437170313270) = box27686_29_gram2480_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a073807391436372a3715371437170313270 box27686_29_gram2480_run0_eq (box27686_29_gram2480_run32_eq)

private def box27686_29_gram2480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2480_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2480_left : Option (Grid 12) := box27686_29_gram2480_leftRows.map Grid.ofRows
private theorem box27686_29_gram2480_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2480_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2480_left := by decide +kernel

private def box27686_29_gram2480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2480_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2480_right : Option (Grid 12) := box27686_29_gram2480_rightRows.map Grid.ofRows
private theorem box27686_29_gram2480_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2480_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2480_right := by decide +kernel

private def box27686_29_gram2481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2480_left.bind (run row27686Orientation.signs 29 0x218661a5216582a3a273a682a38261828261a621862186b996b88193987382735273967186217621984086b984a761a587a39671a371a6217621))).map Grid.toRows)
private def box27686_29_gram2481_run0 : Option (Grid 12) := box27686_29_gram2481_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2481_run0_eq : (box27686_29_gram2480_left.bind (run row27686Orientation.signs 29 0x218661a5216582a3a273a682a38261828261a621862186b996b88193987382735273967186217621984086b984a761a587a39671a371a6217621)) = box27686_29_gram2481_run0 := by decide +kernel

private theorem box27686_29_gram2481_run : box27686_29_gram2480_left.bind (run row27686Orientation.signs 29 0x218661a5216582a3a273a682a38261828261a621862186b996b88193987382735273967186217621984086b984a761a587a39671a371a6217621) = box27686_29_gram2481_run0 :=
  box27686_29_gram2481_run0_eq

def box27686_29_gram2481 : Tree 12 := .close 29 0x218661a5216582a3a273a682a38261828261a621862186b996b88193987382735273967186217621984086b984a761a587a39671a371a6217621
private theorem box27686_29_gram2481_checked : box27686_29_gram2481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2480_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2481_run (by decide +kernel)

private def box27686_29_gram2482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2480_right.bind (run row27686Orientation.signs 32 0x98b6987396719731862176219740914086b996b898b661a587a39873827381739143904387a19671a34197314031a6218621984086b984a743a761a587a3a273817387a182a19671a471a371a6217621))).map Grid.toRows)
private def box27686_29_gram2482_run0 : Option (Grid 12) := box27686_29_gram2482_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2482_run0_eq : (box27686_29_gram2480_right.bind (run row27686Orientation.signs 32 0x98b6987396719731862176219740914086b996b898b661a587a39873827381739143904387a19671a34197314031a6218621984086b984a743a761a587a3a273817387a182a19671a471a371a6217621)) = box27686_29_gram2482_run0 := by decide +kernel

private def box27686_29_gram2482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2482_run0.bind (run row27686Orientation.signs 8 0x98b69873967197318621762197409140))).map Grid.toRows)
private def box27686_29_gram2482_run32 : Option (Grid 12) := box27686_29_gram2482_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2482_run32_eq : (box27686_29_gram2482_run0.bind (run row27686Orientation.signs 8 0x98b69873967197318621762197409140)) = box27686_29_gram2482_run32 := by decide +kernel

private theorem box27686_29_gram2482_run : box27686_29_gram2480_right.bind (run row27686Orientation.signs 40 0x98b6987396719731862176219740914086b996b898b661a587a39873827381739143904387a19671a34197314031a6218621984086b984a743a761a587a3a273817387a182a19671a471a371a6217621) = box27686_29_gram2482_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6987396719731862176219740914086b996b898b661a587a39873827381739143904387a19671a34197314031a6218621984086b984a743a761a587a3a273817387a182a19671a471a371a6217621 box27686_29_gram2482_run0_eq (box27686_29_gram2482_run32_eq)

def box27686_29_gram2482 : Tree 12 := .close 40 0x98b6987396719731862176219740914086b996b898b661a587a39873827381739143904387a19671a34197314031a6218621984086b984a743a761a587a3a273817387a182a19671a471a371a6217621
private theorem box27686_29_gram2482_checked : box27686_29_gram2482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2480_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2482_run (by decide +kernel)

def box27686_29_gram2480 : Tree 12 := .split 44 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a073807391436372a3715371437170313270 1 10 (136203488554297) box27686_29_gram2481 box27686_29_gram2482
private theorem box27686_29_gram2480_checked : box27686_29_gram2480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2479_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2480_run box27686_29_gram2480_left_eq box27686_29_gram2480_right_eq box27686_29_gram2481_checked box27686_29_gram2482_checked

private def box27686_29_gram2483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2479_right.bind (run row27686Orientation.signs 32 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5a62161a584939741a62198409740914061a5a273827321738073a653765391439043635297414031327084a743a787a3527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2483_run0 : Option (Grid 12) := box27686_29_gram2483_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2483_run0_eq : (box27686_29_gram2479_right.bind (run row27686Orientation.signs 32 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5a62161a584939741a62198409740914061a5a273827321738073a653765391439043635297414031327084a743a787a3527391436372a3715371437170313270)) = box27686_29_gram2483_run0 := by decide +kernel

private def box27686_29_gram2483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2483_run0.bind (run row27686Orientation.signs 32 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5))).map Grid.toRows)
private def box27686_29_gram2483_run32 : Option (Grid 12) := box27686_29_gram2483_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2483_run32_eq : (box27686_29_gram2483_run0.bind (run row27686Orientation.signs 32 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5)) = box27686_29_gram2483_run32 := by decide +kernel

private def box27686_29_gram2483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2483_run32.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_29_gram2483_run64 : Option (Grid 12) := box27686_29_gram2483_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2483_run64_eq : (box27686_29_gram2483_run32.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_29_gram2483_run64 := by decide +kernel

private theorem box27686_29_gram2483_run : box27686_29_gram2479_right.bind (run row27686Orientation.signs 65 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5a62161a584939741a62198409740914061a5a273827321738073a653765391439043635297414031327084a743a787a3527391436372a3715371437170313270) = box27686_29_gram2483_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5a62161a584939741a62198409740914061a5a273827321738073a653765391439043635297414031327084a743a787a3527391436372a3715371437170313270 box27686_29_gram2483_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5 box27686_29_gram2483_run32_eq (box27686_29_gram2483_run64_eq))

private def box27686_29_gram2483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2483_run64 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2483_left : Option (Grid 12) := box27686_29_gram2483_leftRows.map Grid.ofRows
private theorem box27686_29_gram2483_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2483_run64 0 0 1 10 (136203488554297) false = box27686_29_gram2483_left := by decide +kernel

private def box27686_29_gram2483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2483_run64 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2483_right : Option (Grid 12) := box27686_29_gram2483_rightRows.map Grid.ofRows
private theorem box27686_29_gram2483_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2483_run64 0 0 1 10 (136203488554297) true = box27686_29_gram2483_right := by decide +kernel

private def box27686_29_gram2484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2483_left.bind (run row27686Orientation.signs 8 0x86b996b898b69873862187a382a3a371))).map Grid.toRows)
private def box27686_29_gram2484_run0 : Option (Grid 12) := box27686_29_gram2484_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2484_run0_eq : (box27686_29_gram2483_left.bind (run row27686Orientation.signs 8 0x86b996b898b69873862187a382a3a371)) = box27686_29_gram2484_run0 := by decide +kernel

private theorem box27686_29_gram2484_run : box27686_29_gram2483_left.bind (run row27686Orientation.signs 8 0x86b996b898b69873862187a382a3a371) = box27686_29_gram2484_run0 :=
  box27686_29_gram2484_run0_eq

def box27686_29_gram2484 : Tree 12 := .close 8 0x86b996b898b69873862187a382a3a371
private theorem box27686_29_gram2484_checked : box27686_29_gram2484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2483_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2484_run (by decide +kernel)

private def box27686_29_gram2485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2483_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b661a587a38193987382738073914396718261a341a62186217621984086b984a743a798b661a587a3a273817387a19671a471a3718261a6218621))).map Grid.toRows)
private def box27686_29_gram2485_run0 : Option (Grid 12) := box27686_29_gram2485_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2485_run0_eq : (box27686_29_gram2483_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b661a587a38193987382738073914396718261a341a62186217621984086b984a743a798b661a587a3a273817387a19671a471a3718261a6218621)) = box27686_29_gram2485_run0 := by decide +kernel

private def box27686_29_gram2485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2485_run0.bind (run row27686Orientation.signs 7 0x6082807260727681608182618621))).map Grid.toRows)
private def box27686_29_gram2485_run32 : Option (Grid 12) := box27686_29_gram2485_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2485_run32_eq : (box27686_29_gram2485_run0.bind (run row27686Orientation.signs 7 0x6082807260727681608182618621)) = box27686_29_gram2485_run32 := by decide +kernel

private theorem box27686_29_gram2485_run : box27686_29_gram2483_right.bind (run row27686Orientation.signs 39 0x608280726072768160818261862186b996b898b661a587a38193987382738073914396718261a341a62186217621984086b984a743a798b661a587a3a273817387a19671a471a3718261a6218621) = box27686_29_gram2485_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x608280726072768160818261862186b996b898b661a587a38193987382738073914396718261a341a62186217621984086b984a743a798b661a587a3a273817387a19671a471a3718261a6218621 box27686_29_gram2485_run0_eq (box27686_29_gram2485_run32_eq)

def box27686_29_gram2485 : Tree 12 := .close 39 0x608280726072768160818261862186b996b898b661a587a38193987382738073914396718261a341a62186217621984086b984a743a798b661a587a3a273817387a19671a471a3718261a6218621
private theorem box27686_29_gram2485_checked : box27686_29_gram2485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2483_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2485_run (by decide +kernel)

def box27686_29_gram2483 : Tree 12 := .split 65 0x86b998b661a596718261a6218621762186b961a596718261a62186b961a59671a621762161a58193a621984084a761a587a1a62161a58193a621984061a5a62161a5a62161a584939741a62198409740914061a5a273827321738073a653765391439043635297414031327084a743a787a3527391436372a3715371437170313270 1 10 (136203488554297) box27686_29_gram2484 box27686_29_gram2485
private theorem box27686_29_gram2483_checked : box27686_29_gram2483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2479_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2483_run box27686_29_gram2483_left_eq box27686_29_gram2483_right_eq box27686_29_gram2484_checked box27686_29_gram2485_checked

def box27686_29_gram2479 : Tree 12 := .split 3 0x75a1a4717031 3 7 (50748420181868) box27686_29_gram2480 box27686_29_gram2483
private theorem box27686_29_gram2479_checked : box27686_29_gram2479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2478_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2479_run box27686_29_gram2479_left_eq box27686_29_gram2479_right_eq box27686_29_gram2480_checked box27686_29_gram2483_checked

private def box27686_29_gram2486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2478_right.bind (run row27686Orientation.signs 7 0x52736372327075a1a47143717031))).map Grid.toRows)
private def box27686_29_gram2486_run0 : Option (Grid 12) := box27686_29_gram2486_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2486_run0_eq : (box27686_29_gram2478_right.bind (run row27686Orientation.signs 7 0x52736372327075a1a47143717031)) = box27686_29_gram2486_run0 := by decide +kernel

private theorem box27686_29_gram2486_run : box27686_29_gram2478_right.bind (run row27686Orientation.signs 7 0x52736372327075a1a47143717031) = box27686_29_gram2486_run0 :=
  box27686_29_gram2486_run0_eq

private def box27686_29_gram2486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2486_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2486_left : Option (Grid 12) := box27686_29_gram2486_leftRows.map Grid.ofRows
private theorem box27686_29_gram2486_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2486_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2486_left := by decide +kernel

private def box27686_29_gram2486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2486_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2486_right : Option (Grid 12) := box27686_29_gram2486_rightRows.map Grid.ofRows
private theorem box27686_29_gram2486_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2486_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2486_right := by decide +kernel

private def box27686_29_gram2487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2486_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a2732173a621327061a57051a621a273217350737051973132709140507376539143904370515031403143a761a587a35073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2487_run0 : Option (Grid 12) := box27686_29_gram2487_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2487_run0_eq : (box27686_29_gram2486_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a2732173a621327061a57051a621a273217350737051973132709140507376539143904370515031403143a761a587a35073a6536352a3715371437170313270)) = box27686_29_gram2487_run0 := by decide +kernel

private def box27686_29_gram2487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2487_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_29_gram2487_run32 : Option (Grid 12) := box27686_29_gram2487_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2487_run32_eq : (box27686_29_gram2487_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5a62161a5a62161a5)) = box27686_29_gram2487_run32 := by decide +kernel

private theorem box27686_29_gram2487_run : box27686_29_gram2486_left.bind (run row27686Orientation.signs 39 0x61a5a62161a5a62161a5a62161a5a2732173a621327061a57051a621a273217350737051973132709140507376539143904370515031403143a761a587a35073a6536352a3715371437170313270) = box27686_29_gram2487_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a5a62161a5a62161a5a62161a5a2732173a621327061a57051a621a273217350737051973132709140507376539143904370515031403143a761a587a35073a6536352a3715371437170313270 box27686_29_gram2487_run0_eq (box27686_29_gram2487_run32_eq)

private def box27686_29_gram2487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2487_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2487_left : Option (Grid 12) := box27686_29_gram2487_leftRows.map Grid.ofRows
private theorem box27686_29_gram2487_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2487_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2487_left := by decide +kernel

private def box27686_29_gram2487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2487_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2487_right : Option (Grid 12) := box27686_29_gram2487_rightRows.map Grid.ofRows
private theorem box27686_29_gram2487_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2487_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2487_right := by decide +kernel

private def box27686_29_gram2488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2487_left.bind (run row27686Orientation.signs 21 0x96b898b696718621984086b9827381738073984084a761a587a380a387a19671a471a371a051a6217621))).map Grid.toRows)
private def box27686_29_gram2488_run0 : Option (Grid 12) := box27686_29_gram2488_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2488_run0_eq : (box27686_29_gram2487_left.bind (run row27686Orientation.signs 21 0x96b898b696718621984086b9827381738073984084a761a587a380a387a19671a471a371a051a6217621)) = box27686_29_gram2488_run0 := by decide +kernel

private theorem box27686_29_gram2488_run : box27686_29_gram2487_left.bind (run row27686Orientation.signs 21 0x96b898b696718621984086b9827381738073984084a761a587a380a387a19671a471a371a051a6217621) = box27686_29_gram2488_run0 :=
  box27686_29_gram2488_run0_eq

def box27686_29_gram2488 : Tree 12 := .close 21 0x96b898b696718621984086b9827381738073984084a761a587a380a387a19671a471a371a051a6217621
private theorem box27686_29_gram2488_checked : box27686_29_gram2488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2487_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2488_run (by decide +kernel)

private def box27686_29_gram2489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2487_right.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273827381732173a07380739143904387a19671537170514031a621762132a0984084a743a761a587a3a2738173a073807387a175a154a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_29_gram2489_run0 : Option (Grid 12) := box27686_29_gram2489_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2489_run0_eq : (box27686_29_gram2487_right.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273827381732173a07380739143904387a19671537170514031a621762132a0984084a743a761a587a3a2738173a073807387a175a154a182a1a471a371a051a621)) = box27686_29_gram2489_run0 := by decide +kernel

private def box27686_29_gram2489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2489_run0.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273))).map Grid.toRows)
private def box27686_29_gram2489_run32 : Option (Grid 12) := box27686_29_gram2489_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2489_run32_eq : (box27686_29_gram2489_run0.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273)) = box27686_29_gram2489_run32 := by decide +kernel

private def box27686_29_gram2489_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2489_run32.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a62186217621))).map Grid.toRows)
private def box27686_29_gram2489_run64 : Option (Grid 12) := box27686_29_gram2489_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2489_run64_eq : (box27686_29_gram2489_run32.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a62186217621)) = box27686_29_gram2489_run64 := by decide +kernel

private def box27686_29_gram2489_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2489_run64.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b8))).map Grid.toRows)
private def box27686_29_gram2489_run96 : Option (Grid 12) := box27686_29_gram2489_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2489_run96_eq : (box27686_29_gram2489_run64.bind (run row27686Orientation.signs 32 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b8)) = box27686_29_gram2489_run96 := by decide +kernel

private def box27686_29_gram2489_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2489_run96.bind (run row27686Orientation.signs 9 0x9265957497a396a3a983a67375635263a653))).map Grid.toRows)
private def box27686_29_gram2489_run128 : Option (Grid 12) := box27686_29_gram2489_run128Rows.map Grid.ofRows
private theorem box27686_29_gram2489_run128_eq : (box27686_29_gram2489_run96.bind (run row27686Orientation.signs 9 0x9265957497a396a3a983a67375635263a653)) = box27686_29_gram2489_run128 := by decide +kernel

private theorem box27686_29_gram2489_run : box27686_29_gram2487_right.bind (run row27686Orientation.signs 137 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273827381732173a07380739143904387a19671537170514031a621762132a0984084a743a761a587a3a2738173a073807387a175a154a182a1a471a371a051a621) = box27686_29_gram2489_run128 :=
  run_from_eq row27686Orientation.signs 32 105 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273827381732173a07380739143904387a19671537170514031a621762132a0984084a743a761a587a3a2738173a073807387a175a154a182a1a471a371a051a621 box27686_29_gram2489_run0_eq (run_from_eq row27686Orientation.signs 32 73 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273 box27686_29_gram2489_run32_eq (run_from_eq row27686Orientation.signs 32 41 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a62186217621 box27686_29_gram2489_run64_eq (run_from_eq row27686Orientation.signs 32 9 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b8 box27686_29_gram2489_run96_eq (box27686_29_gram2489_run128_eq))))

def box27686_29_gram2489 : Tree 12 := .close 137 0x9265957497a396a3a983a67375635263a653a38295627632967163718261a9409840914086b963b996b8b39884a798b661a592a390a3a983527381738073873296718261a6218621762192a032a086b996b898b661a5a27382732173967182619731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a196719731a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a5a273827381732173a07380739143904387a19671537170514031a621762132a0984084a743a761a587a3a2738173a073807387a175a154a182a1a471a371a051a621
private theorem box27686_29_gram2489_checked : box27686_29_gram2489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2487_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2489_run (by decide +kernel)

def box27686_29_gram2487 : Tree 12 := .split 39 0x61a5a62161a5a62161a5a62161a5a2732173a621327061a57051a621a273217350737051973132709140507376539143904370515031403143a761a587a35073a6536352a3715371437170313270 1 10 (136203488554297) box27686_29_gram2488 box27686_29_gram2489
private theorem box27686_29_gram2487_checked : box27686_29_gram2487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2486_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2487_run box27686_29_gram2487_left_eq box27686_29_gram2487_right_eq box27686_29_gram2488_checked box27686_29_gram2489_checked

private def box27686_29_gram2490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2486_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a521739731a6213270a2732173765391439043705150314031327043a761a55073a6536352a371537170313270))).map Grid.toRows)
private def box27686_29_gram2490_run0 : Option (Grid 12) := box27686_29_gram2490_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2490_run0_eq : (box27686_29_gram2486_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a521739731a6213270a2732173765391439043705150314031327043a761a55073a6536352a371537170313270)) = box27686_29_gram2490_run0 := by decide +kernel

private theorem box27686_29_gram2490_run : box27686_29_gram2486_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a521739731a6213270a2732173765391439043705150314031327043a761a55073a6536352a371537170313270) = box27686_29_gram2490_run0 :=
  box27686_29_gram2490_run0_eq

private def box27686_29_gram2490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2490_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2490_left : Option (Grid 12) := box27686_29_gram2490_leftRows.map Grid.ofRows
private theorem box27686_29_gram2490_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2490_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2490_left := by decide +kernel

private def box27686_29_gram2490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2490_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2490_right : Option (Grid 12) := box27686_29_gram2490_rightRows.map Grid.ofRows
private theorem box27686_29_gram2490_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2490_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2490_right := by decide +kernel

private def box27686_29_gram2491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2490_left.bind (run row27686Orientation.signs 25 0x96b898b6967186217621984086b984938273817396718471984084a7617587a380a3a073807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram2491_run0 : Option (Grid 12) := box27686_29_gram2491_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2491_run0_eq : (box27686_29_gram2490_left.bind (run row27686Orientation.signs 25 0x96b898b6967186217621984086b984938273817396718471984084a7617587a380a3a073807387a175a182a1a471a3717621)) = box27686_29_gram2491_run0 := by decide +kernel

private theorem box27686_29_gram2491_run : box27686_29_gram2490_left.bind (run row27686Orientation.signs 25 0x96b898b6967186217621984086b984938273817396718471984084a7617587a380a3a073807387a175a182a1a471a3717621) = box27686_29_gram2491_run0 :=
  box27686_29_gram2491_run0_eq

def box27686_29_gram2491 : Tree 12 := .close 25 0x96b898b6967186217621984086b984938273817396718471984084a7617587a380a3a073807387a175a182a1a471a3717621
private theorem box27686_29_gram2491_checked : box27686_29_gram2491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2490_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2491_run (by decide +kernel)

private def box27686_29_gram2492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2490_right.bind (run row27686Orientation.signs 32 0x218661a582a3a2738173a38287328261a62132a086b996b898b661a59671a05197315031a6218621984086b961a5a27382738173217380739143904396715371a621762132a0984084a743a7617587a380a3a273a073807387a175a182a1a471a371a0517621))).map Grid.toRows)
private def box27686_29_gram2492_run0 : Option (Grid 12) := box27686_29_gram2492_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2492_run0_eq : (box27686_29_gram2490_right.bind (run row27686Orientation.signs 32 0x218661a582a3a2738173a38287328261a62132a086b996b898b661a59671a05197315031a6218621984086b961a5a27382738173217380739143904396715371a621762132a0984084a743a7617587a380a3a273a073807387a175a182a1a471a371a0517621)) = box27686_29_gram2492_run0 := by decide +kernel

private def box27686_29_gram2492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2492_run0.bind (run row27686Orientation.signs 19 0x218661a582a3a2738173a38287328261a62132a086b996b898b661a59671a05197315031a621))).map Grid.toRows)
private def box27686_29_gram2492_run32 : Option (Grid 12) := box27686_29_gram2492_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2492_run32_eq : (box27686_29_gram2492_run0.bind (run row27686Orientation.signs 19 0x218661a582a3a2738173a38287328261a62132a086b996b898b661a59671a05197315031a621)) = box27686_29_gram2492_run32 := by decide +kernel

private theorem box27686_29_gram2492_run : box27686_29_gram2490_right.bind (run row27686Orientation.signs 51 0x218661a582a3a2738173a38287328261a62132a086b996b898b661a59671a05197315031a6218621984086b961a5a27382738173217380739143904396715371a621762132a0984084a743a7617587a380a3a273a073807387a175a182a1a471a371a0517621) = box27686_29_gram2492_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x218661a582a3a2738173a38287328261a62132a086b996b898b661a59671a05197315031a6218621984086b961a5a27382738173217380739143904396715371a621762132a0984084a743a7617587a380a3a273a073807387a175a182a1a471a371a0517621 box27686_29_gram2492_run0_eq (box27686_29_gram2492_run32_eq)

def box27686_29_gram2492 : Tree 12 := .close 51 0x218661a582a3a2738173a38287328261a62132a086b996b898b661a59671a05197315031a6218621984086b961a5a27382738173217380739143904396715371a621762132a0984084a743a7617587a380a3a273a073807387a175a182a1a471a371a0517621
private theorem box27686_29_gram2492_checked : box27686_29_gram2492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2490_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2492_run (by decide +kernel)

def box27686_29_gram2490 : Tree 12 := .split 27 0x61a5a62161a5a62161a521739731a6213270a2732173765391439043705150314031327043a761a55073a6536352a371537170313270 1 10 (136203488554297) box27686_29_gram2491 box27686_29_gram2492
private theorem box27686_29_gram2490_checked : box27686_29_gram2490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2486_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2490_run box27686_29_gram2490_left_eq box27686_29_gram2490_right_eq box27686_29_gram2491_checked box27686_29_gram2492_checked

def box27686_29_gram2486 : Tree 12 := .split 7 0x52736372327075a1a47143717031 3 7 (50748420181868) box27686_29_gram2487 box27686_29_gram2490
private theorem box27686_29_gram2486_checked : box27686_29_gram2486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2478_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2486_run box27686_29_gram2486_left_eq box27686_29_gram2486_right_eq box27686_29_gram2487_checked box27686_29_gram2490_checked

def box27686_29_gram2478 : Tree 12 := .split 4 0x43a787a1a471a371 1 7 (-62419363790849) box27686_29_gram2479 box27686_29_gram2486
theorem box27686_29_gram2478_checked : box27686_29_gram2478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2470_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2478_run box27686_29_gram2478_left_eq box27686_29_gram2478_right_eq box27686_29_gram2479_checked box27686_29_gram2486_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
