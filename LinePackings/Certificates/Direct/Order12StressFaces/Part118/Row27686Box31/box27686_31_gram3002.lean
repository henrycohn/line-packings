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
private theorem box27686_31_gram3002_run : box27686_31_gram2980_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2980_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2980_right

private def box27686_31_gram3002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2980_right 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3002_left : Option (Grid 12) := box27686_31_gram3002_leftRows.map Grid.ofRows
private theorem box27686_31_gram3002_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2980_right 0 0 1 7 (-63048999460579) false = box27686_31_gram3002_left := by decide +kernel

private def box27686_31_gram3002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2980_right 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3002_right : Option (Grid 12) := box27686_31_gram3002_rightRows.map Grid.ofRows
private theorem box27686_31_gram3002_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2980_right 0 0 1 7 (-63048999460579) true = box27686_31_gram3002_right := by decide +kernel

private def box27686_31_gram3003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3002_left.bind (run row27686Orientation.signs 13 0x6372a051503153714031327043a7a675507375a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram3003_run0 : Option (Grid 12) := box27686_31_gram3003_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3003_run0_eq : (box27686_31_gram3002_left.bind (run row27686Orientation.signs 13 0x6372a051503153714031327043a7a675507375a1a471a3717031)) = box27686_31_gram3003_run0 := by decide +kernel

private theorem box27686_31_gram3003_run : box27686_31_gram3002_left.bind (run row27686Orientation.signs 13 0x6372a051503153714031327043a7a675507375a1a471a3717031) = box27686_31_gram3003_run0 :=
  box27686_31_gram3003_run0_eq

private def box27686_31_gram3003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3003_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram3003_left : Option (Grid 12) := box27686_31_gram3003_leftRows.map Grid.ofRows
private theorem box27686_31_gram3003_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3003_run0 0 0 3 7 (63243988010995) false = box27686_31_gram3003_left := by decide +kernel

private def box27686_31_gram3003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3003_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram3003_right : Option (Grid 12) := box27686_31_gram3003_rightRows.map Grid.ofRows
private theorem box27686_31_gram3003_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3003_run0 0 0 3 7 (63243988010995) true = box27686_31_gram3003_right := by decide +kernel

private def box27686_31_gram3004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3003_left.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0a9409840974061a597a3a27321738073a653765391439043635287a18471a0515031403132a03270a94084a743a787a381a352739043a072a371537170313270))).map Grid.toRows)
private def box27686_31_gram3004_run0 : Option (Grid 12) := box27686_31_gram3004_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3004_run0_eq : (box27686_31_gram3003_left.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0a9409840974061a597a3a27321738073a653765391439043635287a18471a0515031403132a03270a94084a743a787a381a352739043a072a371537170313270)) = box27686_31_gram3004_run0 := by decide +kernel

private def box27686_31_gram3004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3004_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0))).map Grid.toRows)
private def box27686_31_gram3004_run32 : Option (Grid 12) := box27686_31_gram3004_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3004_run32_eq : (box27686_31_gram3004_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0)) = box27686_31_gram3004_run32 := by decide +kernel

private def box27686_31_gram3004_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3004_run32.bind (run row27686Orientation.signs 11 0x869186b996b898b686b996b898b686b996b898b68621))).map Grid.toRows)
private def box27686_31_gram3004_run64 : Option (Grid 12) := box27686_31_gram3004_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3004_run64_eq : (box27686_31_gram3004_run32.bind (run row27686Orientation.signs 11 0x869186b996b898b686b996b898b686b996b898b68621)) = box27686_31_gram3004_run64 := by decide +kernel

private theorem box27686_31_gram3004_run : box27686_31_gram3003_left.bind (run row27686Orientation.signs 75 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0a9409840974061a597a3a27321738073a653765391439043635287a18471a0515031403132a03270a94084a743a787a381a352739043a072a371537170313270) = box27686_31_gram3004_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0a9409840974061a597a3a27321738073a653765391439043635287a18471a0515031403132a03270a94084a743a787a381a352739043a072a371537170313270 box27686_31_gram3004_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0 box27686_31_gram3004_run32_eq (box27686_31_gram3004_run64_eq))

def box27686_31_gram3004 : Tree 12 := .close 75 0x869186b996b898b686b996b898b686b996b898b6862186b996b898b6967186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a621762161a5a62161a597a39873a2738273a62132a0a9409840974061a597a3a27321738073a653765391439043635287a18471a0515031403132a03270a94084a743a787a381a352739043a072a371537170313270
private theorem box27686_31_gram3004_checked : box27686_31_gram3004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3003_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3004_run (by decide +kernel)

private def box27686_31_gram3005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3003_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a6219840974061a5a273827321738073a653765391439043635287a184714031327084a743a732a787a381a3a2735273a072a37197317031))).map Grid.toRows)
private def box27686_31_gram3005_run0 : Option (Grid 12) := box27686_31_gram3005_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3005_run0_eq : (box27686_31_gram3003_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a6219840974061a5a273827321738073a653765391439043635287a184714031327084a743a732a787a381a3a2735273a072a37197317031)) = box27686_31_gram3005_run0 := by decide +kernel

private def box27686_31_gram3005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3005_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_31_gram3005_run32 : Option (Grid 12) := box27686_31_gram3005_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3005_run32_eq : (box27686_31_gram3005_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_31_gram3005_run32 := by decide +kernel

private theorem box27686_31_gram3005_run : box27686_31_gram3003_right.bind (run row27686Orientation.signs 33 0x61a5a62161a5a62161a5a6219840974061a5a273827321738073a653765391439043635287a184714031327084a743a732a787a381a3a2735273a072a37197317031) = box27686_31_gram3005_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a62161a5a62161a5a6219840974061a5a273827321738073a653765391439043635287a184714031327084a743a732a787a381a3a2735273a072a37197317031 box27686_31_gram3005_run0_eq (box27686_31_gram3005_run32_eq)

private def box27686_31_gram3005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3005_run32 0 0 1 10 (159278395721530) false).map Grid.toRows)
private def box27686_31_gram3005_left : Option (Grid 12) := box27686_31_gram3005_leftRows.map Grid.ofRows
private theorem box27686_31_gram3005_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3005_run32 0 0 1 10 (159278395721530) false = box27686_31_gram3005_left := by decide +kernel

private def box27686_31_gram3005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3005_run32 0 0 1 10 (159278395721530) true).map Grid.toRows)
private def box27686_31_gram3005_right : Option (Grid 12) := box27686_31_gram3005_rightRows.map Grid.ofRows
private theorem box27686_31_gram3005_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3005_run32 0 0 1 10 (159278395721530) true = box27686_31_gram3005_right := by decide +kernel

private def box27686_31_gram3006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3005_left.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b69671862176219840974086b998b661a581939143904396714031a62186217621984086b984a743a761a5807387a19671a471a6217621))).map Grid.toRows)
private def box27686_31_gram3006_run0 : Option (Grid 12) := box27686_31_gram3006_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3006_run0_eq : (box27686_31_gram3005_left.bind (run row27686Orientation.signs 32 0x869186b996b898b686b996b898b69671862176219840974086b998b661a581939143904396714031a62186217621984086b984a743a761a5807387a19671a471a6217621)) = box27686_31_gram3006_run0 := by decide +kernel

private def box27686_31_gram3006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3006_run0.bind (run row27686Orientation.signs 2 0x869186b9))).map Grid.toRows)
private def box27686_31_gram3006_run32 : Option (Grid 12) := box27686_31_gram3006_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3006_run32_eq : (box27686_31_gram3006_run0.bind (run row27686Orientation.signs 2 0x869186b9)) = box27686_31_gram3006_run32 := by decide +kernel

private theorem box27686_31_gram3006_run : box27686_31_gram3005_left.bind (run row27686Orientation.signs 34 0x869186b996b898b686b996b898b69671862176219840974086b998b661a581939143904396714031a62186217621984086b984a743a761a5807387a19671a471a6217621) = box27686_31_gram3006_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x869186b996b898b686b996b898b69671862176219840974086b998b661a581939143904396714031a62186217621984086b984a743a761a5807387a19671a471a6217621 box27686_31_gram3006_run0_eq (box27686_31_gram3006_run32_eq)

def box27686_31_gram3006 : Tree 12 := .close 34 0x869186b996b898b686b996b898b69671862176219840974086b998b661a581939143904396714031a62186217621984086b984a743a761a5807387a19671a471a6217621
private theorem box27686_31_gram3006_checked : box27686_31_gram3006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3005_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3006_run (by decide +kernel)

private def box27686_31_gram3007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3005_right.bind (run row27686Orientation.signs 32 0x98b696718621762198409740213086b996b821a798b661a597a380a3a27382739143904370a29671a0314031a6218621762132a0a9409840213086b984a743a732a721a761a5a67587a381a380a39873a27387a175a180a19671a471a371a031a6217621))).map Grid.toRows)
private def box27686_31_gram3007_run0 : Option (Grid 12) := box27686_31_gram3007_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3007_run0_eq : (box27686_31_gram3005_right.bind (run row27686Orientation.signs 32 0x98b696718621762198409740213086b996b821a798b661a597a380a3a27382739143904370a29671a0314031a6218621762132a0a9409840213086b984a743a732a721a761a5a67587a381a380a39873a27387a175a180a19671a471a371a031a6217621)) = box27686_31_gram3007_run0 := by decide +kernel

private def box27686_31_gram3007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3007_run0.bind (run row27686Orientation.signs 18 0x98b696718621762198409740213086b996b821a798b661a597a380a3a273827391439043))).map Grid.toRows)
private def box27686_31_gram3007_run32 : Option (Grid 12) := box27686_31_gram3007_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3007_run32_eq : (box27686_31_gram3007_run0.bind (run row27686Orientation.signs 18 0x98b696718621762198409740213086b996b821a798b661a597a380a3a273827391439043)) = box27686_31_gram3007_run32 := by decide +kernel

private theorem box27686_31_gram3007_run : box27686_31_gram3005_right.bind (run row27686Orientation.signs 50 0x98b696718621762198409740213086b996b821a798b661a597a380a3a27382739143904370a29671a0314031a6218621762132a0a9409840213086b984a743a732a721a761a5a67587a381a380a39873a27387a175a180a19671a471a371a031a6217621) = box27686_31_gram3007_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b696718621762198409740213086b996b821a798b661a597a380a3a27382739143904370a29671a0314031a6218621762132a0a9409840213086b984a743a732a721a761a5a67587a381a380a39873a27387a175a180a19671a471a371a031a6217621 box27686_31_gram3007_run0_eq (box27686_31_gram3007_run32_eq)

def box27686_31_gram3007 : Tree 12 := .close 50 0x98b696718621762198409740213086b996b821a798b661a597a380a3a27382739143904370a29671a0314031a6218621762132a0a9409840213086b984a743a732a721a761a5a67587a381a380a39873a27387a175a180a19671a471a371a031a6217621
private theorem box27686_31_gram3007_checked : box27686_31_gram3007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3005_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3007_run (by decide +kernel)

def box27686_31_gram3005 : Tree 12 := .split 33 0x61a5a62161a5a62161a5a6219840974061a5a273827321738073a653765391439043635287a184714031327084a743a732a787a381a3a2735273a072a37197317031 1 10 (159278395721530) box27686_31_gram3006 box27686_31_gram3007
private theorem box27686_31_gram3005_checked : box27686_31_gram3005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3003_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3005_run box27686_31_gram3005_left_eq box27686_31_gram3005_right_eq box27686_31_gram3006_checked box27686_31_gram3007_checked

def box27686_31_gram3003 : Tree 12 := .split 13 0x6372a051503153714031327043a7a675507375a1a471a3717031 3 7 (63243988010995) box27686_31_gram3004 box27686_31_gram3005
private theorem box27686_31_gram3003_checked : box27686_31_gram3003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3002_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3003_run box27686_31_gram3003_left_eq box27686_31_gram3003_right_eq box27686_31_gram3004_checked box27686_31_gram3005_checked

private def box27686_31_gram3008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3002_right.bind (run row27686Orientation.signs 29 0x61a52173a62132a0a94021a761a5a2732173a653635232a0a2735273637287a15371a0314031327043a732a7a67587a3a07275a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram3008_run0 : Option (Grid 12) := box27686_31_gram3008_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3008_run0_eq : (box27686_31_gram3002_right.bind (run row27686Orientation.signs 29 0x61a52173a62132a0a94021a761a5a2732173a653635232a0a2735273637287a15371a0314031327043a732a7a67587a3a07275a1a471a3717031)) = box27686_31_gram3008_run0 := by decide +kernel

private theorem box27686_31_gram3008_run : box27686_31_gram3002_right.bind (run row27686Orientation.signs 29 0x61a52173a62132a0a94021a761a5a2732173a653635232a0a2735273637287a15371a0314031327043a732a7a67587a3a07275a1a471a3717031) = box27686_31_gram3008_run0 :=
  box27686_31_gram3008_run0_eq

private def box27686_31_gram3008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3008_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram3008_left : Option (Grid 12) := box27686_31_gram3008_leftRows.map Grid.ofRows
private theorem box27686_31_gram3008_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3008_run0 0 0 3 7 (63243988010995) false = box27686_31_gram3008_left := by decide +kernel

private def box27686_31_gram3008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3008_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram3008_right : Option (Grid 12) := box27686_31_gram3008_rightRows.map Grid.ofRows
private theorem box27686_31_gram3008_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3008_run0 0 0 3 7 (63243988010995) true = box27686_31_gram3008_right := by decide +kernel

private def box27686_31_gram3009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3008_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0213086b996b821a798b661a597a3a273827381a296719731a6218621762132a0a9409840213021a761a597a390a380a3a2738273914380a18471a0314031a62132a0a940213084a743a732a721a761a587a381a390a3a273a072a37143717031a621))).map Grid.toRows)
private def box27686_31_gram3009_run0 : Option (Grid 12) := box27686_31_gram3009_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3009_run0_eq : (box27686_31_gram3008_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0213086b996b821a798b661a597a3a273827381a296719731a6218621762132a0a9409840213021a761a597a390a380a3a2738273914380a18471a0314031a62132a0a940213084a743a732a721a761a587a381a390a3a273a072a37143717031a621)) = box27686_31_gram3009_run0 := by decide +kernel

private def box27686_31_gram3009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3009_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6967186217621632132a0213086b996b821a798b661a597a3a273827381a296719731a6218621762132a0a940))).map Grid.toRows)
private def box27686_31_gram3009_run32 : Option (Grid 12) := box27686_31_gram3009_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3009_run32_eq : (box27686_31_gram3009_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6967186217621632132a0213086b996b821a798b661a597a3a273827381a296719731a6218621762132a0a940)) = box27686_31_gram3009_run32 := by decide +kernel

private theorem box27686_31_gram3009_run : box27686_31_gram3008_left.bind (run row27686Orientation.signs 58 0x63b996b8b39898b6967186217621632132a0213086b996b821a798b661a597a3a273827381a296719731a6218621762132a0a9409840213021a761a597a390a380a3a2738273914380a18471a0314031a62132a0a940213084a743a732a721a761a587a381a390a3a273a072a37143717031a621) = box27686_31_gram3009_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b6967186217621632132a0213086b996b821a798b661a597a3a273827381a296719731a6218621762132a0a9409840213021a761a597a390a380a3a2738273914380a18471a0314031a62132a0a940213084a743a732a721a761a587a381a390a3a273a072a37143717031a621 box27686_31_gram3009_run0_eq (box27686_31_gram3009_run32_eq)

def box27686_31_gram3009 : Tree 12 := .close 58 0x63b996b8b39898b6967186217621632132a0213086b996b821a798b661a597a3a273827381a296719731a6218621762132a0a9409840213021a761a597a390a380a3a2738273914380a18471a0314031a62132a0a940213084a743a732a721a761a587a381a390a3a273a072a37143717031a621
private theorem box27686_31_gram3009_checked : box27686_31_gram3009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3008_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3009_run (by decide +kernel)

private def box27686_31_gram3010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3008_right.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a661a5a273a37296719731a62186217621a321632198402130321021a761a5a27382738073914381a282a180a184714031a62132a0213084a743a732a721a761a587a381a390a3a2738273a072a37143717031a621))).map Grid.toRows)
private def box27686_31_gram3010_run0 : Option (Grid 12) := box27686_31_gram3010_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3010_run0_eq : (box27686_31_gram3008_right.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a661a5a273a37296719731a62186217621a321632198402130321021a761a5a27382738073914381a282a180a184714031a62132a0213084a743a732a721a761a587a381a390a3a2738273a072a37143717031a621)) = box27686_31_gram3010_run0 := by decide +kernel

private def box27686_31_gram3010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3010_run0.bind (run row27686Orientation.signs 19 0x63212130321063b996b832a721a798b6b3a661a5a273a37296719731a62186217621a3216321))).map Grid.toRows)
private def box27686_31_gram3010_run32 : Option (Grid 12) := box27686_31_gram3010_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3010_run32_eq : (box27686_31_gram3010_run0.bind (run row27686Orientation.signs 19 0x63212130321063b996b832a721a798b6b3a661a5a273a37296719731a62186217621a3216321)) = box27686_31_gram3010_run32 := by decide +kernel

private theorem box27686_31_gram3010_run : box27686_31_gram3008_right.bind (run row27686Orientation.signs 51 0x63212130321063b996b832a721a798b6b3a661a5a273a37296719731a62186217621a321632198402130321021a761a5a27382738073914381a282a180a184714031a62132a0213084a743a732a721a761a587a381a390a3a2738273a072a37143717031a621) = box27686_31_gram3010_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63212130321063b996b832a721a798b6b3a661a5a273a37296719731a62186217621a321632198402130321021a761a5a27382738073914381a282a180a184714031a62132a0213084a743a732a721a761a587a381a390a3a2738273a072a37143717031a621 box27686_31_gram3010_run0_eq (box27686_31_gram3010_run32_eq)

def box27686_31_gram3010 : Tree 12 := .close 51 0x63212130321063b996b832a721a798b6b3a661a5a273a37296719731a62186217621a321632198402130321021a761a5a27382738073914381a282a180a184714031a62132a0213084a743a732a721a761a587a381a390a3a2738273a072a37143717031a621
private theorem box27686_31_gram3010_checked : box27686_31_gram3010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3008_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3010_run (by decide +kernel)

def box27686_31_gram3008 : Tree 12 := .split 29 0x61a52173a62132a0a94021a761a5a2732173a653635232a0a2735273637287a15371a0314031327043a732a7a67587a3a07275a1a471a3717031 3 7 (63243988010995) box27686_31_gram3009 box27686_31_gram3010
private theorem box27686_31_gram3008_checked : box27686_31_gram3008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3002_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3008_run box27686_31_gram3008_left_eq box27686_31_gram3008_right_eq box27686_31_gram3009_checked box27686_31_gram3010_checked

def box27686_31_gram3002 : Tree 12 := .split 0 0x0 1 7 (-63048999460579) box27686_31_gram3003 box27686_31_gram3008
theorem box27686_31_gram3002_checked : box27686_31_gram3002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2980_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3002_run box27686_31_gram3002_left_eq box27686_31_gram3002_right_eq box27686_31_gram3003_checked box27686_31_gram3008_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
