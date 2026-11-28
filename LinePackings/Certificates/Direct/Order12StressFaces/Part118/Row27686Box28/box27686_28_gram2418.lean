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
private def box27686_28_gram2418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2417_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_28_gram2418_run0 : Option (Grid 12) := box27686_28_gram2418_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2418_run0_eq : (box27686_28_gram2417_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_28_gram2418_run0 := by decide +kernel

private theorem box27686_28_gram2418_run : box27686_28_gram2417_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_28_gram2418_run0 :=
  box27686_28_gram2418_run0_eq

private def box27686_28_gram2418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2418_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2418_left : Option (Grid 12) := box27686_28_gram2418_leftRows.map Grid.ofRows
private theorem box27686_28_gram2418_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2418_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2418_left := by decide +kernel

private def box27686_28_gram2418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2418_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2418_right : Option (Grid 12) := box27686_28_gram2418_rightRows.map Grid.ofRows
private theorem box27686_28_gram2418_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2418_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2418_right := by decide +kernel

private def box27686_28_gram2419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2418_left.bind (run row27686Orientation.signs 8 0x91436372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2419_run0 : Option (Grid 12) := box27686_28_gram2419_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2419_run0_eq : (box27686_28_gram2418_left.bind (run row27686Orientation.signs 8 0x91436372327043a775a1a471a3717031)) = box27686_28_gram2419_run0 := by decide +kernel

private theorem box27686_28_gram2419_run : box27686_28_gram2418_left.bind (run row27686Orientation.signs 8 0x91436372327043a775a1a471a3717031) = box27686_28_gram2419_run0 :=
  box27686_28_gram2419_run0_eq

private def box27686_28_gram2419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2419_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2419_left : Option (Grid 12) := box27686_28_gram2419_leftRows.map Grid.ofRows
private theorem box27686_28_gram2419_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2419_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2419_left := by decide +kernel

private def box27686_28_gram2419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2419_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2419_right : Option (Grid 12) := box27686_28_gram2419_rightRows.map Grid.ofRows
private theorem box27686_28_gram2419_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2419_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2419_right := by decide +kernel

private def box27686_28_gram2420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2419_left.bind (run row27686Orientation.signs 32 0x86b998b6862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a62161a5a621762161a5a62161a5a621973198409740914061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a37153714371973170313270))).map Grid.toRows)
private def box27686_28_gram2420_run0 : Option (Grid 12) := box27686_28_gram2420_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2420_run0_eq : (box27686_28_gram2419_left.bind (run row27686Orientation.signs 32 0x86b998b6862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a62161a5a621762161a5a62161a5a621973198409740914061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a37153714371973170313270)) = box27686_28_gram2420_run0 := by decide +kernel

private def box27686_28_gram2420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2420_run0.bind (run row27686Orientation.signs 23 0x86b998b6862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a62161a5a621))).map Grid.toRows)
private def box27686_28_gram2420_run32 : Option (Grid 12) := box27686_28_gram2420_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2420_run32_eq : (box27686_28_gram2420_run0.bind (run row27686Orientation.signs 23 0x86b998b6862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a62161a5a621)) = box27686_28_gram2420_run32 := by decide +kernel

private theorem box27686_28_gram2420_run : box27686_28_gram2419_left.bind (run row27686Orientation.signs 55 0x86b998b6862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a62161a5a621762161a5a62161a5a621973198409740914061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a37153714371973170313270) = box27686_28_gram2420_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86b998b6862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a62161a5a621762161a5a62161a5a621973198409740914061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a37153714371973170313270 box27686_28_gram2420_run0_eq (box27686_28_gram2420_run32_eq)

private def box27686_28_gram2420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2420_run32 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2420_left : Option (Grid 12) := box27686_28_gram2420_leftRows.map Grid.ofRows
private theorem box27686_28_gram2420_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2420_run32 0 0 1 10 (147143773887987) false = box27686_28_gram2420_left := by decide +kernel

private def box27686_28_gram2420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2420_run32 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2420_right : Option (Grid 12) := box27686_28_gram2420_rightRows.map Grid.ofRows
private theorem box27686_28_gram2420_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2420_run32 0 0 1 10 (147143773887987) true = box27686_28_gram2420_right := by decide +kernel

private def box27686_28_gram2421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2420_left.bind (run row27686Orientation.signs 32 0x86b996b898b698738732967182619731862176219740914086b996b898b661a587a3827381739143904396718261a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6217621))).map Grid.toRows)
private def box27686_28_gram2421_run0 : Option (Grid 12) := box27686_28_gram2421_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2421_run0_eq : (box27686_28_gram2420_left.bind (run row27686Orientation.signs 32 0x86b996b898b698738732967182619731862176219740914086b996b898b661a587a3827381739143904396718261a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6217621)) = box27686_28_gram2421_run0 := by decide +kernel

private def box27686_28_gram2421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2421_run0.bind (run row27686Orientation.signs 11 0x86b996b898b698738732967182619731862176219740))).map Grid.toRows)
private def box27686_28_gram2421_run32 : Option (Grid 12) := box27686_28_gram2421_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2421_run32_eq : (box27686_28_gram2421_run0.bind (run row27686Orientation.signs 11 0x86b996b898b698738732967182619731862176219740)) = box27686_28_gram2421_run32 := by decide +kernel

private theorem box27686_28_gram2421_run : box27686_28_gram2420_left.bind (run row27686Orientation.signs 43 0x86b996b898b698738732967182619731862176219740914086b996b898b661a587a3827381739143904396718261a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6217621) = box27686_28_gram2421_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b698738732967182619731862176219740914086b996b898b661a587a3827381739143904396718261a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6217621 box27686_28_gram2421_run0_eq (box27686_28_gram2421_run32_eq)

def box27686_28_gram2421 : Tree 12 := .close 43 0x86b996b898b698738732967182619731862176219740914086b996b898b661a587a3827381739143904396718261a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6217621
private theorem box27686_28_gram2421_checked : box27686_28_gram2421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2420_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2421_run (by decide +kernel)

private def box27686_28_gram2422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2420_right.bind (run row27686Orientation.signs 32 0x409884a798b680738732967182614031862186b996b898b661a58193987391439671a62186217621984086b984a743a798b661a587a3a273817387a1a471a371))).map Grid.toRows)
private def box27686_28_gram2422_run0 : Option (Grid 12) := box27686_28_gram2422_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2422_run0_eq : (box27686_28_gram2420_right.bind (run row27686Orientation.signs 32 0x409884a798b680738732967182614031862186b996b898b661a58193987391439671a62186217621984086b984a743a798b661a587a3a273817387a1a471a371)) = box27686_28_gram2422_run0 := by decide +kernel

private theorem box27686_28_gram2422_run : box27686_28_gram2420_right.bind (run row27686Orientation.signs 32 0x409884a798b680738732967182614031862186b996b898b661a58193987391439671a62186217621984086b984a743a798b661a587a3a273817387a1a471a371) = box27686_28_gram2422_run0 :=
  box27686_28_gram2422_run0_eq

def box27686_28_gram2422 : Tree 12 := .close 32 0x409884a798b680738732967182614031862186b996b898b661a58193987391439671a62186217621984086b984a743a798b661a587a3a273817387a1a471a371
private theorem box27686_28_gram2422_checked : box27686_28_gram2422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2420_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2422_run (by decide +kernel)

def box27686_28_gram2420 : Tree 12 := .split 55 0x86b998b6862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a59671a62161a5a621762161a5a62161a5a621973198409740914061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a37153714371973170313270 1 10 (147143773887987) box27686_28_gram2421 box27686_28_gram2422
private theorem box27686_28_gram2420_checked : box27686_28_gram2420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2419_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2420_run box27686_28_gram2420_left_eq box27686_28_gram2420_right_eq box27686_28_gram2421_checked box27686_28_gram2422_checked

private def box27686_28_gram2423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2419_right.bind (run row27686Orientation.signs 32 0x86b998b661a586b998b686b998b69671a6218621762186b998b661a59671a621862186b961a59671a621762161a5a62161a5a62161a5a62161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a371537197317031))).map Grid.toRows)
private def box27686_28_gram2423_run0 : Option (Grid 12) := box27686_28_gram2423_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2423_run0_eq : (box27686_28_gram2419_right.bind (run row27686Orientation.signs 32 0x86b998b661a586b998b686b998b69671a6218621762186b998b661a59671a621862186b961a59671a621762161a5a62161a5a62161a5a62161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a371537197317031)) = box27686_28_gram2423_run0 := by decide +kernel

private def box27686_28_gram2423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2423_run0.bind (run row27686Orientation.signs 24 0x86b998b661a586b998b686b998b69671a6218621762186b998b661a59671a621862186b961a59671a621762161a5a621))).map Grid.toRows)
private def box27686_28_gram2423_run32 : Option (Grid 12) := box27686_28_gram2423_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2423_run32_eq : (box27686_28_gram2423_run0.bind (run row27686Orientation.signs 24 0x86b998b661a586b998b686b998b69671a6218621762186b998b661a59671a621862186b961a59671a621762161a5a621)) = box27686_28_gram2423_run32 := by decide +kernel

private theorem box27686_28_gram2423_run : box27686_28_gram2419_right.bind (run row27686Orientation.signs 56 0x86b998b661a586b998b686b998b69671a6218621762186b998b661a59671a621862186b961a59671a621762161a5a62161a5a62161a5a62161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a371537197317031) = box27686_28_gram2423_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86b998b661a586b998b686b998b69671a6218621762186b998b661a59671a621862186b961a59671a621762161a5a62161a5a62161a5a62161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a371537197317031 box27686_28_gram2423_run0_eq (box27686_28_gram2423_run32_eq)

private def box27686_28_gram2423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2423_run32 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2423_left : Option (Grid 12) := box27686_28_gram2423_leftRows.map Grid.ofRows
private theorem box27686_28_gram2423_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2423_run32 0 0 1 10 (147143773887987) false = box27686_28_gram2423_left := by decide +kernel

private def box27686_28_gram2423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2423_run32 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2423_right : Option (Grid 12) := box27686_28_gram2423_rightRows.map Grid.ofRows
private theorem box27686_28_gram2423_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2423_run32 0 0 1 10 (147143773887987) true = box27686_28_gram2423_right := by decide +kernel

private def box27686_28_gram2424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2423_left.bind (run row27686Orientation.signs 32 0x97619731762196b898b661a59873914396719731a621862176219840974086b943a798b661a587a38193a27382738073914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6218621))).map Grid.toRows)
private def box27686_28_gram2424_run0 : Option (Grid 12) := box27686_28_gram2424_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2424_run0_eq : (box27686_28_gram2423_left.bind (run row27686Orientation.signs 32 0x97619731762196b898b661a59873914396719731a621862176219840974086b943a798b661a587a38193a27382738073914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6218621)) = box27686_28_gram2424_run0 := by decide +kernel

private def box27686_28_gram2424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2424_run0.bind (run row27686Orientation.signs 15 0x97619731762196b898b661a59873914396719731a6218621762198409740))).map Grid.toRows)
private def box27686_28_gram2424_run32 : Option (Grid 12) := box27686_28_gram2424_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2424_run32_eq : (box27686_28_gram2424_run0.bind (run row27686Orientation.signs 15 0x97619731762196b898b661a59873914396719731a6218621762198409740)) = box27686_28_gram2424_run32 := by decide +kernel

private theorem box27686_28_gram2424_run : box27686_28_gram2423_left.bind (run row27686Orientation.signs 47 0x97619731762196b898b661a59873914396719731a621862176219840974086b943a798b661a587a38193a27382738073914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6218621) = box27686_28_gram2424_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x97619731762196b898b661a59873914396719731a621862176219840974086b943a798b661a587a38193a27382738073914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6218621 box27686_28_gram2424_run0_eq (box27686_28_gram2424_run32_eq)

def box27686_28_gram2424 : Tree 12 := .close 47 0x97619731762196b898b661a59873914396719731a621862176219840974086b943a798b661a587a38193a27382738073914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a6218621
private theorem box27686_28_gram2424_checked : box27686_28_gram2424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2423_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2424_run (by decide +kernel)

private def box27686_28_gram2425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2423_right.bind (run row27686Orientation.signs 32 0x97619731762196b898b661a598739671a6218621974086b998b661a5819382739143904396714031a6218621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2425_run0 : Option (Grid 12) := box27686_28_gram2425_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2425_run0_eq : (box27686_28_gram2423_right.bind (run row27686Orientation.signs 32 0x97619731762196b898b661a598739671a6218621974086b998b661a5819382739143904396714031a6218621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_28_gram2425_run0 := by decide +kernel

private def box27686_28_gram2425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2425_run0.bind (run row27686Orientation.signs 1 0x9761))).map Grid.toRows)
private def box27686_28_gram2425_run32 : Option (Grid 12) := box27686_28_gram2425_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2425_run32_eq : (box27686_28_gram2425_run0.bind (run row27686Orientation.signs 1 0x9761)) = box27686_28_gram2425_run32 := by decide +kernel

private theorem box27686_28_gram2425_run : box27686_28_gram2423_right.bind (run row27686Orientation.signs 33 0x97619731762196b898b661a598739671a6218621974086b998b661a5819382739143904396714031a6218621984084a743a761a587a3a273807387a1a471a371a621) = box27686_28_gram2425_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x97619731762196b898b661a598739671a6218621974086b998b661a5819382739143904396714031a6218621984084a743a761a587a3a273807387a1a471a371a621 box27686_28_gram2425_run0_eq (box27686_28_gram2425_run32_eq)

def box27686_28_gram2425 : Tree 12 := .close 33 0x97619731762196b898b661a598739671a6218621974086b998b661a5819382739143904396714031a6218621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_28_gram2425_checked : box27686_28_gram2425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2423_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2425_run (by decide +kernel)

def box27686_28_gram2423 : Tree 12 := .split 56 0x86b998b661a586b998b686b998b69671a6218621762186b998b661a59671a621862186b961a59671a621762161a5a62161a5a62161a5a62161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635282a14031327084a743a787a35273a371537197317031 1 10 (147143773887987) box27686_28_gram2424 box27686_28_gram2425
private theorem box27686_28_gram2423_checked : box27686_28_gram2423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2419_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2423_run box27686_28_gram2423_left_eq box27686_28_gram2423_right_eq box27686_28_gram2424_checked box27686_28_gram2425_checked

def box27686_28_gram2419 : Tree 12 := .split 8 0x91436372327043a775a1a471a3717031 3 7 (50360198565897) box27686_28_gram2420 box27686_28_gram2423
private theorem box27686_28_gram2419_checked : box27686_28_gram2419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2418_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2419_run box27686_28_gram2419_left_eq box27686_28_gram2419_right_eq box27686_28_gram2420_checked box27686_28_gram2423_checked

private def box27686_28_gram2426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2418_right.bind (run row27686Orientation.signs 15 0x615270515031527321735073765363725371327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2426_run0 : Option (Grid 12) := box27686_28_gram2426_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2426_run0_eq : (box27686_28_gram2418_right.bind (run row27686Orientation.signs 15 0x615270515031527321735073765363725371327043a775a1a471a3717031)) = box27686_28_gram2426_run0 := by decide +kernel

private theorem box27686_28_gram2426_run : box27686_28_gram2418_right.bind (run row27686Orientation.signs 15 0x615270515031527321735073765363725371327043a775a1a471a3717031) = box27686_28_gram2426_run0 :=
  box27686_28_gram2426_run0_eq

private def box27686_28_gram2426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2426_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2426_left : Option (Grid 12) := box27686_28_gram2426_leftRows.map Grid.ofRows
private theorem box27686_28_gram2426_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2426_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2426_left := by decide +kernel

private def box27686_28_gram2426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2426_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2426_right : Option (Grid 12) := box27686_28_gram2426_rightRows.map Grid.ofRows
private theorem box27686_28_gram2426_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2426_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2426_right := by decide +kernel

private def box27686_28_gram2427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2426_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a273817387a12173a07391439043705150314031a62132a043a787a3a2732173a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2427_run0 : Option (Grid 12) := box27686_28_gram2427_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2427_run0_eq : (box27686_28_gram2426_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a273817387a12173a07391439043705150314031a62132a043a787a3a2732173a073a072a3715371437170313270)) = box27686_28_gram2427_run0 := by decide +kernel

private def box27686_28_gram2427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2427_run0.bind (run row27686Orientation.signs 5 0x61a5a621762161a5a273))).map Grid.toRows)
private def box27686_28_gram2427_run32 : Option (Grid 12) := box27686_28_gram2427_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2427_run32_eq : (box27686_28_gram2427_run0.bind (run row27686Orientation.signs 5 0x61a5a621762161a5a273)) = box27686_28_gram2427_run32 := by decide +kernel

private theorem box27686_28_gram2427_run : box27686_28_gram2426_left.bind (run row27686Orientation.signs 37 0x61a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a273817387a12173a07391439043705150314031a62132a043a787a3a2732173a073a072a3715371437170313270) = box27686_28_gram2427_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a273817387a12173a07391439043705150314031a62132a043a787a3a2732173a073a072a3715371437170313270 box27686_28_gram2427_run0_eq (box27686_28_gram2427_run32_eq)

private def box27686_28_gram2427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2427_run32 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2427_left : Option (Grid 12) := box27686_28_gram2427_leftRows.map Grid.ofRows
private theorem box27686_28_gram2427_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2427_run32 0 0 1 10 (147143773887987) false = box27686_28_gram2427_left := by decide +kernel

private def box27686_28_gram2427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2427_run32 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2427_right : Option (Grid 12) := box27686_28_gram2427_rightRows.map Grid.ofRows
private theorem box27686_28_gram2427_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2427_run32 0 0 1 10 (147143773887987) true = box27686_28_gram2427_right := by decide +kernel

private def box27686_28_gram2428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2427_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a27382735273817321738073914387a196715371a05197314031862132a0a9409840914084a743a761a587a3a27381738073507387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_28_gram2428_run0 : Option (Grid 12) := box27686_28_gram2428_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2428_run0_eq : (box27686_28_gram2427_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a27382735273817321738073914387a196715371a05197314031862132a0a9409840914084a743a761a587a3a27381738073507387a175a182a1a471a371a051a621)) = box27686_28_gram2428_run0 := by decide +kernel

private def box27686_28_gram2428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2428_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a273))).map Grid.toRows)
private def box27686_28_gram2428_run32 : Option (Grid 12) := box27686_28_gram2428_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2428_run32_eq : (box27686_28_gram2428_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a273)) = box27686_28_gram2428_run32 := by decide +kernel

private def box27686_28_gram2428_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2428_run32.bind (run row27686Orientation.signs 11 0x6431649063b960a996b8b39898b661a590a396716471))).map Grid.toRows)
private def box27686_28_gram2428_run64 : Option (Grid 12) := box27686_28_gram2428_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2428_run64_eq : (box27686_28_gram2428_run32.bind (run row27686Orientation.signs 11 0x6431649063b960a996b8b39898b661a590a396716471)) = box27686_28_gram2428_run64 := by decide +kernel

private theorem box27686_28_gram2428_run : box27686_28_gram2427_left.bind (run row27686Orientation.signs 75 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a27382735273817321738073914387a196715371a05197314031862132a0a9409840914084a743a761a587a3a27381738073507387a175a182a1a471a371a051a621) = box27686_28_gram2428_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a27382735273817321738073914387a196715371a05197314031862132a0a9409840914084a743a761a587a3a27381738073507387a175a182a1a471a371a051a621 box27686_28_gram2428_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a273 box27686_28_gram2428_run32_eq (box27686_28_gram2428_run64_eq))

def box27686_28_gram2428 : Tree 12 := .close 75 0x6431649063b960a996b8b39898b661a590a396716471a62186217621a940984086b996b884a798b661a590a3a27382732173605287a19671a05197315031a6218621762132a0a9409840914086b984a798b690a3a27382735273817321738073914387a196715371a05197314031862132a0a9409840914084a743a761a587a3a27381738073507387a175a182a1a471a371a051a621
private theorem box27686_28_gram2428_checked : box27686_28_gram2428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2427_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2428_run (by decide +kernel)

private def box27686_28_gram2429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2427_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a560529671a62186217621a940984086b998b661a590a3a2738273527381732173807387a19671847164719731a621862132a0a9409840914084a761a587a3a2738173a073807387a175a1a371a051a621))).map Grid.toRows)
private def box27686_28_gram2429_run0 : Option (Grid 12) := box27686_28_gram2429_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2429_run0_eq : (box27686_28_gram2427_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a560529671a62186217621a940984086b998b661a590a3a2738273527381732173807387a19671847164719731a621862132a0a9409840914084a761a587a3a2738173a073807387a175a1a371a051a621)) = box27686_28_gram2429_run0 := by decide +kernel

private def box27686_28_gram2429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2429_run0.bind (run row27686Orientation.signs 16 0x6431649063b960a996b8b39898b661a560529671a62186217621a940984086b9))).map Grid.toRows)
private def box27686_28_gram2429_run32 : Option (Grid 12) := box27686_28_gram2429_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2429_run32_eq : (box27686_28_gram2429_run0.bind (run row27686Orientation.signs 16 0x6431649063b960a996b8b39898b661a560529671a62186217621a940984086b9)) = box27686_28_gram2429_run32 := by decide +kernel

private theorem box27686_28_gram2429_run : box27686_28_gram2427_right.bind (run row27686Orientation.signs 48 0x6431649063b960a996b8b39898b661a560529671a62186217621a940984086b998b661a590a3a2738273527381732173807387a19671847164719731a621862132a0a9409840914084a761a587a3a2738173a073807387a175a1a371a051a621) = box27686_28_gram2429_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x6431649063b960a996b8b39898b661a560529671a62186217621a940984086b998b661a590a3a2738273527381732173807387a19671847164719731a621862132a0a9409840914084a761a587a3a2738173a073807387a175a1a371a051a621 box27686_28_gram2429_run0_eq (box27686_28_gram2429_run32_eq)

def box27686_28_gram2429 : Tree 12 := .close 48 0x6431649063b960a996b8b39898b661a560529671a62186217621a940984086b998b661a590a3a2738273527381732173807387a19671847164719731a621862132a0a9409840914084a761a587a3a2738173a073807387a175a1a371a051a621
private theorem box27686_28_gram2429_checked : box27686_28_gram2429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2427_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2429_run (by decide +kernel)

def box27686_28_gram2427 : Tree 12 := .split 37 0x61a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a273817387a12173a07391439043705150314031a62132a043a787a3a2732173a073a072a3715371437170313270 1 10 (147143773887987) box27686_28_gram2428 box27686_28_gram2429
private theorem box27686_28_gram2427_checked : box27686_28_gram2427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2426_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2427_run box27686_28_gram2427_left_eq box27686_28_gram2427_right_eq box27686_28_gram2428_checked box27686_28_gram2429_checked

private def box27686_28_gram2430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2426_right.bind (run row27686Orientation.signs 32 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a273817321739143904387a1a0515031403132a043a787a3a273a073a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2430_run0 : Option (Grid 12) := box27686_28_gram2430_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2430_run0_eq : (box27686_28_gram2426_right.bind (run row27686Orientation.signs 32 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a273817321739143904387a1a0515031403132a043a787a3a273a073a072a371537143717031)) = box27686_28_gram2430_run0 := by decide +kernel

private def box27686_28_gram2430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2430_run0.bind (run row27686Orientation.signs 5 0x61a5a621762161a58273))).map Grid.toRows)
private def box27686_28_gram2430_run32 : Option (Grid 12) := box27686_28_gram2430_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2430_run32_eq : (box27686_28_gram2430_run0.bind (run row27686Orientation.signs 5 0x61a5a621762161a58273)) = box27686_28_gram2430_run32 := by decide +kernel

private theorem box27686_28_gram2430_run : box27686_28_gram2426_right.bind (run row27686Orientation.signs 37 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a273817321739143904387a1a0515031403132a043a787a3a273a073a072a371537143717031) = box27686_28_gram2430_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a273817321739143904387a1a0515031403132a043a787a3a273a073a072a371537143717031 box27686_28_gram2430_run0_eq (box27686_28_gram2430_run32_eq)

private def box27686_28_gram2430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2430_run32 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2430_left : Option (Grid 12) := box27686_28_gram2430_leftRows.map Grid.ofRows
private theorem box27686_28_gram2430_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2430_run32 0 0 1 10 (147143773887987) false = box27686_28_gram2430_left := by decide +kernel

private def box27686_28_gram2430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2430_run32 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2430_right : Option (Grid 12) := box27686_28_gram2430_rightRows.map Grid.ofRows
private theorem box27686_28_gram2430_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2430_run32 0 0 1 10 (147143773887987) true = box27686_28_gram2430_right := by decide +kernel

private def box27686_28_gram2431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2430_left.bind (run row27686Orientation.signs 32 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a798b661a590a3a2738273817321738073914387a1967153714031a621862132a0a940984084a743a761a587a3a2738173807387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_28_gram2431_run0 : Option (Grid 12) := box27686_28_gram2431_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2431_run0_eq : (box27686_28_gram2430_left.bind (run row27686Orientation.signs 32 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a798b661a590a3a2738273817321738073914387a1967153714031a621862132a0a940984084a743a761a587a3a2738173807387a175a182a1a471a371a051a621)) = box27686_28_gram2431_run0 := by decide +kernel

private def box27686_28_gram2431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2431_run0.bind (run row27686Orientation.signs 32 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a7))).map Grid.toRows)
private def box27686_28_gram2431_run32 : Option (Grid 12) := box27686_28_gram2431_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2431_run32_eq : (box27686_28_gram2431_run0.bind (run row27686Orientation.signs 32 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a7)) = box27686_28_gram2431_run32 := by decide +kernel

private def box27686_28_gram2431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2431_run32.bind (run row27686Orientation.signs 21 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273))).map Grid.toRows)
private def box27686_28_gram2431_run64 : Option (Grid 12) := box27686_28_gram2431_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2431_run64_eq : (box27686_28_gram2431_run32.bind (run row27686Orientation.signs 21 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273)) = box27686_28_gram2431_run64 := by decide +kernel

private theorem box27686_28_gram2431_run : box27686_28_gram2430_left.bind (run row27686Orientation.signs 85 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a798b661a590a3a2738273817321738073914387a1967153714031a621862132a0a940984084a743a761a587a3a2738173807387a175a182a1a471a371a051a621) = box27686_28_gram2431_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a798b661a590a3a2738273817321738073914387a1967153714031a621862132a0a940984084a743a761a587a3a2738173807387a175a182a1a471a371a051a621 box27686_28_gram2431_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a7 box27686_28_gram2431_run32_eq (box27686_28_gram2431_run64_eq))

def box27686_28_gram2431 : Tree 12 := .close 85 0x70627631603163b996b8b39898b661a59671a62186217621984086b996b884a798b661a590a3a2738273217387a19671a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a19671a05197315031a6218621762132a0a940984086b984a798b661a590a3a2738273817321738073914387a1967153714031a621862132a0a940984084a743a761a587a3a2738173807387a175a182a1a471a371a051a621
private theorem box27686_28_gram2431_checked : box27686_28_gram2431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2430_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2431_run (by decide +kernel)

private def box27686_28_gram2432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2430_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862186b996b898b661a582739671a6218621762132a0984086b984a798b661a590a3a2738273817321738073914387a19671a621862132a0a940984084a743a761a587a3a2738173807387a1a471a371a051a621))).map Grid.toRows)
private def box27686_28_gram2432_run0 : Option (Grid 12) := box27686_28_gram2432_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2432_run0_eq : (box27686_28_gram2430_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862186b996b898b661a582739671a6218621762132a0984086b984a798b661a590a3a2738273817321738073914387a19671a621862132a0a940984084a743a761a587a3a2738173807387a1a471a371a051a621)) = box27686_28_gram2432_run0 := by decide +kernel

private def box27686_28_gram2432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2432_run0.bind (run row27686Orientation.signs 14 0x96b898b696719731862186b996b898b661a582739671a62186217621))).map Grid.toRows)
private def box27686_28_gram2432_run32 : Option (Grid 12) := box27686_28_gram2432_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2432_run32_eq : (box27686_28_gram2432_run0.bind (run row27686Orientation.signs 14 0x96b898b696719731862186b996b898b661a582739671a62186217621)) = box27686_28_gram2432_run32 := by decide +kernel

private theorem box27686_28_gram2432_run : box27686_28_gram2430_right.bind (run row27686Orientation.signs 46 0x96b898b696719731862186b996b898b661a582739671a6218621762132a0984086b984a798b661a590a3a2738273817321738073914387a19671a621862132a0a940984084a743a761a587a3a2738173807387a1a471a371a051a621) = box27686_28_gram2432_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b696719731862186b996b898b661a582739671a6218621762132a0984086b984a798b661a590a3a2738273817321738073914387a19671a621862132a0a940984084a743a761a587a3a2738173807387a1a471a371a051a621 box27686_28_gram2432_run0_eq (box27686_28_gram2432_run32_eq)

def box27686_28_gram2432 : Tree 12 := .close 46 0x96b898b696719731862186b996b898b661a582739671a6218621762132a0984086b984a798b661a590a3a2738273817321738073914387a19671a621862132a0a940984084a743a761a587a3a2738173807387a1a471a371a051a621
private theorem box27686_28_gram2432_checked : box27686_28_gram2432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2430_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2432_run (by decide +kernel)

def box27686_28_gram2430 : Tree 12 := .split 37 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a273817321739143904387a1a0515031403132a043a787a3a273a073a072a371537143717031 1 10 (147143773887987) box27686_28_gram2431 box27686_28_gram2432
private theorem box27686_28_gram2430_checked : box27686_28_gram2430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2426_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2430_run box27686_28_gram2430_left_eq box27686_28_gram2430_right_eq box27686_28_gram2431_checked box27686_28_gram2432_checked

def box27686_28_gram2426 : Tree 12 := .split 15 0x615270515031527321735073765363725371327043a775a1a471a3717031 3 7 (50360198565897) box27686_28_gram2427 box27686_28_gram2430
private theorem box27686_28_gram2426_checked : box27686_28_gram2426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2418_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2426_run box27686_28_gram2426_left_eq box27686_28_gram2426_right_eq box27686_28_gram2427_checked box27686_28_gram2430_checked

def box27686_28_gram2418 : Tree 12 := .split 1 0x87a1 1 7 (-62104447762052) box27686_28_gram2419 box27686_28_gram2426
theorem box27686_28_gram2418_checked : box27686_28_gram2418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2417_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2418_run box27686_28_gram2418_left_eq box27686_28_gram2418_right_eq box27686_28_gram2419_checked box27686_28_gram2426_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
