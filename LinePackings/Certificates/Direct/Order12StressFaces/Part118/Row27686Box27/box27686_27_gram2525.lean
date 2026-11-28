module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2524_left.bind (run row27686Orientation.signs 4 0x92303270a3717031))).map Grid.toRows)
private def box27686_27_gram2525_run0 : Option (Grid 12) := box27686_27_gram2525_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2525_run0_eq : (box27686_27_gram2524_left.bind (run row27686Orientation.signs 4 0x92303270a3717031)) = box27686_27_gram2525_run0 := by decide +kernel

private theorem box27686_27_gram2525_run : box27686_27_gram2524_left.bind (run row27686Orientation.signs 4 0x92303270a3717031) = box27686_27_gram2525_run0 :=
  box27686_27_gram2525_run0_eq

private def box27686_27_gram2525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2525_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2525_left : Option (Grid 12) := box27686_27_gram2525_leftRows.map Grid.ofRows
private theorem box27686_27_gram2525_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2525_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2525_left := by decide +kernel

private def box27686_27_gram2525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2525_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2525_right : Option (Grid 12) := box27686_27_gram2525_rightRows.map Grid.ofRows
private theorem box27686_27_gram2525_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2525_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2525_right := by decide +kernel

private def box27686_27_gram2526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2525_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
private def box27686_27_gram2526_run0 : Option (Grid 12) := box27686_27_gram2526_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2526_run0_eq : (box27686_27_gram2525_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_27_gram2526_run0 := by decide +kernel

private theorem box27686_27_gram2526_run : box27686_27_gram2525_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_27_gram2526_run0 :=
  box27686_27_gram2526_run0_eq

private def box27686_27_gram2526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2526_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2526_left : Option (Grid 12) := box27686_27_gram2526_leftRows.map Grid.ofRows
private theorem box27686_27_gram2526_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2526_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2526_left := by decide +kernel

private def box27686_27_gram2526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2526_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2526_right : Option (Grid 12) := box27686_27_gram2526_rightRows.map Grid.ofRows
private theorem box27686_27_gram2526_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2526_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2526_right := by decide +kernel

private def box27686_27_gram2527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2526_left.bind (run row27686Orientation.signs 6 0x76536372973175a1a4717031))).map Grid.toRows)
private def box27686_27_gram2527_run0 : Option (Grid 12) := box27686_27_gram2527_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2527_run0_eq : (box27686_27_gram2526_left.bind (run row27686Orientation.signs 6 0x76536372973175a1a4717031)) = box27686_27_gram2527_run0 := by decide +kernel

private theorem box27686_27_gram2527_run : box27686_27_gram2526_left.bind (run row27686Orientation.signs 6 0x76536372973175a1a4717031) = box27686_27_gram2527_run0 :=
  box27686_27_gram2527_run0_eq

private def box27686_27_gram2527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2527_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2527_left : Option (Grid 12) := box27686_27_gram2527_leftRows.map Grid.ofRows
private theorem box27686_27_gram2527_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2527_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2527_left := by decide +kernel

private def box27686_27_gram2527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2527_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2527_right : Option (Grid 12) := box27686_27_gram2527_rightRows.map Grid.ofRows
private theorem box27686_27_gram2527_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2527_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2527_right := by decide +kernel

private def box27686_27_gram2528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2527_left.bind (run row27686Orientation.signs 25 0x6175762184a761a5a62161a5a653765363529740a27382735273217380739143904363724031327043a787a3a37153717031))).map Grid.toRows)
private def box27686_27_gram2528_run0 : Option (Grid 12) := box27686_27_gram2528_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2528_run0_eq : (box27686_27_gram2527_left.bind (run row27686Orientation.signs 25 0x6175762184a761a5a62161a5a653765363529740a27382735273217380739143904363724031327043a787a3a37153717031)) = box27686_27_gram2528_run0 := by decide +kernel

private theorem box27686_27_gram2528_run : box27686_27_gram2527_left.bind (run row27686Orientation.signs 25 0x6175762184a761a5a62161a5a653765363529740a27382735273217380739143904363724031327043a787a3a37153717031) = box27686_27_gram2528_run0 :=
  box27686_27_gram2528_run0_eq

private def box27686_27_gram2528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2528_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2528_left : Option (Grid 12) := box27686_27_gram2528_leftRows.map Grid.ofRows
private theorem box27686_27_gram2528_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2528_run0 0 0 1 10 (146834082333351) false = box27686_27_gram2528_left := by decide +kernel

private def box27686_27_gram2528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2528_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2528_right : Option (Grid 12) := box27686_27_gram2528_rightRows.map Grid.ofRows
private theorem box27686_27_gram2528_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2528_run0 0 0 1 10 (146834082333351) true = box27686_27_gram2528_right := by decide +kernel

private def box27686_27_gram2529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2528_left.bind (run row27686Orientation.signs 32 0x409884a798b6873296718261862176219840974086b961a58193987382738073984391439043967182614031a621984086b984a743a7617587a384938193a27387a175a19671a471a37176219840))).map Grid.toRows)
private def box27686_27_gram2529_run0 : Option (Grid 12) := box27686_27_gram2529_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2529_run0_eq : (box27686_27_gram2528_left.bind (run row27686Orientation.signs 32 0x409884a798b6873296718261862176219840974086b961a58193987382738073984391439043967182614031a621984086b984a743a7617587a384938193a27387a175a19671a471a37176219840)) = box27686_27_gram2529_run0 := by decide +kernel

private def box27686_27_gram2529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2529_run0.bind (run row27686Orientation.signs 7 0x409884a798b68732967182618621))).map Grid.toRows)
private def box27686_27_gram2529_run32 : Option (Grid 12) := box27686_27_gram2529_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2529_run32_eq : (box27686_27_gram2529_run0.bind (run row27686Orientation.signs 7 0x409884a798b68732967182618621)) = box27686_27_gram2529_run32 := by decide +kernel

private theorem box27686_27_gram2529_run : box27686_27_gram2528_left.bind (run row27686Orientation.signs 39 0x409884a798b6873296718261862176219840974086b961a58193987382738073984391439043967182614031a621984086b984a743a7617587a384938193a27387a175a19671a471a37176219840) = box27686_27_gram2529_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409884a798b6873296718261862176219840974086b961a58193987382738073984391439043967182614031a621984086b984a743a7617587a384938193a27387a175a19671a471a37176219840 box27686_27_gram2529_run0_eq (box27686_27_gram2529_run32_eq)

def box27686_27_gram2529 : Tree 12 := .close 39 0x409884a798b6873296718261862176219840974086b961a58193987382738073984391439043967182614031a621984086b984a743a7617587a384938193a27387a175a19671a471a37176219840
private theorem box27686_27_gram2529_checked : box27686_27_gram2529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2528_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2529_run (by decide +kernel)

private def box27686_27_gram2530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2528_right.bind (run row27686Orientation.signs 32 0x409884a798b6807287329671826186217621984086b996b884a798b661a5819387a19671a621862176219840974086b961a58193a273827380739143904387a196714031a621984084a743a732a7617587a38193a273807387a175a1a471a37176219840))).map Grid.toRows)
private def box27686_27_gram2530_run0 : Option (Grid 12) := box27686_27_gram2530_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2530_run0_eq : (box27686_27_gram2528_right.bind (run row27686Orientation.signs 32 0x409884a798b6807287329671826186217621984086b996b884a798b661a5819387a19671a621862176219840974086b961a58193a273827380739143904387a196714031a621984084a743a732a7617587a38193a273807387a175a1a471a37176219840)) = box27686_27_gram2530_run0 := by decide +kernel

private def box27686_27_gram2530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2530_run0.bind (run row27686Orientation.signs 18 0x409884a798b6807287329671826186217621984086b996b884a798b661a5819387a19671))).map Grid.toRows)
private def box27686_27_gram2530_run32 : Option (Grid 12) := box27686_27_gram2530_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2530_run32_eq : (box27686_27_gram2530_run0.bind (run row27686Orientation.signs 18 0x409884a798b6807287329671826186217621984086b996b884a798b661a5819387a19671)) = box27686_27_gram2530_run32 := by decide +kernel

private theorem box27686_27_gram2530_run : box27686_27_gram2528_right.bind (run row27686Orientation.signs 50 0x409884a798b6807287329671826186217621984086b996b884a798b661a5819387a19671a621862176219840974086b961a58193a273827380739143904387a196714031a621984084a743a732a7617587a38193a273807387a175a1a471a37176219840) = box27686_27_gram2530_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409884a798b6807287329671826186217621984086b996b884a798b661a5819387a19671a621862176219840974086b961a58193a273827380739143904387a196714031a621984084a743a732a7617587a38193a273807387a175a1a471a37176219840 box27686_27_gram2530_run0_eq (box27686_27_gram2530_run32_eq)

def box27686_27_gram2530 : Tree 12 := .close 50 0x409884a798b6807287329671826186217621984086b996b884a798b661a5819387a19671a621862176219840974086b961a58193a273827380739143904387a196714031a621984084a743a732a7617587a38193a273807387a175a1a471a37176219840
private theorem box27686_27_gram2530_checked : box27686_27_gram2530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2528_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2530_run (by decide +kernel)

def box27686_27_gram2528 : Tree 12 := .split 25 0x6175762184a761a5a62161a5a653765363529740a27382735273217380739143904363724031327043a787a3a37153717031 1 10 (146834082333351) box27686_27_gram2529 box27686_27_gram2530
private theorem box27686_27_gram2528_checked : box27686_27_gram2528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2527_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2528_run box27686_27_gram2528_left_eq box27686_27_gram2528_right_eq box27686_27_gram2529_checked box27686_27_gram2530_checked

private def box27686_27_gram2531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2527_right.bind (run row27686Orientation.signs 32 0x84a761a5807387a1a671762161a58193a6717621984084a761a5807387a1a671762161a5a62161a5a6216175762161a5a62161a58193a6537653635298409740a2738273527321738073914390434031327084a743a732a787a3a0736372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2531_run0 : Option (Grid 12) := box27686_27_gram2531_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2531_run0_eq : (box27686_27_gram2527_right.bind (run row27686Orientation.signs 32 0x84a761a5807387a1a671762161a58193a6717621984084a761a5807387a1a671762161a5a62161a5a6216175762161a5a62161a58193a6537653635298409740a2738273527321738073914390434031327084a743a732a787a3a0736372a371537170313270)) = box27686_27_gram2531_run0 := by decide +kernel

private def box27686_27_gram2531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2531_run0.bind (run row27686Orientation.signs 19 0x84a761a5807387a1a671762161a58193a6717621984084a761a5807387a1a671762161a5a621))).map Grid.toRows)
private def box27686_27_gram2531_run32 : Option (Grid 12) := box27686_27_gram2531_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2531_run32_eq : (box27686_27_gram2531_run0.bind (run row27686Orientation.signs 19 0x84a761a5807387a1a671762161a58193a6717621984084a761a5807387a1a671762161a5a621)) = box27686_27_gram2531_run32 := by decide +kernel

private theorem box27686_27_gram2531_run : box27686_27_gram2527_right.bind (run row27686Orientation.signs 51 0x84a761a5807387a1a671762161a58193a6717621984084a761a5807387a1a671762161a5a62161a5a6216175762161a5a62161a58193a6537653635298409740a2738273527321738073914390434031327084a743a732a787a3a0736372a371537170313270) = box27686_27_gram2531_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x84a761a5807387a1a671762161a58193a6717621984084a761a5807387a1a671762161a5a62161a5a6216175762161a5a62161a58193a6537653635298409740a2738273527321738073914390434031327084a743a732a787a3a0736372a371537170313270 box27686_27_gram2531_run0_eq (box27686_27_gram2531_run32_eq)

private def box27686_27_gram2531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2531_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2531_left : Option (Grid 12) := box27686_27_gram2531_leftRows.map Grid.ofRows
private theorem box27686_27_gram2531_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2531_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2531_left := by decide +kernel

private def box27686_27_gram2531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2531_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2531_right : Option (Grid 12) := box27686_27_gram2531_rightRows.map Grid.ofRows
private theorem box27686_27_gram2531_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2531_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2531_right := by decide +kernel

private def box27686_27_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2531_left.bind (run row27686Orientation.signs 32 0x409884a798b69843873296718471826186217621974086b961a5819382738073984391439043967182614031a621984086b984a743a761a587a38493a27387a19671a471a371a621))).map Grid.toRows)
private def box27686_27_gram2532_run0 : Option (Grid 12) := box27686_27_gram2532_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2532_run0_eq : (box27686_27_gram2531_left.bind (run row27686Orientation.signs 32 0x409884a798b69843873296718471826186217621974086b961a5819382738073984391439043967182614031a621984086b984a743a761a587a38493a27387a19671a471a371a621)) = box27686_27_gram2532_run0 := by decide +kernel

private def box27686_27_gram2532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2532_run0.bind (run row27686Orientation.signs 4 0x409884a798b69843))).map Grid.toRows)
private def box27686_27_gram2532_run32 : Option (Grid 12) := box27686_27_gram2532_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2532_run32_eq : (box27686_27_gram2532_run0.bind (run row27686Orientation.signs 4 0x409884a798b69843)) = box27686_27_gram2532_run32 := by decide +kernel

private theorem box27686_27_gram2532_run : box27686_27_gram2531_left.bind (run row27686Orientation.signs 36 0x409884a798b69843873296718471826186217621974086b961a5819382738073984391439043967182614031a621984086b984a743a761a587a38493a27387a19671a471a371a621) = box27686_27_gram2532_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409884a798b69843873296718471826186217621974086b961a5819382738073984391439043967182614031a621984086b984a743a761a587a38493a27387a19671a471a371a621 box27686_27_gram2532_run0_eq (box27686_27_gram2532_run32_eq)

def box27686_27_gram2532 : Tree 12 := .close 36 0x409884a798b69843873296718471826186217621974086b961a5819382738073984391439043967182614031a621984086b984a743a761a587a38493a27387a19671a471a371a621
private theorem box27686_27_gram2532_checked : box27686_27_gram2532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2531_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2532_run (by decide +kernel)

private def box27686_27_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2531_right.bind (run row27686Orientation.signs 32 0x97627691967192719761762196b898b661a592a3a671967186217621a9409840974086b984a798b661a58193a273827380739143904387a1a67196714031862176219840213086b984a743a732a761a587a38193807387a1a6719671a471a37176219840))).map Grid.toRows)
private def box27686_27_gram2533_run0 : Option (Grid 12) := box27686_27_gram2533_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2533_run0_eq : (box27686_27_gram2531_right.bind (run row27686Orientation.signs 32 0x97627691967192719761762196b898b661a592a3a671967186217621a9409840974086b984a798b661a58193a273827380739143904387a1a67196714031862176219840213086b984a743a732a761a587a38193807387a1a6719671a471a37176219840)) = box27686_27_gram2533_run0 := by decide +kernel

private def box27686_27_gram2533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2533_run0.bind (run row27686Orientation.signs 18 0x97627691967192719761762196b898b661a592a3a671967186217621a9409840974086b9))).map Grid.toRows)
private def box27686_27_gram2533_run32 : Option (Grid 12) := box27686_27_gram2533_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2533_run32_eq : (box27686_27_gram2533_run0.bind (run row27686Orientation.signs 18 0x97627691967192719761762196b898b661a592a3a671967186217621a9409840974086b9)) = box27686_27_gram2533_run32 := by decide +kernel

private theorem box27686_27_gram2533_run : box27686_27_gram2531_right.bind (run row27686Orientation.signs 50 0x97627691967192719761762196b898b661a592a3a671967186217621a9409840974086b984a798b661a58193a273827380739143904387a1a67196714031862176219840213086b984a743a732a761a587a38193807387a1a6719671a471a37176219840) = box27686_27_gram2533_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x97627691967192719761762196b898b661a592a3a671967186217621a9409840974086b984a798b661a58193a273827380739143904387a1a67196714031862176219840213086b984a743a732a761a587a38193807387a1a6719671a471a37176219840 box27686_27_gram2533_run0_eq (box27686_27_gram2533_run32_eq)

def box27686_27_gram2533 : Tree 12 := .close 50 0x97627691967192719761762196b898b661a592a3a671967186217621a9409840974086b984a798b661a58193a273827380739143904387a1a67196714031862176219840213086b984a743a732a761a587a38193807387a1a6719671a471a37176219840
private theorem box27686_27_gram2533_checked : box27686_27_gram2533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2531_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2533_run (by decide +kernel)

def box27686_27_gram2531 : Tree 12 := .split 51 0x84a761a5807387a1a671762161a58193a6717621984084a761a5807387a1a671762161a5a62161a5a6216175762161a5a62161a58193a6537653635298409740a2738273527321738073914390434031327084a743a732a787a3a0736372a371537170313270 1 10 (146834082333351) box27686_27_gram2532 box27686_27_gram2533
private theorem box27686_27_gram2531_checked : box27686_27_gram2531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2527_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2531_run box27686_27_gram2531_left_eq box27686_27_gram2531_right_eq box27686_27_gram2532_checked box27686_27_gram2533_checked

def box27686_27_gram2527 : Tree 12 := .split 6 0x76536372973175a1a4717031 3 7 (73526531741824) box27686_27_gram2528 box27686_27_gram2531
private theorem box27686_27_gram2527_checked : box27686_27_gram2527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2526_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2527_run box27686_27_gram2527_left_eq box27686_27_gram2527_right_eq box27686_27_gram2528_checked box27686_27_gram2531_checked

private def box27686_27_gram2534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2526_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031))).map Grid.toRows)
private def box27686_27_gram2534_run0 : Option (Grid 12) := box27686_27_gram2534_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2534_run0_eq : (box27686_27_gram2526_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031)) = box27686_27_gram2534_run0 := by decide +kernel

private theorem box27686_27_gram2534_run : box27686_27_gram2526_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031) = box27686_27_gram2534_run0 :=
  box27686_27_gram2534_run0_eq

private def box27686_27_gram2534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2534_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2534_left : Option (Grid 12) := box27686_27_gram2534_leftRows.map Grid.ofRows
private theorem box27686_27_gram2534_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2534_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2534_left := by decide +kernel

private def box27686_27_gram2534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2534_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2534_right : Option (Grid 12) := box27686_27_gram2534_rightRows.map Grid.ofRows
private theorem box27686_27_gram2534_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2534_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2534_right := by decide +kernel

private def box27686_27_gram2535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2534_left.bind (run row27686Orientation.signs 32 0x76216175762161752173762132a021a7a2732173973132a0974061a5a273a6537653914390436352a05150314031327043a732a752736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2535_run0 : Option (Grid 12) := box27686_27_gram2535_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2535_run0_eq : (box27686_27_gram2534_left.bind (run row27686Orientation.signs 32 0x76216175762161752173762132a021a7a2732173973132a0974061a5a273a6537653914390436352a05150314031327043a732a752736372a072a3715371437170313270)) = box27686_27_gram2535_run0 := by decide +kernel

private def box27686_27_gram2535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2535_run0.bind (run row27686Orientation.signs 2 0x76216175))).map Grid.toRows)
private def box27686_27_gram2535_run32 : Option (Grid 12) := box27686_27_gram2535_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2535_run32_eq : (box27686_27_gram2535_run0.bind (run row27686Orientation.signs 2 0x76216175)) = box27686_27_gram2535_run32 := by decide +kernel

private theorem box27686_27_gram2535_run : box27686_27_gram2534_left.bind (run row27686Orientation.signs 34 0x76216175762161752173762132a021a7a2732173973132a0974061a5a273a6537653914390436352a05150314031327043a732a752736372a072a3715371437170313270) = box27686_27_gram2535_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x76216175762161752173762132a021a7a2732173973132a0974061a5a273a6537653914390436352a05150314031327043a732a752736372a072a3715371437170313270 box27686_27_gram2535_run0_eq (box27686_27_gram2535_run32_eq)

private def box27686_27_gram2535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2535_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2535_left : Option (Grid 12) := box27686_27_gram2535_leftRows.map Grid.ofRows
private theorem box27686_27_gram2535_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2535_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2535_left := by decide +kernel

private def box27686_27_gram2535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2535_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2535_right : Option (Grid 12) := box27686_27_gram2535_rightRows.map Grid.ofRows
private theorem box27686_27_gram2535_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2535_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2535_right := by decide +kernel

private def box27686_27_gram2536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2535_left.bind (run row27686Orientation.signs 32 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621762132a0984086b921a761a5a2738273217380739143904382a196714031a621762132a0984084a743a721a7617587a380a3a273807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2536_run0 : Option (Grid 12) := box27686_27_gram2536_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2536_run0_eq : (box27686_27_gram2535_left.bind (run row27686Orientation.signs 32 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621762132a0984086b921a761a5a2738273217380739143904382a196714031a621762132a0984084a743a721a7617587a380a3a273807387a175a1a471a371a051)) = box27686_27_gram2536_run0 := by decide +kernel

private def box27686_27_gram2536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2536_run0.bind (run row27686Orientation.signs 32 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621))).map Grid.toRows)
private def box27686_27_gram2536_run32 : Option (Grid 12) := box27686_27_gram2536_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2536_run32_eq : (box27686_27_gram2536_run0.bind (run row27686Orientation.signs 32 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621)) = box27686_27_gram2536_run32 := by decide +kernel

private def box27686_27_gram2536_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2536_run32.bind (run row27686Orientation.signs 7 0x108381738073876380a270a2a082))).map Grid.toRows)
private def box27686_27_gram2536_run64 : Option (Grid 12) := box27686_27_gram2536_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2536_run64_eq : (box27686_27_gram2536_run32.bind (run row27686Orientation.signs 7 0x108381738073876380a270a2a082)) = box27686_27_gram2536_run64 := by decide +kernel

private theorem box27686_27_gram2536_run : box27686_27_gram2535_left.bind (run row27686Orientation.signs 71 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621762132a0984086b921a761a5a2738273217380739143904382a196714031a621762132a0984084a743a721a7617587a380a3a273807387a175a1a471a371a051) = box27686_27_gram2536_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621762132a0984086b921a761a5a2738273217380739143904382a196714031a621762132a0984084a743a721a7617587a380a3a273807387a175a1a471a371a051 box27686_27_gram2536_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621 box27686_27_gram2536_run32_eq (box27686_27_gram2536_run64_eq))

def box27686_27_gram2536 : Tree 12 := .close 71 0x108381738073876380a270a2a08281627632826186b963b996b8b39898b661a5827381738732967163718261a6218621762132a086b921a798b661a58193a2738273217382a196719731a6218621762132a0984086b921a761a5a2738273217380739143904382a196714031a621762132a0984084a743a721a7617587a380a3a273807387a175a1a471a371a051
private theorem box27686_27_gram2536_checked : box27686_27_gram2536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2535_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2536_run (by decide +kernel)

private def box27686_27_gram2537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2535_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0a94098409740213084a743a721a761a587a390a3a273827380739143a37253714031a62132a0a940213043a732a721a7617587a3a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2537_run0 : Option (Grid 12) := box27686_27_gram2537_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2537_run0_eq : (box27686_27_gram2535_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0a94098409740213084a743a721a761a587a390a3a273827380739143a37253714031a62132a0a940213043a732a721a7617587a3a27387a175a1a471a371a051)) = box27686_27_gram2537_run0 := by decide +kernel

private def box27686_27_gram2537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2537_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0))).map Grid.toRows)
private def box27686_27_gram2537_run32 : Option (Grid 12) := box27686_27_gram2537_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2537_run32_eq : (box27686_27_gram2537_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0)) = box27686_27_gram2537_run32 := by decide +kernel

private def box27686_27_gram2537_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2537_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_27_gram2537_run64 : Option (Grid 12) := box27686_27_gram2537_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2537_run64_eq : (box27686_27_gram2537_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_27_gram2537_run64 := by decide +kernel

private theorem box27686_27_gram2537_run : box27686_27_gram2535_right.bind (run row27686Orientation.signs 65 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0a94098409740213084a743a721a761a587a390a3a273827380739143a37253714031a62132a0a940213043a732a721a7617587a3a27387a175a1a471a371a051) = box27686_27_gram2537_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0a94098409740213084a743a721a761a587a390a3a273827380739143a37253714031a62132a0a940213043a732a721a7617587a3a27387a175a1a471a371a051 box27686_27_gram2537_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0 box27686_27_gram2537_run32_eq (box27686_27_gram2537_run64_eq))

def box27686_27_gram2537 : Tree 12 := .close 65 0x63b996b8b39898b6967163719731862198409740213086b984a721a798b661a587a390a3a27382738073914381a270a2a3729671a05197315031a6218621762132a0a94098409740213084a743a721a761a587a390a3a273827380739143a37253714031a62132a0a940213043a732a721a7617587a3a27387a175a1a471a371a051
private theorem box27686_27_gram2537_checked : box27686_27_gram2537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2535_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2537_run (by decide +kernel)

def box27686_27_gram2535 : Tree 12 := .split 34 0x76216175762161752173762132a021a7a2732173973132a0974061a5a273a6537653914390436352a05150314031327043a732a752736372a072a3715371437170313270 1 10 (146834082333351) box27686_27_gram2536 box27686_27_gram2537
private theorem box27686_27_gram2535_checked : box27686_27_gram2535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2534_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2535_run box27686_27_gram2535_left_eq box27686_27_gram2535_right_eq box27686_27_gram2536_checked box27686_27_gram2537_checked

private def box27686_27_gram2538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2534_right.bind (run row27686Orientation.signs 32 0x213061a5a671762132a0213021a7617576216175a273762132a09740213061a5a2738273a65376536352a051973150314031327032a787a3527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2538_run0 : Option (Grid 12) := box27686_27_gram2538_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2538_run0_eq : (box27686_27_gram2534_right.bind (run row27686Orientation.signs 32 0x213061a5a671762132a0213021a7617576216175a273762132a09740213061a5a2738273a65376536352a051973150314031327032a787a3527391436372a072a3715371437170313270)) = box27686_27_gram2538_run0 := by decide +kernel

private def box27686_27_gram2538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2538_run0.bind (run row27686Orientation.signs 5 0x213061a5a671762132a0))).map Grid.toRows)
private def box27686_27_gram2538_run32 : Option (Grid 12) := box27686_27_gram2538_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2538_run32_eq : (box27686_27_gram2538_run0.bind (run row27686Orientation.signs 5 0x213061a5a671762132a0)) = box27686_27_gram2538_run32 := by decide +kernel

private theorem box27686_27_gram2538_run : box27686_27_gram2534_right.bind (run row27686Orientation.signs 37 0x213061a5a671762132a0213021a7617576216175a273762132a09740213061a5a2738273a65376536352a051973150314031327032a787a3527391436372a072a3715371437170313270) = box27686_27_gram2538_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x213061a5a671762132a0213021a7617576216175a273762132a09740213061a5a2738273a65376536352a051973150314031327032a787a3527391436372a072a3715371437170313270 box27686_27_gram2538_run0_eq (box27686_27_gram2538_run32_eq)

private def box27686_27_gram2538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2538_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2538_left : Option (Grid 12) := box27686_27_gram2538_leftRows.map Grid.ofRows
private theorem box27686_27_gram2538_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2538_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2538_left := by decide +kernel

private def box27686_27_gram2538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2538_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2538_right : Option (Grid 12) := box27686_27_gram2538_rightRows.map Grid.ofRows
private theorem box27686_27_gram2538_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2538_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2538_right := by decide +kernel

private def box27686_27_gram2539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2538_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163719731862176219840213086b998b661a581938673827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a3717621))).map Grid.toRows)
private def box27686_27_gram2539_run0 : Option (Grid 12) := box27686_27_gram2539_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2539_run0_eq : (box27686_27_gram2538_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163719731862176219840213086b998b661a581938673827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a3717621)) = box27686_27_gram2539_run0 := by decide +kernel

private def box27686_27_gram2539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2539_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696716371973186217621))).map Grid.toRows)
private def box27686_27_gram2539_run32 : Option (Grid 12) := box27686_27_gram2539_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2539_run32_eq : (box27686_27_gram2539_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696716371973186217621)) = box27686_27_gram2539_run32 := by decide +kernel

private theorem box27686_27_gram2539_run : box27686_27_gram2538_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b6967163719731862176219840213086b998b661a581938673827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a3717621) = box27686_27_gram2539_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6967163719731862176219840213086b998b661a581938673827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a3717621 box27686_27_gram2539_run0_eq (box27686_27_gram2539_run32_eq)

def box27686_27_gram2539 : Tree 12 := .close 41 0x63b996b8b39898b6967163719731862176219840213086b998b661a581938673827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a3717621
private theorem box27686_27_gram2539_checked : box27686_27_gram2539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2538_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2539_run (by decide +kernel)

private def box27686_27_gram2540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2538_right.bind (run row27686Orientation.signs 32 0x63b996b8b3a898b6b3a68673ba92a372a6719671923176216321a94098402130321086b984a721a798b6b29661a587a392a390a3a2738073a372a67196718621762132a0a9409840213084a732a721a761a587a3a273807387a1a671a471a371))).map Grid.toRows)
private def box27686_27_gram2540_run0 : Option (Grid 12) := box27686_27_gram2540_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2540_run0_eq : (box27686_27_gram2538_right.bind (run row27686Orientation.signs 32 0x63b996b8b3a898b6b3a68673ba92a372a6719671923176216321a94098402130321086b984a721a798b6b29661a587a392a390a3a2738073a372a67196718621762132a0a9409840213084a732a721a761a587a3a273807387a1a671a471a371)) = box27686_27_gram2540_run0 := by decide +kernel

private def box27686_27_gram2540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2540_run0.bind (run row27686Orientation.signs 16 0x63b996b8b3a898b6b3a68673ba92a372a6719671923176216321a94098402130))).map Grid.toRows)
private def box27686_27_gram2540_run32 : Option (Grid 12) := box27686_27_gram2540_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2540_run32_eq : (box27686_27_gram2540_run0.bind (run row27686Orientation.signs 16 0x63b996b8b3a898b6b3a68673ba92a372a6719671923176216321a94098402130)) = box27686_27_gram2540_run32 := by decide +kernel

private theorem box27686_27_gram2540_run : box27686_27_gram2538_right.bind (run row27686Orientation.signs 48 0x63b996b8b3a898b6b3a68673ba92a372a6719671923176216321a94098402130321086b984a721a798b6b29661a587a392a390a3a2738073a372a67196718621762132a0a9409840213084a732a721a761a587a3a273807387a1a671a471a371) = box27686_27_gram2540_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b3a898b6b3a68673ba92a372a6719671923176216321a94098402130321086b984a721a798b6b29661a587a392a390a3a2738073a372a67196718621762132a0a9409840213084a732a721a761a587a3a273807387a1a671a471a371 box27686_27_gram2540_run0_eq (box27686_27_gram2540_run32_eq)

def box27686_27_gram2540 : Tree 12 := .close 48 0x63b996b8b3a898b6b3a68673ba92a372a6719671923176216321a94098402130321086b984a721a798b6b29661a587a392a390a3a2738073a372a67196718621762132a0a9409840213084a732a721a761a587a3a273807387a1a671a471a371
private theorem box27686_27_gram2540_checked : box27686_27_gram2540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2538_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2540_run (by decide +kernel)

def box27686_27_gram2538 : Tree 12 := .split 37 0x213061a5a671762132a0213021a7617576216175a273762132a09740213061a5a2738273a65376536352a051973150314031327032a787a3527391436372a072a3715371437170313270 1 10 (146834082333351) box27686_27_gram2539 box27686_27_gram2540
private theorem box27686_27_gram2538_checked : box27686_27_gram2538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2534_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2538_run box27686_27_gram2538_left_eq box27686_27_gram2538_right_eq box27686_27_gram2539_checked box27686_27_gram2540_checked

def box27686_27_gram2534 : Tree 12 := .split 4 0x507375a1a4717031 3 7 (73526531741824) box27686_27_gram2535 box27686_27_gram2538
private theorem box27686_27_gram2534_checked : box27686_27_gram2534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2526_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2534_run box27686_27_gram2534_left_eq box27686_27_gram2534_right_eq box27686_27_gram2535_checked box27686_27_gram2538_checked

def box27686_27_gram2526 : Tree 12 := .split 2 0x43a7a471 1 7 (-61789466856046) box27686_27_gram2527 box27686_27_gram2534
private theorem box27686_27_gram2526_checked : box27686_27_gram2526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2525_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2526_run box27686_27_gram2526_left_eq box27686_27_gram2526_right_eq box27686_27_gram2527_checked box27686_27_gram2534_checked

private def box27686_27_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2525_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_27_gram2541_run0 : Option (Grid 12) := box27686_27_gram2541_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2541_run0_eq : (box27686_27_gram2525_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_27_gram2541_run0 := by decide +kernel

private theorem box27686_27_gram2541_run : box27686_27_gram2525_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_27_gram2541_run0 :=
  box27686_27_gram2541_run0_eq

private def box27686_27_gram2541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2541_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2541_left : Option (Grid 12) := box27686_27_gram2541_leftRows.map Grid.ofRows
private theorem box27686_27_gram2541_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2541_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2541_left := by decide +kernel

private def box27686_27_gram2541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2541_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2541_right : Option (Grid 12) := box27686_27_gram2541_rightRows.map Grid.ofRows
private theorem box27686_27_gram2541_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2541_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2541_right := by decide +kernel

private def box27686_27_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2541_left.bind (run row27686Orientation.signs 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2542_run0 : Option (Grid 12) := box27686_27_gram2542_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2542_run0_eq : (box27686_27_gram2541_left.bind (run row27686Orientation.signs 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031)) = box27686_27_gram2542_run0 := by decide +kernel

private theorem box27686_27_gram2542_run : box27686_27_gram2541_left.bind (run row27686Orientation.signs 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031) = box27686_27_gram2542_run0 :=
  box27686_27_gram2542_run0_eq

private def box27686_27_gram2542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2542_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2542_left : Option (Grid 12) := box27686_27_gram2542_leftRows.map Grid.ofRows
private theorem box27686_27_gram2542_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2542_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2542_left := by decide +kernel

private def box27686_27_gram2542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2542_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2542_right : Option (Grid 12) := box27686_27_gram2542_rightRows.map Grid.ofRows
private theorem box27686_27_gram2542_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2542_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2542_right := by decide +kernel

private def box27686_27_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2542_left.bind (run row27686Orientation.signs 32 0x96b898b6967186b996b898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b996756175819396719571762198409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a37170313270))).map Grid.toRows)
private def box27686_27_gram2543_run0 : Option (Grid 12) := box27686_27_gram2543_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2543_run0_eq : (box27686_27_gram2542_left.bind (run row27686Orientation.signs 32 0x96b898b6967186b996b898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b996756175819396719571762198409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a37170313270)) = box27686_27_gram2543_run0 := by decide +kernel

private def box27686_27_gram2543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2543_run0.bind (run row27686Orientation.signs 19 0x96b898b6967186b996b898b661a59671a62186217621984086b984a798b661a587a19671a621))).map Grid.toRows)
private def box27686_27_gram2543_run32 : Option (Grid 12) := box27686_27_gram2543_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2543_run32_eq : (box27686_27_gram2543_run0.bind (run row27686Orientation.signs 19 0x96b898b6967186b996b898b661a59671a62186217621984086b984a798b661a587a19671a621)) = box27686_27_gram2543_run32 := by decide +kernel

private theorem box27686_27_gram2543_run : box27686_27_gram2542_left.bind (run row27686Orientation.signs 51 0x96b898b6967186b996b898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b996756175819396719571762198409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a37170313270) = box27686_27_gram2543_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b6967186b996b898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b996756175819396719571762198409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a37170313270 box27686_27_gram2543_run0_eq (box27686_27_gram2543_run32_eq)

def box27686_27_gram2543 : Tree 12 := .close 51 0x96b898b6967186b996b898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b996756175819396719571762198409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a37170313270
private theorem box27686_27_gram2543_checked : box27686_27_gram2543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2542_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2543_run (by decide +kernel)

private def box27686_27_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2542_right.bind (run row27686Orientation.signs 32 0x816281328691967198619761826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961a5967581939571a621762198409740213061a5a27382738073914390434031a6213270213084a743a732a761a587a3a273a6536352a371537170313270))).map Grid.toRows)
private def box27686_27_gram2544_run0 : Option (Grid 12) := box27686_27_gram2544_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2544_run0_eq : (box27686_27_gram2542_right.bind (run row27686Orientation.signs 32 0x816281328691967198619761826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961a5967581939571a621762198409740213061a5a27382738073914390434031a6213270213084a743a732a761a587a3a273a6536352a371537170313270)) = box27686_27_gram2544_run0 := by decide +kernel

private def box27686_27_gram2544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2544_run0.bind (run row27686Orientation.signs 22 0x816281328691967198619761826186b996b898b661a5a67196718621762186b998b661a5a671967186217621))).map Grid.toRows)
private def box27686_27_gram2544_run32 : Option (Grid 12) := box27686_27_gram2544_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2544_run32_eq : (box27686_27_gram2544_run0.bind (run row27686Orientation.signs 22 0x816281328691967198619761826186b996b898b661a5a67196718621762186b998b661a5a671967186217621)) = box27686_27_gram2544_run32 := by decide +kernel

private theorem box27686_27_gram2544_run : box27686_27_gram2542_right.bind (run row27686Orientation.signs 54 0x816281328691967198619761826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961a5967581939571a621762198409740213061a5a27382738073914390434031a6213270213084a743a732a761a587a3a273a6536352a371537170313270) = box27686_27_gram2544_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x816281328691967198619761826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961a5967581939571a621762198409740213061a5a27382738073914390434031a6213270213084a743a732a761a587a3a273a6536352a371537170313270 box27686_27_gram2544_run0_eq (box27686_27_gram2544_run32_eq)

def box27686_27_gram2544 : Tree 12 := .close 54 0x816281328691967198619761826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961a5967581939571a621762198409740213061a5a27382738073914390434031a6213270213084a743a732a761a587a3a273a6536352a371537170313270
private theorem box27686_27_gram2544_checked : box27686_27_gram2544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2542_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2544_run (by decide +kernel)

def box27686_27_gram2542 : Tree 12 := .split 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031 3 7 (73526531741824) box27686_27_gram2543 box27686_27_gram2544
private theorem box27686_27_gram2542_checked : box27686_27_gram2542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2541_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2542_run box27686_27_gram2542_left_eq box27686_27_gram2542_right_eq box27686_27_gram2543_checked box27686_27_gram2544_checked

private def box27686_27_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2541_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_27_gram2545_run0 : Option (Grid 12) := box27686_27_gram2545_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2545_run0_eq : (box27686_27_gram2541_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031)) = box27686_27_gram2545_run0 := by decide +kernel

private theorem box27686_27_gram2545_run : box27686_27_gram2541_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031) = box27686_27_gram2545_run0 :=
  box27686_27_gram2545_run0_eq

def box27686_27_gram2545 : Tree 12 := .close 27 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031
private theorem box27686_27_gram2545_checked : box27686_27_gram2545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2541_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2545_run (by decide +kernel)

def box27686_27_gram2541 : Tree 12 := .split 1 0x87a1 1 7 (-61789466856046) box27686_27_gram2542 box27686_27_gram2545
private theorem box27686_27_gram2541_checked : box27686_27_gram2541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2525_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2541_run box27686_27_gram2541_left_eq box27686_27_gram2541_right_eq box27686_27_gram2542_checked box27686_27_gram2545_checked

def box27686_27_gram2525 : Tree 12 := .split 4 0x92303270a3717031 1 10 (152481891742644) box27686_27_gram2526 box27686_27_gram2541
theorem box27686_27_gram2525_checked : box27686_27_gram2525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2524_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2525_run box27686_27_gram2525_left_eq box27686_27_gram2525_right_eq box27686_27_gram2526_checked box27686_27_gram2541_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
