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
private theorem box27686_29_gram2873_run : box27686_29_gram2853_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2853_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2853_right

private def box27686_29_gram2873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2853_right 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2873_left : Option (Grid 12) := box27686_29_gram2873_leftRows.map Grid.ofRows
private theorem box27686_29_gram2873_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2853_right 0 0 1 7 (-62419363790849) false = box27686_29_gram2873_left := by decide +kernel

private def box27686_29_gram2873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2853_right 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2873_right : Option (Grid 12) := box27686_29_gram2873_rightRows.map Grid.ofRows
private theorem box27686_29_gram2873_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2853_right 0 0 1 7 (-62419363790849) true = box27686_29_gram2873_right := by decide +kernel

private def box27686_29_gram2874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2873_left.bind (run row27686Orientation.signs 8 0x637276a2a2739731327075a1a4717031))).map Grid.toRows)
private def box27686_29_gram2874_run0 : Option (Grid 12) := box27686_29_gram2874_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2874_run0_eq : (box27686_29_gram2873_left.bind (run row27686Orientation.signs 8 0x637276a2a2739731327075a1a4717031)) = box27686_29_gram2874_run0 := by decide +kernel

private theorem box27686_29_gram2874_run : box27686_29_gram2873_left.bind (run row27686Orientation.signs 8 0x637276a2a2739731327075a1a4717031) = box27686_29_gram2874_run0 :=
  box27686_29_gram2874_run0_eq

private def box27686_29_gram2874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2874_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2874_left : Option (Grid 12) := box27686_29_gram2874_leftRows.map Grid.ofRows
private theorem box27686_29_gram2874_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2874_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2874_left := by decide +kernel

private def box27686_29_gram2874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2874_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2874_right : Option (Grid 12) := box27686_29_gram2874_rightRows.map Grid.ofRows
private theorem box27686_29_gram2874_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2874_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2874_right := by decide +kernel

private def box27686_29_gram2875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2874_left.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a5637586b996b898b69671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270))).map Grid.toRows)
private def box27686_29_gram2875_run0 : Option (Grid 12) := box27686_29_gram2875_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2875_run0_eq : (box27686_29_gram2874_left.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a5637586b996b898b69671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270)) = box27686_29_gram2875_run0 := by decide +kernel

private def box27686_29_gram2875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2875_run0.bind (run row27686Orientation.signs 27 0x963163b996b8b39898b661a5637586b996b898b69671a6218621762186b998b661a581939671a62186217621984086b984a761a58073))).map Grid.toRows)
private def box27686_29_gram2875_run32 : Option (Grid 12) := box27686_29_gram2875_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2875_run32_eq : (box27686_29_gram2875_run0.bind (run row27686Orientation.signs 27 0x963163b996b8b39898b661a5637586b996b898b69671a6218621762186b998b661a581939671a62186217621984086b984a761a58073)) = box27686_29_gram2875_run32 := by decide +kernel

private theorem box27686_29_gram2875_run : box27686_29_gram2874_left.bind (run row27686Orientation.signs 59 0x963163b996b8b39898b661a5637586b996b898b69671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270) = box27686_29_gram2875_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x963163b996b8b39898b661a5637586b996b898b69671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270 box27686_29_gram2875_run0_eq (box27686_29_gram2875_run32_eq)

def box27686_29_gram2875 : Tree 12 := .close 59 0x963163b996b8b39898b661a5637586b996b898b69671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270
private theorem box27686_29_gram2875_checked : box27686_29_gram2875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2874_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2875_run (by decide +kernel)

private def box27686_29_gram2876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2874_right.bind (run row27686Orientation.signs 32 0x409884a798b690838072873296718261862186b996b898b661a5a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270))).map Grid.toRows)
private def box27686_29_gram2876_run0 : Option (Grid 12) := box27686_29_gram2876_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2876_run0_eq : (box27686_29_gram2874_right.bind (run row27686Orientation.signs 32 0x409884a798b690838072873296718261862186b996b898b661a5a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270)) = box27686_29_gram2876_run0 := by decide +kernel

private def box27686_29_gram2876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2876_run0.bind (run row27686Orientation.signs 30 0x409884a798b690838072873296718261862186b996b898b661a5a67196718621762186b998b661a58193a671967186217621984086b984a761a58073))).map Grid.toRows)
private def box27686_29_gram2876_run32 : Option (Grid 12) := box27686_29_gram2876_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2876_run32_eq : (box27686_29_gram2876_run0.bind (run row27686Orientation.signs 30 0x409884a798b690838072873296718261862186b996b898b661a5a67196718621762186b998b661a58193a671967186217621984086b984a761a58073)) = box27686_29_gram2876_run32 := by decide +kernel

private theorem box27686_29_gram2876_run : box27686_29_gram2874_right.bind (run row27686Orientation.signs 62 0x409884a798b690838072873296718261862186b996b898b661a5a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270) = box27686_29_gram2876_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x409884a798b690838072873296718261862186b996b898b661a5a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270 box27686_29_gram2876_run0_eq (box27686_29_gram2876_run32_eq)

def box27686_29_gram2876 : Tree 12 := .close 62 0x409884a798b690838072873296718261862186b996b898b661a5a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270
private theorem box27686_29_gram2876_checked : box27686_29_gram2876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2874_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2876_run (by decide +kernel)

def box27686_29_gram2874 : Tree 12 := .split 8 0x637276a2a2739731327075a1a4717031 3 7 (74241901894555) box27686_29_gram2875 box27686_29_gram2876
private theorem box27686_29_gram2874_checked : box27686_29_gram2874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2873_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2874_run box27686_29_gram2874_left_eq box27686_29_gram2874_right_eq box27686_29_gram2875_checked box27686_29_gram2876_checked

private def box27686_29_gram2877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2873_right.bind (run row27686Orientation.signs 25 0x312032a721a7a273a372a3212130321021a7a273a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_29_gram2877_run0 : Option (Grid 12) := box27686_29_gram2877_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2877_run0_eq : (box27686_29_gram2873_right.bind (run row27686Orientation.signs 25 0x312032a721a7a273a372a3212130321021a7a273a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031)) = box27686_29_gram2877_run0 := by decide +kernel

private theorem box27686_29_gram2877_run : box27686_29_gram2873_right.bind (run row27686Orientation.signs 25 0x312032a721a7a273a372a3212130321021a7a273a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031) = box27686_29_gram2877_run0 :=
  box27686_29_gram2877_run0_eq

def box27686_29_gram2877 : Tree 12 := .close 25 0x312032a721a7a273a372a3212130321021a7a273a3212130321021a7a27332a02130a27332a032a7a273a073a072a3717031
private theorem box27686_29_gram2877_checked : box27686_29_gram2877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2873_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2877_run (by decide +kernel)

def box27686_29_gram2873 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram2874 box27686_29_gram2877
theorem box27686_29_gram2873_checked : box27686_29_gram2873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2853_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2873_run box27686_29_gram2873_left_eq box27686_29_gram2873_right_eq box27686_29_gram2874_checked box27686_29_gram2877_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
