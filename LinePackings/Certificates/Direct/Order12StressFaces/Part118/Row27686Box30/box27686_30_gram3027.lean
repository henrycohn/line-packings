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
private def box27686_30_gram3027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3007_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_30_gram3027_run0 : Option (Grid 12) := box27686_30_gram3027_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3027_run0_eq : (box27686_30_gram3007_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_30_gram3027_run0 := by decide +kernel

private theorem box27686_30_gram3027_run : box27686_30_gram3007_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_30_gram3027_run0 :=
  box27686_30_gram3027_run0_eq

private def box27686_30_gram3027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3027_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3027_left : Option (Grid 12) := box27686_30_gram3027_leftRows.map Grid.ofRows
private theorem box27686_30_gram3027_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3027_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3027_left := by decide +kernel

private def box27686_30_gram3027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3027_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3027_right : Option (Grid 12) := box27686_30_gram3027_rightRows.map Grid.ofRows
private theorem box27686_30_gram3027_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3027_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3027_right := by decide +kernel

private def box27686_30_gram3028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3027_left.bind (run row27686Orientation.signs 9 0x63729731327032a7a67575a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram3028_run0 : Option (Grid 12) := box27686_30_gram3028_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3028_run0_eq : (box27686_30_gram3027_left.bind (run row27686Orientation.signs 9 0x63729731327032a7a67575a1a471a3717031)) = box27686_30_gram3028_run0 := by decide +kernel

private theorem box27686_30_gram3028_run : box27686_30_gram3027_left.bind (run row27686Orientation.signs 9 0x63729731327032a7a67575a1a471a3717031) = box27686_30_gram3028_run0 :=
  box27686_30_gram3028_run0_eq

private def box27686_30_gram3028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3028_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram3028_left : Option (Grid 12) := box27686_30_gram3028_leftRows.map Grid.ofRows
private theorem box27686_30_gram3028_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3028_run0 0 0 3 7 (74600751203487) false = box27686_30_gram3028_left := by decide +kernel

private def box27686_30_gram3028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3028_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram3028_right : Option (Grid 12) := box27686_30_gram3028_rightRows.map Grid.ofRows
private theorem box27686_30_gram3028_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3028_run0 0 0 3 7 (74600751203487) true = box27686_30_gram3028_right := by decide +kernel

private def box27686_30_gram3029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3028_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270))).map Grid.toRows)
private def box27686_30_gram3029_run0 : Option (Grid 12) := box27686_30_gram3029_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3029_run0_eq : (box27686_30_gram3028_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270)) = box27686_30_gram3029_run0 := by decide +kernel

private def box27686_30_gram3029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3029_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a1))).map Grid.toRows)
private def box27686_30_gram3029_run32 : Option (Grid 12) := box27686_30_gram3029_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3029_run32_eq : (box27686_30_gram3029_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a1)) = box27686_30_gram3029_run32 := by decide +kernel

private def box27686_30_gram3029_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3029_run32.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_30_gram3029_run64 : Option (Grid 12) := box27686_30_gram3029_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3029_run64_eq : (box27686_30_gram3029_run32.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_30_gram3029_run64 := by decide +kernel

private theorem box27686_30_gram3029_run : box27686_30_gram3028_left.bind (run row27686Orientation.signs 66 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270) = box27686_30_gram3029_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270 box27686_30_gram3029_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a1 box27686_30_gram3029_run32_eq (box27686_30_gram3029_run64_eq))

def box27686_30_gram3029 : Tree 12 := .close 66 0x862186b996b898b661a5a67381738732826186b963b996b8b39898b686b996b898b696718621762186b998b661a5637581939671a62186217621984086b984a761a587a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270
private theorem box27686_30_gram3029_checked : box27686_30_gram3029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3028_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3029_run (by decide +kernel)

private def box27686_30_gram3030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3028_right.bind (run row27686Orientation.signs 32 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270))).map Grid.toRows)
private def box27686_30_gram3030_run0 : Option (Grid 12) := box27686_30_gram3030_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3030_run0_eq : (box27686_30_gram3028_right.bind (run row27686Orientation.signs 32 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270)) = box27686_30_gram3030_run0 := by decide +kernel

private def box27686_30_gram3030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3030_run0.bind (run row27686Orientation.signs 32 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a1))).map Grid.toRows)
private def box27686_30_gram3030_run32 : Option (Grid 12) := box27686_30_gram3030_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3030_run32_eq : (box27686_30_gram3030_run0.bind (run row27686Orientation.signs 32 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a1)) = box27686_30_gram3030_run32 := by decide +kernel

private def box27686_30_gram3030_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3030_run32.bind (run row27686Orientation.signs 3 0x319491646493))).map Grid.toRows)
private def box27686_30_gram3030_run64 : Option (Grid 12) := box27686_30_gram3030_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3030_run64_eq : (box27686_30_gram3030_run32.bind (run row27686Orientation.signs 3 0x319491646493)) = box27686_30_gram3030_run64 := by decide +kernel

private theorem box27686_30_gram3030_run : box27686_30_gram3028_right.bind (run row27686Orientation.signs 67 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270) = box27686_30_gram3030_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270 box27686_30_gram3030_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a1 box27686_30_gram3030_run32_eq (box27686_30_gram3030_run64_eq))

def box27686_30_gram3030 : Tree 12 := .close 67 0x319491646493643163b996b8b39898b661a56375a67196716471862186b996b898b661a5a67196718621762186b998b661a5a671967186217621984086b984a761a5807387a19671a621762161758193762198409740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a3a2735273a371537170313270
private theorem box27686_30_gram3030_checked : box27686_30_gram3030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3028_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3030_run (by decide +kernel)

def box27686_30_gram3028 : Tree 12 := .split 9 0x63729731327032a7a67575a1a471a3717031 3 7 (74600751203487) box27686_30_gram3029 box27686_30_gram3030
private theorem box27686_30_gram3028_checked : box27686_30_gram3028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3027_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3028_run box27686_30_gram3028_left_eq box27686_30_gram3028_right_eq box27686_30_gram3029_checked box27686_30_gram3030_checked

private def box27686_30_gram3031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3027_right.bind (run row27686Orientation.signs 29 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_30_gram3031_run0 : Option (Grid 12) := box27686_30_gram3031_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3031_run0_eq : (box27686_30_gram3027_right.bind (run row27686Orientation.signs 29 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031)) = box27686_30_gram3031_run0 := by decide +kernel

private theorem box27686_30_gram3031_run : box27686_30_gram3027_right.bind (run row27686Orientation.signs 29 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031) = box27686_30_gram3031_run0 :=
  box27686_30_gram3031_run0_eq

def box27686_30_gram3031 : Tree 12 := .close 29 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031
private theorem box27686_30_gram3031_checked : box27686_30_gram3031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3027_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3031_run (by decide +kernel)

def box27686_30_gram3027 : Tree 12 := .split 1 0x3270 1 7 (-62734214503372) box27686_30_gram3028 box27686_30_gram3031
theorem box27686_30_gram3027_checked : box27686_30_gram3027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3007_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3027_run box27686_30_gram3027_left_eq box27686_30_gram3027_right_eq box27686_30_gram3028_checked box27686_30_gram3031_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
