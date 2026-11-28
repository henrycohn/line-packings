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
private theorem box27686_31_gram3237_run : box27686_31_gram3217_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3217_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3217_right

private def box27686_31_gram3237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3217_right 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3237_left : Option (Grid 12) := box27686_31_gram3237_leftRows.map Grid.ofRows
private theorem box27686_31_gram3237_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3217_right 0 0 1 7 (-63048999460579) false = box27686_31_gram3237_left := by decide +kernel

private def box27686_31_gram3237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3217_right 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3237_right : Option (Grid 12) := box27686_31_gram3237_rightRows.map Grid.ofRows
private theorem box27686_31_gram3237_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3217_right 0 0 1 7 (-63048999460579) true = box27686_31_gram3237_right := by decide +kernel

private def box27686_31_gram3238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3237_left.bind (run row27686Orientation.signs 10 0x637287a19731327032a7a27375a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram3238_run0 : Option (Grid 12) := box27686_31_gram3238_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3238_run0_eq : (box27686_31_gram3237_left.bind (run row27686Orientation.signs 10 0x637287a19731327032a7a27375a1a471a3717031)) = box27686_31_gram3238_run0 := by decide +kernel

private theorem box27686_31_gram3238_run : box27686_31_gram3237_left.bind (run row27686Orientation.signs 10 0x637287a19731327032a7a27375a1a471a3717031) = box27686_31_gram3238_run0 :=
  box27686_31_gram3238_run0_eq

private def box27686_31_gram3238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3238_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3238_left : Option (Grid 12) := box27686_31_gram3238_leftRows.map Grid.ofRows
private theorem box27686_31_gram3238_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3238_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3238_left := by decide +kernel

private def box27686_31_gram3238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3238_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3238_right : Option (Grid 12) := box27686_31_gram3238_rightRows.map Grid.ofRows
private theorem box27686_31_gram3238_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3238_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3238_right := by decide +kernel

private def box27686_31_gram3239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3238_left.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b961a59671a62176216175762198409740213061a5a27382738073a653765391439043635287a184714031327084a743a732a787a381a35273a371537170313270))).map Grid.toRows)
private def box27686_31_gram3239_run0 : Option (Grid 12) := box27686_31_gram3239_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3239_run0_eq : (box27686_31_gram3238_left.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b961a59671a62176216175762198409740213061a5a27382738073a653765391439043635287a184714031327084a743a732a787a381a35273a371537170313270)) = box27686_31_gram3239_run0 := by decide +kernel

private def box27686_31_gram3239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3239_run0.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b9))).map Grid.toRows)
private def box27686_31_gram3239_run32 : Option (Grid 12) := box27686_31_gram3239_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3239_run32_eq : (box27686_31_gram3239_run0.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b9)) = box27686_31_gram3239_run32 := by decide +kernel

private def box27686_31_gram3239_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3239_run32.bind (run row27686Orientation.signs 8 0x98619631862186b963b996b8b39898b6))).map Grid.toRows)
private def box27686_31_gram3239_run64 : Option (Grid 12) := box27686_31_gram3239_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3239_run64_eq : (box27686_31_gram3239_run32.bind (run row27686Orientation.signs 8 0x98619631862186b963b996b8b39898b6)) = box27686_31_gram3239_run64 := by decide +kernel

private theorem box27686_31_gram3239_run : box27686_31_gram3238_left.bind (run row27686Orientation.signs 72 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b961a59671a62176216175762198409740213061a5a27382738073a653765391439043635287a184714031327084a743a732a787a381a35273a371537170313270) = box27686_31_gram3239_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b961a59671a62176216175762198409740213061a5a27382738073a653765391439043635287a184714031327084a743a732a787a381a35273a371537170313270 box27686_31_gram3239_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b9 box27686_31_gram3239_run32_eq (box27686_31_gram3239_run64_eq))

def box27686_31_gram3239 : Tree 12 := .close 72 0x98619631862186b963b996b8b39898b68173873296718261862186b996b898b661a586b996b898b69671a6218621762186b998b661a563759671a6218621762186b998b661a59671a6218621762186b961a59671a62176216175762198409740213061a5a27382738073a653765391439043635287a184714031327084a743a732a787a381a35273a371537170313270
private theorem box27686_31_gram3239_checked : box27686_31_gram3239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3238_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3239_run (by decide +kernel)

private def box27686_31_gram3240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3238_right.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b961a59671a621762198406175847176219740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270))).map Grid.toRows)
private def box27686_31_gram3240_run0 : Option (Grid 12) := box27686_31_gram3240_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3240_run0_eq : (box27686_31_gram3238_right.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b961a59671a621762198406175847176219740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270)) = box27686_31_gram3240_run0 := by decide +kernel

private def box27686_31_gram3240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3240_run0.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b9))).map Grid.toRows)
private def box27686_31_gram3240_run32 : Option (Grid 12) := box27686_31_gram3240_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3240_run32_eq : (box27686_31_gram3240_run0.bind (run row27686Orientation.signs 32 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b9)) = box27686_31_gram3240_run32 := by decide +kernel

private def box27686_31_gram3240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3240_run32.bind (run row27686Orientation.signs 8 0x98619631862186b963b996b8b39898b6))).map Grid.toRows)
private def box27686_31_gram3240_run64 : Option (Grid 12) := box27686_31_gram3240_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3240_run64_eq : (box27686_31_gram3240_run32.bind (run row27686Orientation.signs 8 0x98619631862186b963b996b8b39898b6)) = box27686_31_gram3240_run64 := by decide +kernel

private theorem box27686_31_gram3240_run : box27686_31_gram3238_right.bind (run row27686Orientation.signs 72 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b961a59671a621762198406175847176219740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270) = box27686_31_gram3240_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b961a59671a621762198406175847176219740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270 box27686_31_gram3240_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b9 box27686_31_gram3240_run32_eq (box27686_31_gram3240_run64_eq))

def box27686_31_gram3240 : Tree 12 := .close 72 0x98619631862186b963b996b8b39898b661a58261862186b996b898b66375a671967186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a67196718621762186b961a59671a621762198406175847176219740213084a761a5a27382738073a653765391439043635287a14031327043a732a787a381a35273a371537170313270
private theorem box27686_31_gram3240_checked : box27686_31_gram3240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3238_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3240_run (by decide +kernel)

def box27686_31_gram3238 : Tree 12 := .split 10 0x637287a19731327032a7a27375a1a471a3717031 3 7 (74960377582070) box27686_31_gram3239 box27686_31_gram3240
private theorem box27686_31_gram3238_checked : box27686_31_gram3238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3237_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3238_run box27686_31_gram3238_left_eq box27686_31_gram3238_right_eq box27686_31_gram3239_checked box27686_31_gram3240_checked

private def box27686_31_gram3241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3237_right.bind (run row27686Orientation.signs 29 0x321032a721a7a273a372a3212130321032a721a7a273a321321021a7a2732130321021a7a27332a02130a273327032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_31_gram3241_run0 : Option (Grid 12) := box27686_31_gram3241_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3241_run0_eq : (box27686_31_gram3237_right.bind (run row27686Orientation.signs 29 0x321032a721a7a273a372a3212130321032a721a7a273a321321021a7a2732130321021a7a27332a02130a273327032a7a273a073a072a3717031)) = box27686_31_gram3241_run0 := by decide +kernel

private theorem box27686_31_gram3241_run : box27686_31_gram3237_right.bind (run row27686Orientation.signs 29 0x321032a721a7a273a372a3212130321032a721a7a273a321321021a7a2732130321021a7a27332a02130a273327032a7a273a073a072a3717031) = box27686_31_gram3241_run0 :=
  box27686_31_gram3241_run0_eq

def box27686_31_gram3241 : Tree 12 := .close 29 0x321032a721a7a273a372a3212130321032a721a7a273a321321021a7a2732130321021a7a27332a02130a273327032a7a273a073a072a3717031
private theorem box27686_31_gram3241_checked : box27686_31_gram3241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3237_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3241_run (by decide +kernel)

def box27686_31_gram3237 : Tree 12 := .split 0 0x0 1 7 (-63048999460579) box27686_31_gram3238 box27686_31_gram3241
theorem box27686_31_gram3237_checked : box27686_31_gram3237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3217_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3237_run box27686_31_gram3237_left_eq box27686_31_gram3237_right_eq box27686_31_gram3238_checked box27686_31_gram3241_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
