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
private theorem box27686_28_gram2697_run : box27686_28_gram2679_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2679_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2679_right

private def box27686_28_gram2697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2679_right 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2697_left : Option (Grid 12) := box27686_28_gram2697_leftRows.map Grid.ofRows
private theorem box27686_28_gram2697_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2679_right 0 0 1 7 (-62104447762052) false = box27686_28_gram2697_left := by decide +kernel

private def box27686_28_gram2697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2679_right 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2697_right : Option (Grid 12) := box27686_28_gram2697_rightRows.map Grid.ofRows
private theorem box27686_28_gram2697_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2679_right 0 0 1 7 (-62104447762052) true = box27686_28_gram2697_right := by decide +kernel

private def box27686_28_gram2698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2697_left.bind (run row27686Orientation.signs 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2698_run0 : Option (Grid 12) := box27686_28_gram2698_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2698_run0_eq : (box27686_28_gram2697_left.bind (run row27686Orientation.signs 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031)) = box27686_28_gram2698_run0 := by decide +kernel

private theorem box27686_28_gram2698_run : box27686_28_gram2697_left.bind (run row27686Orientation.signs 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031) = box27686_28_gram2698_run0 :=
  box27686_28_gram2698_run0_eq

private def box27686_28_gram2698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2698_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2698_left : Option (Grid 12) := box27686_28_gram2698_leftRows.map Grid.ofRows
private theorem box27686_28_gram2698_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2698_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2698_left := by decide +kernel

private def box27686_28_gram2698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2698_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2698_right : Option (Grid 12) := box27686_28_gram2698_rightRows.map Grid.ofRows
private theorem box27686_28_gram2698_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2698_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2698_right := by decide +kernel

private def box27686_28_gram2699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2698_left.bind (run row27686Orientation.signs 32 0x319491646493643163b996b8b39898b696718621762186b998b661a563759671a62186217621984086b984a761a587a196716471a621762161758193762198409740213084a721a761a5a27382738073a653765391439043635287a14031327043a732a787a35273a37170313270))).map Grid.toRows)
private def box27686_28_gram2699_run0 : Option (Grid 12) := box27686_28_gram2699_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2699_run0_eq : (box27686_28_gram2698_left.bind (run row27686Orientation.signs 32 0x319491646493643163b996b8b39898b696718621762186b998b661a563759671a62186217621984086b984a761a587a196716471a621762161758193762198409740213084a721a761a5a27382738073a653765391439043635287a14031327043a732a787a35273a37170313270)) = box27686_28_gram2699_run0 := by decide +kernel

private def box27686_28_gram2699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2699_run0.bind (run row27686Orientation.signs 23 0x319491646493643163b996b8b39898b696718621762186b998b661a563759671a62186217621984086b984a761a5))).map Grid.toRows)
private def box27686_28_gram2699_run32 : Option (Grid 12) := box27686_28_gram2699_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2699_run32_eq : (box27686_28_gram2699_run0.bind (run row27686Orientation.signs 23 0x319491646493643163b996b8b39898b696718621762186b998b661a563759671a62186217621984086b984a761a5)) = box27686_28_gram2699_run32 := by decide +kernel

private theorem box27686_28_gram2699_run : box27686_28_gram2698_left.bind (run row27686Orientation.signs 55 0x319491646493643163b996b8b39898b696718621762186b998b661a563759671a62186217621984086b984a761a587a196716471a621762161758193762198409740213084a721a761a5a27382738073a653765391439043635287a14031327043a732a787a35273a37170313270) = box27686_28_gram2699_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x319491646493643163b996b8b39898b696718621762186b998b661a563759671a62186217621984086b984a761a587a196716471a621762161758193762198409740213084a721a761a5a27382738073a653765391439043635287a14031327043a732a787a35273a37170313270 box27686_28_gram2699_run0_eq (box27686_28_gram2699_run32_eq)

def box27686_28_gram2699 : Tree 12 := .close 55 0x319491646493643163b996b8b39898b696718621762186b998b661a563759671a62186217621984086b984a761a587a196716471a621762161758193762198409740213084a721a761a5a27382738073a653765391439043635287a14031327043a732a787a35273a37170313270
private theorem box27686_28_gram2699_checked : box27686_28_gram2699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2698_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2699_run (by decide +kernel)

private def box27686_28_gram2700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2698_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b661a5a671967186217621984086b984a798b661a5819387a19671a62186217621984086b984a761a596758193807387a19571a621762198409740213084a761a5a27382738073914390434031a6213270213043a732a761a587a3a273a6536352a371537170313270))).map Grid.toRows)
private def box27686_28_gram2700_run0 : Option (Grid 12) := box27686_28_gram2700_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2700_run0_eq : (box27686_28_gram2698_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b661a5a671967186217621984086b984a798b661a5819387a19671a62186217621984086b984a761a596758193807387a19571a621762198409740213084a761a5a27382738073914390434031a6213270213043a732a761a587a3a273a6536352a371537170313270)) = box27686_28_gram2700_run0 := by decide +kernel

private def box27686_28_gram2700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2700_run0.bind (run row27686Orientation.signs 28 0x86b996b898b69671862186b996b898b661a5a671967186217621984086b984a798b661a5819387a19671a62186217621984086b984a761a5))).map Grid.toRows)
private def box27686_28_gram2700_run32 : Option (Grid 12) := box27686_28_gram2700_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2700_run32_eq : (box27686_28_gram2700_run0.bind (run row27686Orientation.signs 28 0x86b996b898b69671862186b996b898b661a5a671967186217621984086b984a798b661a5819387a19671a62186217621984086b984a761a5)) = box27686_28_gram2700_run32 := by decide +kernel

private theorem box27686_28_gram2700_run : box27686_28_gram2698_right.bind (run row27686Orientation.signs 60 0x86b996b898b69671862186b996b898b661a5a671967186217621984086b984a798b661a5819387a19671a62186217621984086b984a761a596758193807387a19571a621762198409740213084a761a5a27382738073914390434031a6213270213043a732a761a587a3a273a6536352a371537170313270) = box27686_28_gram2700_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x86b996b898b69671862186b996b898b661a5a671967186217621984086b984a798b661a5819387a19671a62186217621984086b984a761a596758193807387a19571a621762198409740213084a761a5a27382738073914390434031a6213270213043a732a761a587a3a273a6536352a371537170313270 box27686_28_gram2700_run0_eq (box27686_28_gram2700_run32_eq)

def box27686_28_gram2700 : Tree 12 := .close 60 0x86b996b898b69671862186b996b898b661a5a671967186217621984086b984a798b661a5819387a19671a62186217621984086b984a761a596758193807387a19571a621762198409740213084a761a5a27382738073914390434031a6213270213043a732a761a587a3a273a6536352a371537170313270
private theorem box27686_28_gram2700_checked : box27686_28_gram2700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2698_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2700_run (by decide +kernel)

def box27686_28_gram2698 : Tree 12 := .split 14 0x637276a2a273527353719731327032a7a675a27375a1a471a3717031 3 7 (73883828969325) box27686_28_gram2699 box27686_28_gram2700
private theorem box27686_28_gram2698_checked : box27686_28_gram2698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2697_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2698_run box27686_28_gram2698_left_eq box27686_28_gram2698_right_eq box27686_28_gram2699_checked box27686_28_gram2700_checked

private def box27686_28_gram2701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2697_right.bind (run row27686Orientation.signs 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_28_gram2701_run0 : Option (Grid 12) := box27686_28_gram2701_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2701_run0_eq : (box27686_28_gram2697_right.bind (run row27686Orientation.signs 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031)) = box27686_28_gram2701_run0 := by decide +kernel

private theorem box27686_28_gram2701_run : box27686_28_gram2697_right.bind (run row27686Orientation.signs 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031) = box27686_28_gram2701_run0 :=
  box27686_28_gram2701_run0_eq

def box27686_28_gram2701 : Tree 12 := .close 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a27332a02130321021a7a2733270213032a7a273a073a072a3717031
private theorem box27686_28_gram2701_checked : box27686_28_gram2701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2697_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2701_run (by decide +kernel)

def box27686_28_gram2697 : Tree 12 := .split 0 0x0 1 7 (-62104447762052) box27686_28_gram2698 box27686_28_gram2701
theorem box27686_28_gram2697_checked : box27686_28_gram2697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2679_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2697_run box27686_28_gram2697_left_eq box27686_28_gram2697_right_eq box27686_28_gram2698_checked box27686_28_gram2701_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
