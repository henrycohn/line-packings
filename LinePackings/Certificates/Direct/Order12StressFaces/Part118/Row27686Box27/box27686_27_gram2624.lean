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
private def box27686_27_gram2624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2572_right.bind (run row27686Orientation.signs 3 0xa2733210a351))).map Grid.toRows)
private def box27686_27_gram2624_run0 : Option (Grid 12) := box27686_27_gram2624_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2624_run0_eq : (box27686_27_gram2572_right.bind (run row27686Orientation.signs 3 0xa2733210a351)) = box27686_27_gram2624_run0 := by decide +kernel

private theorem box27686_27_gram2624_run : box27686_27_gram2572_right.bind (run row27686Orientation.signs 3 0xa2733210a351) = box27686_27_gram2624_run0 :=
  box27686_27_gram2624_run0_eq

private def box27686_27_gram2624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2624_run0 0 0 1 7 (-50603006150099) false).map Grid.toRows)
private def box27686_27_gram2624_left : Option (Grid 12) := box27686_27_gram2624_leftRows.map Grid.ofRows
private theorem box27686_27_gram2624_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2624_run0 0 0 1 7 (-50603006150099) false = box27686_27_gram2624_left := by decide +kernel

private def box27686_27_gram2624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2624_run0 0 0 1 7 (-50603006150099) true).map Grid.toRows)
private def box27686_27_gram2624_right : Option (Grid 12) := box27686_27_gram2624_rightRows.map Grid.ofRows
private theorem box27686_27_gram2624_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2624_run0 0 0 1 7 (-50603006150099) true = box27686_27_gram2624_right := by decide +kernel

private def box27686_27_gram2625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2624_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram2625_run0 : Option (Grid 12) := box27686_27_gram2625_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2625_run0_eq : (box27686_27_gram2624_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram2625_run0 := by decide +kernel

private theorem box27686_27_gram2625_run : box27686_27_gram2624_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram2625_run0 :=
  box27686_27_gram2625_run0_eq

private def box27686_27_gram2625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2625_run0 0 0 3 7 (102968586979595) false).map Grid.toRows)
private def box27686_27_gram2625_left : Option (Grid 12) := box27686_27_gram2625_leftRows.map Grid.ofRows
private theorem box27686_27_gram2625_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2625_run0 0 0 3 7 (102968586979595) false = box27686_27_gram2625_left := by decide +kernel

private def box27686_27_gram2625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2625_run0 0 0 3 7 (102968586979595) true).map Grid.toRows)
private def box27686_27_gram2625_right : Option (Grid 12) := box27686_27_gram2625_rightRows.map Grid.ofRows
private theorem box27686_27_gram2625_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2625_run0 0 0 3 7 (102968586979595) true = box27686_27_gram2625_right := by decide +kernel

private theorem box27686_27_gram2626_run : box27686_27_gram2625_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2625_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2625_left

private def box27686_27_gram2626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2625_left 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2626_left : Option (Grid 12) := box27686_27_gram2626_leftRows.map Grid.ofRows
private theorem box27686_27_gram2626_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2625_left 0 0 1 10 (152481891742644) false = box27686_27_gram2626_left := by decide +kernel

private def box27686_27_gram2626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2625_left 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2626_right : Option (Grid 12) := box27686_27_gram2626_rightRows.map Grid.ofRows
private theorem box27686_27_gram2626_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2625_left 0 0 1 10 (152481891742644) true = box27686_27_gram2626_right := by decide +kernel

private def box27686_27_gram2627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2626_left.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_27_gram2627_run0 : Option (Grid 12) := box27686_27_gram2627_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2627_run0_eq : (box27686_27_gram2626_left.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_27_gram2627_run0 := by decide +kernel

private theorem box27686_27_gram2627_run : box27686_27_gram2626_left.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_27_gram2627_run0 :=
  box27686_27_gram2627_run0_eq

private def box27686_27_gram2627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2627_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2627_left : Option (Grid 12) := box27686_27_gram2627_leftRows.map Grid.ofRows
private theorem box27686_27_gram2627_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2627_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2627_left := by decide +kernel

private def box27686_27_gram2627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2627_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2627_right : Option (Grid 12) := box27686_27_gram2627_rightRows.map Grid.ofRows
private theorem box27686_27_gram2627_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2627_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2627_right := by decide +kernel

private def box27686_27_gram2628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2627_left.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a3514351a051543150314031327052302130632043a732a7a3756075527354715371a351435170519541327032a78073507375a1a4715471a3715371705175317031))).map Grid.toRows)
private def box27686_27_gram2628_run0 : Option (Grid 12) := box27686_27_gram2628_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2628_run0_eq : (box27686_27_gram2627_left.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a3514351a051543150314031327052302130632043a732a7a3756075527354715371a351435170519541327032a78073507375a1a4715471a3715371705175317031)) = box27686_27_gram2628_run0 := by decide +kernel

private def box27686_27_gram2628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2628_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a351))).map Grid.toRows)
private def box27686_27_gram2628_run32 : Option (Grid 12) := box27686_27_gram2628_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2628_run32_eq : (box27686_27_gram2628_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a351)) = box27686_27_gram2628_run32 := by decide +kernel

private def box27686_27_gram2628_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2628_run32.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a271))).map Grid.toRows)
private def box27686_27_gram2628_run64 : Option (Grid 12) := box27686_27_gram2628_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2628_run64_eq : (box27686_27_gram2628_run32.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a271)) = box27686_27_gram2628_run64 := by decide +kernel

private def box27686_27_gram2628_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2628_run64.bind (run row27686Orientation.signs 4 0x63b996b8b3a8b398))).map Grid.toRows)
private def box27686_27_gram2628_run96 : Option (Grid 12) := box27686_27_gram2628_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2628_run96_eq : (box27686_27_gram2628_run64.bind (run row27686Orientation.signs 4 0x63b996b8b3a8b398)) = box27686_27_gram2628_run96 := by decide +kernel

private theorem box27686_27_gram2628_run : box27686_27_gram2627_left.bind (run row27686Orientation.signs 100 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a3514351a051543150314031327052302130632043a732a7a3756075527354715371a351435170519541327032a78073507375a1a4715471a3715371705175317031) = box27686_27_gram2628_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a3514351a051543150314031327052302130632043a732a7a3756075527354715371a351435170519541327032a78073507375a1a4715471a3715371705175317031 box27686_27_gram2628_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a351 box27686_27_gram2628_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a271 box27686_27_gram2628_run64_eq (box27686_27_gram2628_run96_eq)))

def box27686_27_gram2628 : Tree 12 := .close 100 0x63b996b8b3a8b39898b66375ba9396718621762182a0984086b996b884a798b6b3a661a563758193a6719671a2718761a62186217621632182a0213086b998b661a59675a671a2718621762182a032a0a9409840213086b99675617581939571a2714031762198a032a0a940213084a732a761a587a39753a6537653954391436352a271a451a3514351a051543150314031327052302130632043a732a7a3756075527354715371a351435170519541327032a78073507375a1a4715471a3715371705175317031
private theorem box27686_27_gram2628_checked : box27686_27_gram2628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2627_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2628_run (by decide +kernel)

private def box27686_27_gram2629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2627_right.bind (run row27686Orientation.signs 18 0x61a5a621327061a5a62161a5a62161a5a271213063207051327032a775a1a37170517031))).map Grid.toRows)
private def box27686_27_gram2629_run0 : Option (Grid 12) := box27686_27_gram2629_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2629_run0_eq : (box27686_27_gram2627_right.bind (run row27686Orientation.signs 18 0x61a5a621327061a5a62161a5a62161a5a271213063207051327032a775a1a37170517031)) = box27686_27_gram2629_run0 := by decide +kernel

private theorem box27686_27_gram2629_run : box27686_27_gram2627_right.bind (run row27686Orientation.signs 18 0x61a5a621327061a5a62161a5a62161a5a271213063207051327032a775a1a37170517031) = box27686_27_gram2629_run0 :=
  box27686_27_gram2629_run0_eq

private def box27686_27_gram2629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2629_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram2629_left : Option (Grid 12) := box27686_27_gram2629_leftRows.map Grid.ofRows
private theorem box27686_27_gram2629_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2629_run0 0 0 3 7 (97080175932041) false = box27686_27_gram2629_left := by decide +kernel

private def box27686_27_gram2629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2629_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram2629_right : Option (Grid 12) := box27686_27_gram2629_rightRows.map Grid.ofRows
private theorem box27686_27_gram2629_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2629_run0 0 0 3 7 (97080175932041) true = box27686_27_gram2629_right := by decide +kernel

private def box27686_27_gram2630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2629_left.bind (run row27686Orientation.signs 32 0x81b6b17661a586a3b193b783a67386739143a372a621762163212130321021a7b3a661a587a3a273a372b162a67163713271a62176216321213032a721a761a5a273a671a3714371762132702130))).map Grid.toRows)
private def box27686_27_gram2630_run0 : Option (Grid 12) := box27686_27_gram2630_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2630_run0_eq : (box27686_27_gram2629_left.bind (run row27686Orientation.signs 32 0x81b6b17661a586a3b193b783a67386739143a372a621762163212130321021a7b3a661a587a3a273a372b162a67163713271a62176216321213032a721a761a5a273a671a3714371762132702130)) = box27686_27_gram2630_run0 := by decide +kernel

private def box27686_27_gram2630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2630_run0.bind (run row27686Orientation.signs 7 0x81b6b17661a586a3b193b783a673))).map Grid.toRows)
private def box27686_27_gram2630_run32 : Option (Grid 12) := box27686_27_gram2630_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2630_run32_eq : (box27686_27_gram2630_run0.bind (run row27686Orientation.signs 7 0x81b6b17661a586a3b193b783a673)) = box27686_27_gram2630_run32 := by decide +kernel

private theorem box27686_27_gram2630_run : box27686_27_gram2629_left.bind (run row27686Orientation.signs 39 0x81b6b17661a586a3b193b783a67386739143a372a621762163212130321021a7b3a661a587a3a273a372b162a67163713271a62176216321213032a721a761a5a273a671a3714371762132702130) = box27686_27_gram2630_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81b6b17661a586a3b193b783a67386739143a372a621762163212130321021a7b3a661a587a3a273a372b162a67163713271a62176216321213032a721a761a5a273a671a3714371762132702130 box27686_27_gram2630_run0_eq (box27686_27_gram2630_run32_eq)

def box27686_27_gram2630 : Tree 12 := .close 39 0x81b6b17661a586a3b193b783a67386739143a372a621762163212130321021a7b3a661a587a3a273a372b162a67163713271a62176216321213032a721a761a5a273a671a3714371762132702130
private theorem box27686_27_gram2630_checked : box27686_27_gram2630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2629_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2630_run (by decide +kernel)

private def box27686_27_gram2631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2629_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_27_gram2631_run0 : Option (Grid 12) := box27686_27_gram2631_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2631_run0_eq : (box27686_27_gram2629_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371)) = box27686_27_gram2631_run0 := by decide +kernel

private theorem box27686_27_gram2631_run : box27686_27_gram2629_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371) = box27686_27_gram2631_run0 :=
  box27686_27_gram2631_run0_eq

def box27686_27_gram2631 : Tree 12 := .close 8 0x312021a7a273a3723271213032a7a371
private theorem box27686_27_gram2631_checked : box27686_27_gram2631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2629_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2631_run (by decide +kernel)

def box27686_27_gram2629 : Tree 12 := .split 18 0x61a5a621327061a5a62161a5a62161a5a271213063207051327032a775a1a37170517031 3 7 (97080175932041) box27686_27_gram2630 box27686_27_gram2631
private theorem box27686_27_gram2629_checked : box27686_27_gram2629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2627_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2629_run box27686_27_gram2629_left_eq box27686_27_gram2629_right_eq box27686_27_gram2630_checked box27686_27_gram2631_checked

def box27686_27_gram2627 : Tree 12 := .split 3 0x5073705175a1 1 7 (-61789466856046) box27686_27_gram2628 box27686_27_gram2629
private theorem box27686_27_gram2627_checked : box27686_27_gram2627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2626_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2627_run box27686_27_gram2627_left_eq box27686_27_gram2627_right_eq box27686_27_gram2628_checked box27686_27_gram2629_checked

private def box27686_27_gram2632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2626_right.bind (run row27686Orientation.signs 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351))).map Grid.toRows)
private def box27686_27_gram2632_run0 : Option (Grid 12) := box27686_27_gram2632_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2632_run0_eq : (box27686_27_gram2626_right.bind (run row27686Orientation.signs 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351)) = box27686_27_gram2632_run0 := by decide +kernel

private theorem box27686_27_gram2632_run : box27686_27_gram2626_right.bind (run row27686Orientation.signs 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351) = box27686_27_gram2632_run0 :=
  box27686_27_gram2632_run0_eq

private def box27686_27_gram2632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2632_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2632_left : Option (Grid 12) := box27686_27_gram2632_leftRows.map Grid.ofRows
private theorem box27686_27_gram2632_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2632_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2632_left := by decide +kernel

private def box27686_27_gram2632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2632_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2632_right : Option (Grid 12) := box27686_27_gram2632_rightRows.map Grid.ofRows
private theorem box27686_27_gram2632_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2632_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2632_right := by decide +kernel

private def box27686_27_gram2633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2632_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_27_gram2633_run0 : Option (Grid 12) := box27686_27_gram2633_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2633_run0_eq : (box27686_27_gram2632_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_27_gram2633_run0 := by decide +kernel

private theorem box27686_27_gram2633_run : box27686_27_gram2632_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_27_gram2633_run0 :=
  box27686_27_gram2633_run0_eq

def box27686_27_gram2633 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_27_gram2633_checked : box27686_27_gram2633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2632_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2633_run (by decide +kernel)

private def box27686_27_gram2634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2632_right.bind (run row27686Orientation.signs 9 0x321032a721a7a273a372a371a27132712130))).map Grid.toRows)
private def box27686_27_gram2634_run0 : Option (Grid 12) := box27686_27_gram2634_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2634_run0_eq : (box27686_27_gram2632_right.bind (run row27686Orientation.signs 9 0x321032a721a7a273a372a371a27132712130)) = box27686_27_gram2634_run0 := by decide +kernel

private theorem box27686_27_gram2634_run : box27686_27_gram2632_right.bind (run row27686Orientation.signs 9 0x321032a721a7a273a372a371a27132712130) = box27686_27_gram2634_run0 :=
  box27686_27_gram2634_run0_eq

def box27686_27_gram2634 : Tree 12 := .close 9 0x321032a721a7a273a372a371a27132712130
private theorem box27686_27_gram2634_checked : box27686_27_gram2634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2632_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2634_run (by decide +kernel)

def box27686_27_gram2632 : Tree 12 := .split 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351 1 7 (-61789466856046) box27686_27_gram2633 box27686_27_gram2634
private theorem box27686_27_gram2632_checked : box27686_27_gram2632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2626_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2632_run box27686_27_gram2632_left_eq box27686_27_gram2632_right_eq box27686_27_gram2633_checked box27686_27_gram2634_checked

def box27686_27_gram2626 : Tree 12 := .split 0 0x0 1 10 (152481891742644) box27686_27_gram2627 box27686_27_gram2632
private theorem box27686_27_gram2626_checked : box27686_27_gram2626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2625_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2626_run box27686_27_gram2626_left_eq box27686_27_gram2626_right_eq box27686_27_gram2627_checked box27686_27_gram2632_checked

private def box27686_27_gram2635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2625_right.bind (run row27686Orientation.signs 16 0x5231602121303210213032102130321032a7a351213032a75073a37153717531))).map Grid.toRows)
private def box27686_27_gram2635_run0 : Option (Grid 12) := box27686_27_gram2635_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2635_run0_eq : (box27686_27_gram2625_right.bind (run row27686Orientation.signs 16 0x5231602121303210213032102130321032a7a351213032a75073a37153717531)) = box27686_27_gram2635_run0 := by decide +kernel

private theorem box27686_27_gram2635_run : box27686_27_gram2625_right.bind (run row27686Orientation.signs 16 0x5231602121303210213032102130321032a7a351213032a75073a37153717531) = box27686_27_gram2635_run0 :=
  box27686_27_gram2635_run0_eq

private def box27686_27_gram2635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2635_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2635_left : Option (Grid 12) := box27686_27_gram2635_leftRows.map Grid.ofRows
private theorem box27686_27_gram2635_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2635_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2635_left := by decide +kernel

private def box27686_27_gram2635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2635_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2635_right : Option (Grid 12) := box27686_27_gram2635_rightRows.map Grid.ofRows
private theorem box27686_27_gram2635_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2635_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2635_right := by decide +kernel

private def box27686_27_gram2636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2635_left.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a271a62132a02130321032a761a5a2716451a3514351a0515031a62121303210617554715371762176536352615275a152a1a471a2716320))).map Grid.toRows)
private def box27686_27_gram2636_run0 : Option (Grid 12) := box27686_27_gram2636_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2636_run0_eq : (box27686_27_gram2635_left.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a271a62132a02130321032a761a5a2716451a3514351a0515031a62121303210617554715371762176536352615275a152a1a471a2716320)) = box27686_27_gram2636_run0 := by decide +kernel

private def box27686_27_gram2636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2636_run0.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271))).map Grid.toRows)
private def box27686_27_gram2636_run32 : Option (Grid 12) := box27686_27_gram2636_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2636_run32_eq : (box27686_27_gram2636_run0.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271)) = box27686_27_gram2636_run32 := by decide +kernel

private def box27686_27_gram2636_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2636_run32.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a3))).map Grid.toRows)
private def box27686_27_gram2636_run64 : Option (Grid 12) := box27686_27_gram2636_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2636_run64_eq : (box27686_27_gram2636_run32.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a3)) = box27686_27_gram2636_run64 := by decide +kernel

private def box27686_27_gram2636_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2636_run64.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431862176216321))).map Grid.toRows)
private def box27686_27_gram2636_run96 : Option (Grid 12) := box27686_27_gram2636_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2636_run96_eq : (box27686_27_gram2636_run64.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431862176216321)) = box27686_27_gram2636_run96 := by decide +kernel

private def box27686_27_gram2636_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2636_run96.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073))).map Grid.toRows)
private def box27686_27_gram2636_run128 : Option (Grid 12) := box27686_27_gram2636_run128Rows.map Grid.ofRows
private theorem box27686_27_gram2636_run128_eq : (box27686_27_gram2636_run96.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073)) = box27686_27_gram2636_run128 := by decide +kernel

private def box27686_27_gram2636_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2636_run128.bind (run row27686Orientation.signs 20 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980))).map Grid.toRows)
private def box27686_27_gram2636_run160 : Option (Grid 12) := box27686_27_gram2636_run160Rows.map Grid.ofRows
private theorem box27686_27_gram2636_run160_eq : (box27686_27_gram2636_run128.bind (run row27686Orientation.signs 20 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980)) = box27686_27_gram2636_run160 := by decide +kernel

private theorem box27686_27_gram2636_run : box27686_27_gram2635_left.bind (run row27686Orientation.signs 180 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a271a62132a02130321032a761a5a2716451a3514351a0515031a62121303210617554715371762176536352615275a152a1a471a2716320) = box27686_27_gram2636_run160 :=
  run_from_eq row27686Orientation.signs 32 148 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a271a62132a02130321032a761a5a2716451a3514351a0515031a62121303210617554715371762176536352615275a152a1a471a2716320 box27686_27_gram2636_run0_eq (run_from_eq row27686Orientation.signs 32 116 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271 box27686_27_gram2636_run32_eq (run_from_eq row27686Orientation.signs 32 84 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a3 box27686_27_gram2636_run64_eq (run_from_eq row27686Orientation.signs 32 52 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431862176216321 box27686_27_gram2636_run96_eq (run_from_eq row27686Orientation.signs 32 20 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073 box27686_27_gram2636_run128_eq (box27686_27_gram2636_run160_eq)))))

private def box27686_27_gram2636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2636_run160 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2636_left : Option (Grid 12) := box27686_27_gram2636_leftRows.map Grid.ofRows
private theorem box27686_27_gram2636_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2636_run160 0 0 1 7 (-61789466856046) false = box27686_27_gram2636_left := by decide +kernel

private def box27686_27_gram2636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2636_run160 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2636_right : Option (Grid 12) := box27686_27_gram2636_rightRows.map Grid.ofRows
private theorem box27686_27_gram2636_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2636_run160 0 0 1 7 (-61789466856046) true = box27686_27_gram2636_right := by decide +kernel

private def box27686_27_gram2637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2636_left.bind (run row27686Orientation.signs 2 0x76416490))).map Grid.toRows)
private def box27686_27_gram2637_run0 : Option (Grid 12) := box27686_27_gram2637_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2637_run0_eq : (box27686_27_gram2636_left.bind (run row27686Orientation.signs 2 0x76416490)) = box27686_27_gram2637_run0 := by decide +kernel

private theorem box27686_27_gram2637_run : box27686_27_gram2636_left.bind (run row27686Orientation.signs 2 0x76416490) = box27686_27_gram2637_run0 :=
  box27686_27_gram2637_run0_eq

def box27686_27_gram2637 : Tree 12 := .close 2 0x76416490
private theorem box27686_27_gram2637_checked : box27686_27_gram2637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2636_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2637_run (by decide +kernel)

private def box27686_27_gram2638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2636_right.bind (run row27686Orientation.signs 2 0x76416490))).map Grid.toRows)
private def box27686_27_gram2638_run0 : Option (Grid 12) := box27686_27_gram2638_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2638_run0_eq : (box27686_27_gram2636_right.bind (run row27686Orientation.signs 2 0x76416490)) = box27686_27_gram2638_run0 := by decide +kernel

private theorem box27686_27_gram2638_run : box27686_27_gram2636_right.bind (run row27686Orientation.signs 2 0x76416490) = box27686_27_gram2638_run0 :=
  box27686_27_gram2638_run0_eq

def box27686_27_gram2638 : Tree 12 := .close 2 0x76416490
private theorem box27686_27_gram2638_checked : box27686_27_gram2638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2636_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2638_run (by decide +kernel)

def box27686_27_gram2636 : Tree 12 := .split 180 0x60a996b890a8a09898b6a9839083807380a2a382647282619631862176216321602198a082a0a980a940213086b996b842a798b687a38193a0738073a372a4516351963154314031a6218621632198a082a032a0a940213086b996b843a798b661a587a3a0738073a3727032a671a27163519631403186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a45163519631543186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a07380739143a3727032a671a271a45154314031762132a0213043a761a5637587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a271a62132a02130321032a761a5a2716451a3514351a0515031a62121303210617554715371762176536352615275a152a1a471a2716320 1 7 (-61789466856046) box27686_27_gram2637 box27686_27_gram2638
private theorem box27686_27_gram2636_checked : box27686_27_gram2636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2635_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2636_run box27686_27_gram2636_left_eq box27686_27_gram2636_right_eq box27686_27_gram2637_checked box27686_27_gram2638_checked

private def box27686_27_gram2639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2635_right.bind (run row27686Orientation.signs 18 0xa031a32032a7a273a372a271a351a05150315321213032a7a2735273a37275a1a271a351))).map Grid.toRows)
private def box27686_27_gram2639_run0 : Option (Grid 12) := box27686_27_gram2639_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2639_run0_eq : (box27686_27_gram2635_right.bind (run row27686Orientation.signs 18 0xa031a32032a7a273a372a271a351a05150315321213032a7a2735273a37275a1a271a351)) = box27686_27_gram2639_run0 := by decide +kernel

private theorem box27686_27_gram2639_run : box27686_27_gram2635_right.bind (run row27686Orientation.signs 18 0xa031a32032a7a273a372a271a351a05150315321213032a7a2735273a37275a1a271a351) = box27686_27_gram2639_run0 :=
  box27686_27_gram2639_run0_eq

def box27686_27_gram2639 : Tree 12 := .close 18 0xa031a32032a7a273a372a271a351a05150315321213032a7a2735273a37275a1a271a351
private theorem box27686_27_gram2639_checked : box27686_27_gram2639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2635_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2639_run (by decide +kernel)

def box27686_27_gram2635 : Tree 12 := .split 16 0x5231602121303210213032102130321032a7a351213032a75073a37153717531 1 10 (152481891742644) box27686_27_gram2636 box27686_27_gram2639
private theorem box27686_27_gram2635_checked : box27686_27_gram2635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2625_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2635_run box27686_27_gram2635_left_eq box27686_27_gram2635_right_eq box27686_27_gram2636_checked box27686_27_gram2639_checked

def box27686_27_gram2625 : Tree 12 := .split 1 0x75a1 3 7 (102968586979595) box27686_27_gram2626 box27686_27_gram2635
private theorem box27686_27_gram2625_checked : box27686_27_gram2625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2624_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2625_run box27686_27_gram2625_left_eq box27686_27_gram2625_right_eq box27686_27_gram2626_checked box27686_27_gram2635_checked

private def box27686_27_gram2640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2624_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371))).map Grid.toRows)
private def box27686_27_gram2640_run0 : Option (Grid 12) := box27686_27_gram2640_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2640_run0_eq : (box27686_27_gram2624_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371)) = box27686_27_gram2640_run0 := by decide +kernel

private theorem box27686_27_gram2640_run : box27686_27_gram2624_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371) = box27686_27_gram2640_run0 :=
  box27686_27_gram2640_run0_eq

private def box27686_27_gram2640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2640_run0 0 0 3 7 (102968586979595) false).map Grid.toRows)
private def box27686_27_gram2640_left : Option (Grid 12) := box27686_27_gram2640_leftRows.map Grid.ofRows
private theorem box27686_27_gram2640_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2640_run0 0 0 3 7 (102968586979595) false = box27686_27_gram2640_left := by decide +kernel

private def box27686_27_gram2640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2640_run0 0 0 3 7 (102968586979595) true).map Grid.toRows)
private def box27686_27_gram2640_right : Option (Grid 12) := box27686_27_gram2640_rightRows.map Grid.ofRows
private theorem box27686_27_gram2640_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2640_run0 0 0 3 7 (102968586979595) true = box27686_27_gram2640_right := by decide +kernel

private def box27686_27_gram2641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2640_left.bind (run row27686Orientation.signs 19 0x21a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_27_gram2641_run0 : Option (Grid 12) := box27686_27_gram2641_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2641_run0_eq : (box27686_27_gram2640_left.bind (run row27686Orientation.signs 19 0x21a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271)) = box27686_27_gram2641_run0 := by decide +kernel

private theorem box27686_27_gram2641_run : box27686_27_gram2640_left.bind (run row27686Orientation.signs 19 0x21a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271) = box27686_27_gram2641_run0 :=
  box27686_27_gram2641_run0_eq

def box27686_27_gram2641 : Tree 12 := .close 19 0x21a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271
private theorem box27686_27_gram2641_checked : box27686_27_gram2641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2640_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2641_run (by decide +kernel)

private def box27686_27_gram2642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2640_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_27_gram2642_run0 : Option (Grid 12) := box27686_27_gram2642_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2642_run0_eq : (box27686_27_gram2640_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371)) = box27686_27_gram2642_run0 := by decide +kernel

private theorem box27686_27_gram2642_run : box27686_27_gram2640_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371) = box27686_27_gram2642_run0 :=
  box27686_27_gram2642_run0_eq

def box27686_27_gram2642 : Tree 12 := .close 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371
private theorem box27686_27_gram2642_checked : box27686_27_gram2642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2640_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2642_run (by decide +kernel)

def box27686_27_gram2640 : Tree 12 := .split 7 0x2130321021303210213032a7a371 3 7 (102968586979595) box27686_27_gram2641 box27686_27_gram2642
private theorem box27686_27_gram2640_checked : box27686_27_gram2640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2624_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2640_run box27686_27_gram2640_left_eq box27686_27_gram2640_right_eq box27686_27_gram2641_checked box27686_27_gram2642_checked

def box27686_27_gram2624 : Tree 12 := .split 3 0xa2733210a351 1 7 (-50603006150099) box27686_27_gram2625 box27686_27_gram2640
theorem box27686_27_gram2624_checked : box27686_27_gram2624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2572_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2624_run box27686_27_gram2624_left_eq box27686_27_gram2624_right_eq box27686_27_gram2625_checked box27686_27_gram2640_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
