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
private theorem box27686_31_gram2089_run : box27686_31_gram2071_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2071_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2071_right

private def box27686_31_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2071_right 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2089_left : Option (Grid 12) := box27686_31_gram2089_leftRows.map Grid.ofRows
private theorem box27686_31_gram2089_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2071_right 0 0 1 7 (-41300402572187) false = box27686_31_gram2089_left := by decide +kernel

private def box27686_31_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2071_right 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2089_right : Option (Grid 12) := box27686_31_gram2089_rightRows.map Grid.ofRows
private theorem box27686_31_gram2089_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2071_right 0 0 1 7 (-41300402572187) true = box27686_31_gram2089_right := by decide +kernel

private def box27686_31_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2089_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_31_gram2090_run0 : Option (Grid 12) := box27686_31_gram2090_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2090_run0_eq : (box27686_31_gram2089_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_31_gram2090_run0 := by decide +kernel

private theorem box27686_31_gram2090_run : box27686_31_gram2089_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_31_gram2090_run0 :=
  box27686_31_gram2090_run0_eq

private def box27686_31_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2090_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram2090_left : Option (Grid 12) := box27686_31_gram2090_leftRows.map Grid.ofRows
private theorem box27686_31_gram2090_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2090_run0 0 0 3 7 (86676767153146) false = box27686_31_gram2090_left := by decide +kernel

private def box27686_31_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2090_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram2090_right : Option (Grid 12) := box27686_31_gram2090_rightRows.map Grid.ofRows
private theorem box27686_31_gram2090_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2090_run0 0 0 3 7 (86676767153146) true = box27686_31_gram2090_right := by decide +kernel

private def box27686_31_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2090_left.bind (run row27686Orientation.signs 17 0x637276539840637284a0217380734031327087a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram2091_run0 : Option (Grid 12) := box27686_31_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2091_run0_eq : (box27686_31_gram2090_left.bind (run row27686Orientation.signs 17 0x637276539840637284a0217380734031327087a38493a073a072a371537143717031)) = box27686_31_gram2091_run0 := by decide +kernel

private theorem box27686_31_gram2091_run : box27686_31_gram2090_left.bind (run row27686Orientation.signs 17 0x637276539840637284a0217380734031327087a38493a073a072a371537143717031) = box27686_31_gram2091_run0 :=
  box27686_31_gram2091_run0_eq

private def box27686_31_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2091_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2091_left : Option (Grid 12) := box27686_31_gram2091_leftRows.map Grid.ofRows
private theorem box27686_31_gram2091_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2091_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2091_left := by decide +kernel

private def box27686_31_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2091_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2091_right : Option (Grid 12) := box27686_31_gram2091_rightRows.map Grid.ofRows
private theorem box27686_31_gram2091_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2091_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2091_right := by decide +kernel

private def box27686_31_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2091_left.bind (run row27686Orientation.signs 32 0x409884a798b698a387a3a3828732967186718261762186b996b89675617586217621617598a38073975395417621a94061a5819397838273a653765391436352537187a3a983a273527375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2092_run0 : Option (Grid 12) := box27686_31_gram2092_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2092_run0_eq : (box27686_31_gram2091_left.bind (run row27686Orientation.signs 32 0x409884a798b698a387a3a3828732967186718261762186b996b89675617586217621617598a38073975395417621a94061a5819397838273a653765391436352537187a3a983a273527375a154a182a1a471a371)) = box27686_31_gram2092_run0 := by decide +kernel

private def box27686_31_gram2092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2092_run0.bind (run row27686Orientation.signs 10 0x409884a798b698a387a3a3828732967186718261))).map Grid.toRows)
private def box27686_31_gram2092_run32 : Option (Grid 12) := box27686_31_gram2092_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2092_run32_eq : (box27686_31_gram2092_run0.bind (run row27686Orientation.signs 10 0x409884a798b698a387a3a3828732967186718261)) = box27686_31_gram2092_run32 := by decide +kernel

private theorem box27686_31_gram2092_run : box27686_31_gram2091_left.bind (run row27686Orientation.signs 42 0x409884a798b698a387a3a3828732967186718261762186b996b89675617586217621617598a38073975395417621a94061a5819397838273a653765391436352537187a3a983a273527375a154a182a1a471a371) = box27686_31_gram2092_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409884a798b698a387a3a3828732967186718261762186b996b89675617586217621617598a38073975395417621a94061a5819397838273a653765391436352537187a3a983a273527375a154a182a1a471a371 box27686_31_gram2092_run0_eq (box27686_31_gram2092_run32_eq)

def box27686_31_gram2092 : Tree 12 := .close 42 0x409884a798b698a387a3a3828732967186718261762186b996b89675617586217621617598a38073975395417621a94061a5819397838273a653765391436352537187a3a983a273527375a154a182a1a471a371
private theorem box27686_31_gram2092_checked : box27686_31_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2091_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2092_run (by decide +kernel)

private def box27686_31_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2091_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b89675617598a3a2738621762161759753957195417621a940984061a5819397838273a6537653914363525371403184a043a787a35273a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2093_run0 : Option (Grid 12) := box27686_31_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2093_run0_eq : (box27686_31_gram2091_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b89675617598a3a2738621762161759753957195417621a940984061a5819397838273a6537653914363525371403184a043a787a35273a073807387a175a154a182a1a471a371)) = box27686_31_gram2093_run0 := by decide +kernel

private def box27686_31_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2093_run0.bind (run row27686Orientation.signs 12 0x98b698a3a382967186718261762186b996b89675617598a3))).map Grid.toRows)
private def box27686_31_gram2093_run32 : Option (Grid 12) := box27686_31_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2093_run32_eq : (box27686_31_gram2093_run0.bind (run row27686Orientation.signs 12 0x98b698a3a382967186718261762186b996b89675617598a3)) = box27686_31_gram2093_run32 := by decide +kernel

private theorem box27686_31_gram2093_run : box27686_31_gram2091_right.bind (run row27686Orientation.signs 44 0x98b698a3a382967186718261762186b996b89675617598a3a2738621762161759753957195417621a940984061a5819397838273a6537653914363525371403184a043a787a35273a073807387a175a154a182a1a471a371) = box27686_31_gram2093_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b698a3a382967186718261762186b996b89675617598a3a2738621762161759753957195417621a940984061a5819397838273a6537653914363525371403184a043a787a35273a073807387a175a154a182a1a471a371 box27686_31_gram2093_run0_eq (box27686_31_gram2093_run32_eq)

def box27686_31_gram2093 : Tree 12 := .close 44 0x98b698a3a382967186718261762186b996b89675617598a3a2738621762161759753957195417621a940984061a5819397838273a6537653914363525371403184a043a787a35273a073807387a175a154a182a1a471a371
private theorem box27686_31_gram2093_checked : box27686_31_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2091_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2093_run (by decide +kernel)

def box27686_31_gram2091 : Tree 12 := .split 17 0x637276539840637284a0217380734031327087a38493a073a072a371537143717031 1 10 (114460207341168) box27686_31_gram2092 box27686_31_gram2093
private theorem box27686_31_gram2091_checked : box27686_31_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2090_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2091_run box27686_31_gram2091_left_eq box27686_31_gram2091_right_eq box27686_31_gram2092_checked box27686_31_gram2093_checked

private def box27686_31_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2090_right.bind (run row27686Orientation.signs 19 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a37143717031))).map Grid.toRows)
private def box27686_31_gram2094_run0 : Option (Grid 12) := box27686_31_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2094_run0_eq : (box27686_31_gram2090_right.bind (run row27686Orientation.signs 19 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a37143717031)) = box27686_31_gram2094_run0 := by decide +kernel

private theorem box27686_31_gram2094_run : box27686_31_gram2090_right.bind (run row27686Orientation.signs 19 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a37143717031) = box27686_31_gram2094_run0 :=
  box27686_31_gram2094_run0_eq

private def box27686_31_gram2094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2094_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2094_left : Option (Grid 12) := box27686_31_gram2094_leftRows.map Grid.ofRows
private theorem box27686_31_gram2094_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2094_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2094_left := by decide +kernel

private def box27686_31_gram2094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2094_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2094_right : Option (Grid 12) := box27686_31_gram2094_rightRows.map Grid.ofRows
private theorem box27686_31_gram2094_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2094_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2094_right := by decide +kernel

private def box27686_31_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2094_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b896756175862176216175762161a598a39753a653765363529541a94081939783827352739143537187a375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2095_run0 : Option (Grid 12) := box27686_31_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2095_run0_eq : (box27686_31_gram2094_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b896756175862176216175762161a598a39753a653765363529541a94081939783827352739143537187a375a154a182a1a471a371)) = box27686_31_gram2095_run0 := by decide +kernel

private def box27686_31_gram2095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2095_run0.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_31_gram2095_run32 : Option (Grid 12) := box27686_31_gram2095_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2095_run32_eq : (box27686_31_gram2095_run0.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_31_gram2095_run32 := by decide +kernel

private theorem box27686_31_gram2095_run : box27686_31_gram2094_left.bind (run row27686Orientation.signs 33 0x96b898b696718671762186b996b896756175862176216175762161a598a39753a653765363529541a94081939783827352739143537187a375a154a182a1a471a371) = box27686_31_gram2095_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x96b898b696718671762186b996b896756175862176216175762161a598a39753a653765363529541a94081939783827352739143537187a375a154a182a1a471a371 box27686_31_gram2095_run0_eq (box27686_31_gram2095_run32_eq)

def box27686_31_gram2095 : Tree 12 := .close 33 0x96b898b696718671762186b996b896756175862176216175762161a598a39753a653765363529541a94081939783827352739143537187a375a154a182a1a471a371
private theorem box27686_31_gram2095_checked : box27686_31_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2094_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2095_run (by decide +kernel)

private def box27686_31_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2094_right.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b8967561758621762121a0617598a3a27382739571762132a03270a94061a59753a65376536352a05170519541503181939783527380735073984391435371403184a043a787a3a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2096_run0 : Option (Grid 12) := box27686_31_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2096_run0_eq : (box27686_31_gram2094_right.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b8967561758621762121a0617598a3a27382739571762132a03270a94061a59753a65376536352a05170519541503181939783527380735073984391435371403184a043a787a3a07375a154a182a1a471a371)) = box27686_31_gram2096_run0 := by decide +kernel

private def box27686_31_gram2096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2096_run0.bind (run row27686Orientation.signs 16 0x90a898b696718671762186b996b8967561758621762121a0617598a3a2738273))).map Grid.toRows)
private def box27686_31_gram2096_run32 : Option (Grid 12) := box27686_31_gram2096_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2096_run32_eq : (box27686_31_gram2096_run0.bind (run row27686Orientation.signs 16 0x90a898b696718671762186b996b8967561758621762121a0617598a3a2738273)) = box27686_31_gram2096_run32 := by decide +kernel

private theorem box27686_31_gram2096_run : box27686_31_gram2094_right.bind (run row27686Orientation.signs 48 0x90a898b696718671762186b996b8967561758621762121a0617598a3a27382739571762132a03270a94061a59753a65376536352a05170519541503181939783527380735073984391435371403184a043a787a3a07375a154a182a1a471a371) = box27686_31_gram2096_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x90a898b696718671762186b996b8967561758621762121a0617598a3a27382739571762132a03270a94061a59753a65376536352a05170519541503181939783527380735073984391435371403184a043a787a3a07375a154a182a1a471a371 box27686_31_gram2096_run0_eq (box27686_31_gram2096_run32_eq)

def box27686_31_gram2096 : Tree 12 := .close 48 0x90a898b696718671762186b996b8967561758621762121a0617598a3a27382739571762132a03270a94061a59753a65376536352a05170519541503181939783527380735073984391435371403184a043a787a3a07375a154a182a1a471a371
private theorem box27686_31_gram2096_checked : box27686_31_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2094_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2096_run (by decide +kernel)

def box27686_31_gram2094 : Tree 12 := .split 19 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a37143717031 1 10 (114460207341168) box27686_31_gram2095 box27686_31_gram2096
private theorem box27686_31_gram2094_checked : box27686_31_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2090_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2094_run box27686_31_gram2094_left_eq box27686_31_gram2094_right_eq box27686_31_gram2095_checked box27686_31_gram2096_checked

def box27686_31_gram2090 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (86676767153146) box27686_31_gram2091 box27686_31_gram2094
private theorem box27686_31_gram2090_checked : box27686_31_gram2090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2089_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2090_run box27686_31_gram2090_left_eq box27686_31_gram2090_right_eq box27686_31_gram2091_checked box27686_31_gram2094_checked

private def box27686_31_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2089_right.bind (run row27686Orientation.signs 4 0xa97475a197317031))).map Grid.toRows)
private def box27686_31_gram2097_run0 : Option (Grid 12) := box27686_31_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2097_run0_eq : (box27686_31_gram2089_right.bind (run row27686Orientation.signs 4 0xa97475a197317031)) = box27686_31_gram2097_run0 := by decide +kernel

private theorem box27686_31_gram2097_run : box27686_31_gram2089_right.bind (run row27686Orientation.signs 4 0xa97475a197317031) = box27686_31_gram2097_run0 :=
  box27686_31_gram2097_run0_eq

private def box27686_31_gram2097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2097_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram2097_left : Option (Grid 12) := box27686_31_gram2097_leftRows.map Grid.ofRows
private theorem box27686_31_gram2097_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2097_run0 0 0 3 7 (86676767153146) false = box27686_31_gram2097_left := by decide +kernel

private def box27686_31_gram2097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2097_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram2097_right : Option (Grid 12) := box27686_31_gram2097_rightRows.map Grid.ofRows
private theorem box27686_31_gram2097_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2097_run0 0 0 3 7 (86676767153146) true = box27686_31_gram2097_right := by decide +kernel

private def box27686_31_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2097_left.bind (run row27686Orientation.signs 13 0x6352527321736372327087a376536372a072a371537170313270))).map Grid.toRows)
private def box27686_31_gram2098_run0 : Option (Grid 12) := box27686_31_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2098_run0_eq : (box27686_31_gram2097_left.bind (run row27686Orientation.signs 13 0x6352527321736372327087a376536372a072a371537170313270)) = box27686_31_gram2098_run0 := by decide +kernel

private theorem box27686_31_gram2098_run : box27686_31_gram2097_left.bind (run row27686Orientation.signs 13 0x6352527321736372327087a376536372a072a371537170313270) = box27686_31_gram2098_run0 :=
  box27686_31_gram2098_run0_eq

private def box27686_31_gram2098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2098_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2098_left : Option (Grid 12) := box27686_31_gram2098_leftRows.map Grid.ofRows
private theorem box27686_31_gram2098_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2098_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2098_left := by decide +kernel

private def box27686_31_gram2098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2098_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2098_right : Option (Grid 12) := box27686_31_gram2098_rightRows.map Grid.ofRows
private theorem box27686_31_gram2098_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2098_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2098_right := by decide +kernel

private def box27686_31_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2098_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a940984097406175827381738073975387a184a1405195415031762184a0617581738073914387a1847153714051762143a761a587a3a2738173a0735073a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2099_run0 : Option (Grid 12) := box27686_31_gram2099_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2099_run0_eq : (box27686_31_gram2098_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a940984097406175827381738073975387a184a1405195415031762184a0617581738073914387a1847153714051762143a761a587a3a2738173a0735073a653765387a175a154a1a471a371)) = box27686_31_gram2099_run0 := by decide +kernel

private def box27686_31_gram2099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2099_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a94098409740617582738173))).map Grid.toRows)
private def box27686_31_gram2099_run32 : Option (Grid 12) := box27686_31_gram2099_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2099_run32_eq : (box27686_31_gram2099_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a94098409740617582738173)) = box27686_31_gram2099_run32 := by decide +kernel

private def box27686_31_gram2099_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2099_run32.bind (run row27686Orientation.signs 3 0x63b8b39898b6))).map Grid.toRows)
private def box27686_31_gram2099_run64 : Option (Grid 12) := box27686_31_gram2099_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2099_run64_eq : (box27686_31_gram2099_run32.bind (run row27686Orientation.signs 3 0x63b8b39898b6)) = box27686_31_gram2099_run64 := by decide +kernel

private theorem box27686_31_gram2099_run : box27686_31_gram2098_left.bind (run row27686Orientation.signs 67 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a940984097406175827381738073975387a184a1405195415031762184a0617581738073914387a1847153714051762143a761a587a3a2738173a0735073a653765387a175a154a1a471a371) = box27686_31_gram2099_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a940984097406175827381738073975387a184a1405195415031762184a0617581738073914387a1847153714051762143a761a587a3a2738173a0735073a653765387a175a154a1a471a371 box27686_31_gram2099_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a94098409740617582738173 box27686_31_gram2099_run32_eq (box27686_31_gram2099_run64_eq))

def box27686_31_gram2099 : Tree 12 := .close 67 0x63b8b39898b6967598a3a9839783a38263727681826186b996b898b69671867186b996b898b66175967186717621984096b8617584a186717621a940984097406175827381738073975387a184a1405195415031762184a0617581738073914387a1847153714051762143a761a587a3a2738173a0735073a653765387a175a154a1a471a371
private theorem box27686_31_gram2099_checked : box27686_31_gram2099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2098_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2099_run (by decide +kernel)

private def box27686_31_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2098_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a184a1405195415031762184a032a06175a2738173217380735073914353714031762132a084a743a761a587a3a273a073a653765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2100_run0 : Option (Grid 12) := box27686_31_gram2100_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2100_run0_eq : (box27686_31_gram2098_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a184a1405195415031762184a032a06175a2738173217380735073914353714031762132a084a743a761a587a3a273a073a653765387a175a154a150a1a471a371)) = box27686_31_gram2100_run0 := by decide +kernel

private def box27686_31_gram2100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2100_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a1))).map Grid.toRows)
private def box27686_31_gram2100_run32 : Option (Grid 12) := box27686_31_gram2100_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2100_run32_eq : (box27686_31_gram2100_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a1)) = box27686_31_gram2100_run32 := by decide +kernel

private def box27686_31_gram2100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2100_run32.bind (run row27686Orientation.signs 6 0x608280726072768160818261))).map Grid.toRows)
private def box27686_31_gram2100_run64 : Option (Grid 12) := box27686_31_gram2100_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2100_run64_eq : (box27686_31_gram2100_run32.bind (run row27686Orientation.signs 6 0x608280726072768160818261)) = box27686_31_gram2100_run64 := by decide +kernel

private theorem box27686_31_gram2100_run : box27686_31_gram2098_right.bind (run row27686Orientation.signs 70 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a184a1405195415031762184a032a06175a2738173217380735073914353714031762132a084a743a761a587a3a273a073a653765387a175a154a150a1a471a371) = box27686_31_gram2100_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a184a1405195415031762184a032a06175a2738173217380735073914353714031762132a084a743a761a587a3a273a073a653765387a175a154a150a1a471a371 box27686_31_gram2100_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a1 box27686_31_gram2100_run32_eq (box27686_31_gram2100_run64_eq))

def box27686_31_gram2100 : Tree 12 := .close 70 0x60828072607276816081826186b996b898b696756175978386b996b898b6967186717621984096b861758173217387a184a18671762132a0984097406175a2738273817321738073975387a184a1405195415031762184a032a06175a2738173217380735073914353714031762132a084a743a761a587a3a273a073a653765387a175a154a150a1a471a371
private theorem box27686_31_gram2100_checked : box27686_31_gram2100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2098_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2100_run (by decide +kernel)

def box27686_31_gram2098 : Tree 12 := .split 13 0x6352527321736372327087a376536372a072a371537170313270 1 10 (114460207341168) box27686_31_gram2099 box27686_31_gram2100
private theorem box27686_31_gram2098_checked : box27686_31_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2097_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2098_run box27686_31_gram2098_left_eq box27686_31_gram2098_right_eq box27686_31_gram2099_checked box27686_31_gram2100_checked

private def box27686_31_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2097_right.bind (run row27686Orientation.signs 12 0x63722173327084a787a376536372a072a371537170313270))).map Grid.toRows)
private def box27686_31_gram2101_run0 : Option (Grid 12) := box27686_31_gram2101_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2101_run0_eq : (box27686_31_gram2097_right.bind (run row27686Orientation.signs 12 0x63722173327084a787a376536372a072a371537170313270)) = box27686_31_gram2101_run0 := by decide +kernel

private theorem box27686_31_gram2101_run : box27686_31_gram2097_right.bind (run row27686Orientation.signs 12 0x63722173327084a787a376536372a072a371537170313270) = box27686_31_gram2101_run0 :=
  box27686_31_gram2101_run0_eq

private def box27686_31_gram2101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2101_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2101_left : Option (Grid 12) := box27686_31_gram2101_leftRows.map Grid.ofRows
private theorem box27686_31_gram2101_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2101_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2101_left := by decide +kernel

private def box27686_31_gram2101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2101_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2101_right : Option (Grid 12) := box27686_31_gram2101_rightRows.map Grid.ofRows
private theorem box27686_31_gram2101_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2101_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2101_right := by decide +kernel

private def box27686_31_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2101_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69671867186b996b898b6617596718671762196b898b66175967186717621984096b8617584a18671762184a098409740617581738073975387a1405195415031762184a061a582738173a6537653914363525371405143a787a35273a0738073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2102_run0 : Option (Grid 12) := box27686_31_gram2102_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2102_run0_eq : (box27686_31_gram2101_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69671867186b996b898b6617596718671762196b898b66175967186717621984096b8617584a18671762184a098409740617581738073975387a1405195415031762184a061a582738173a6537653914363525371405143a787a35273a0738073507375a154a150a1a471a371)) = box27686_31_gram2102_run0 := by decide +kernel

private def box27686_31_gram2102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2102_run0.bind (run row27686Orientation.signs 26 0x826186b996b898b69671867186b996b898b6617596718671762196b898b66175967186717621984096b8617584a18671762184a0))).map Grid.toRows)
private def box27686_31_gram2102_run32 : Option (Grid 12) := box27686_31_gram2102_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2102_run32_eq : (box27686_31_gram2102_run0.bind (run row27686Orientation.signs 26 0x826186b996b898b69671867186b996b898b6617596718671762196b898b66175967186717621984096b8617584a18671762184a0)) = box27686_31_gram2102_run32 := by decide +kernel

private theorem box27686_31_gram2102_run : box27686_31_gram2101_left.bind (run row27686Orientation.signs 58 0x826186b996b898b69671867186b996b898b6617596718671762196b898b66175967186717621984096b8617584a18671762184a098409740617581738073975387a1405195415031762184a061a582738173a6537653914363525371405143a787a35273a0738073507375a154a150a1a471a371) = box27686_31_gram2102_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x826186b996b898b69671867186b996b898b6617596718671762196b898b66175967186717621984096b8617584a18671762184a098409740617581738073975387a1405195415031762184a061a582738173a6537653914363525371405143a787a35273a0738073507375a154a150a1a471a371 box27686_31_gram2102_run0_eq (box27686_31_gram2102_run32_eq)

def box27686_31_gram2102 : Tree 12 := .close 58 0x826186b996b898b69671867186b996b898b6617596718671762196b898b66175967186717621984096b8617584a18671762184a098409740617581738073975387a1405195415031762184a061a582738173a6537653914363525371405143a787a35273a0738073507375a154a150a1a471a371
private theorem box27686_31_gram2102_checked : box27686_31_gram2102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2101_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2102_run (by decide +kernel)

private def box27686_31_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2101_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617586b996b898b6967186717621984096b86175827321738671762184a032a0984097406175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a6537653914363525371405143a732a787a35273a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2103_run0 : Option (Grid 12) := box27686_31_gram2103_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2103_run0_eq : (box27686_31_gram2101_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617586b996b898b6967186717621984096b86175827321738671762184a032a0984097406175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a6537653914363525371405143a732a787a35273a0738073507387a175a154a150a1a471a371)) = box27686_31_gram2103_run0 := by decide +kernel

private def box27686_31_gram2103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2103_run0.bind (run row27686Orientation.signs 26 0x826186b996b898b6617586b996b898b6967186717621984096b86175827321738671762184a032a0984097406175a27381732173))).map Grid.toRows)
private def box27686_31_gram2103_run32 : Option (Grid 12) := box27686_31_gram2103_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2103_run32_eq : (box27686_31_gram2103_run0.bind (run row27686Orientation.signs 26 0x826186b996b898b6617586b996b898b6967186717621984096b86175827321738671762184a032a0984097406175a27381732173)) = box27686_31_gram2103_run32 := by decide +kernel

private theorem box27686_31_gram2103_run : box27686_31_gram2101_right.bind (run row27686Orientation.signs 58 0x826186b996b898b6617586b996b898b6967186717621984096b86175827321738671762184a032a0984097406175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a6537653914363525371405143a732a787a35273a0738073507387a175a154a150a1a471a371) = box27686_31_gram2103_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x826186b996b898b6617586b996b898b6967186717621984096b86175827321738671762184a032a0984097406175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a6537653914363525371405143a732a787a35273a0738073507387a175a154a150a1a471a371 box27686_31_gram2103_run0_eq (box27686_31_gram2103_run32_eq)

def box27686_31_gram2103 : Tree 12 := .close 58 0x826186b996b898b6617586b996b898b6967186717621984096b86175827321738671762184a032a0984097406175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a6537653914363525371405143a732a787a35273a0738073507387a175a154a150a1a471a371
private theorem box27686_31_gram2103_checked : box27686_31_gram2103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2101_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2103_run (by decide +kernel)

def box27686_31_gram2101 : Tree 12 := .split 12 0x63722173327084a787a376536372a072a371537170313270 1 10 (114460207341168) box27686_31_gram2102 box27686_31_gram2103
private theorem box27686_31_gram2101_checked : box27686_31_gram2101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2097_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2101_run box27686_31_gram2101_left_eq box27686_31_gram2101_right_eq box27686_31_gram2102_checked box27686_31_gram2103_checked

def box27686_31_gram2097 : Tree 12 := .split 4 0xa97475a197317031 3 7 (86676767153146) box27686_31_gram2098 box27686_31_gram2101
private theorem box27686_31_gram2097_checked : box27686_31_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2089_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2097_run box27686_31_gram2097_left_eq box27686_31_gram2097_right_eq box27686_31_gram2098_checked box27686_31_gram2101_checked

def box27686_31_gram2089 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram2090 box27686_31_gram2097
theorem box27686_31_gram2089_checked : box27686_31_gram2089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2071_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2089_run box27686_31_gram2089_left_eq box27686_31_gram2089_right_eq box27686_31_gram2090_checked box27686_31_gram2097_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
