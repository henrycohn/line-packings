module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1426_right.bind (run row27686Orientation.signs 3 0x923091733270))).map Grid.toRows)
private def box27686_22_gram1440_run0 : Option (Grid 12) := box27686_22_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1440_run0_eq : (box27686_22_gram1426_right.bind (run row27686Orientation.signs 3 0x923091733270)) = box27686_22_gram1440_run0 := by decide +kernel

private theorem box27686_22_gram1440_run : box27686_22_gram1426_right.bind (run row27686Orientation.signs 3 0x923091733270) = box27686_22_gram1440_run0 :=
  box27686_22_gram1440_run0_eq

private def box27686_22_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1440_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1440_left : Option (Grid 12) := box27686_22_gram1440_leftRows.map Grid.ofRows
private theorem box27686_22_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1440_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1440_left := by decide +kernel

private def box27686_22_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1440_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1440_right : Option (Grid 12) := box27686_22_gram1440_rightRows.map Grid.ofRows
private theorem box27686_22_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1440_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1440_right := by decide +kernel

private def box27686_22_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1440_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437197317031))).map Grid.toRows)
private def box27686_22_gram1441_run0 : Option (Grid 12) := box27686_22_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1441_run0_eq : (box27686_22_gram1440_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437197317031)) = box27686_22_gram1441_run0 := by decide +kernel

private theorem box27686_22_gram1441_run : box27686_22_gram1440_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437197317031) = box27686_22_gram1441_run0 :=
  box27686_22_gram1441_run0_eq

private def box27686_22_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1441_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1441_left : Option (Grid 12) := box27686_22_gram1441_leftRows.map Grid.ofRows
private theorem box27686_22_gram1441_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1441_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1441_left := by decide +kernel

private def box27686_22_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1441_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1441_right : Option (Grid 12) := box27686_22_gram1441_rightRows.map Grid.ofRows
private theorem box27686_22_gram1441_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1441_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1441_right := by decide +kernel

private def box27686_22_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1441_left.bind (run row27686Orientation.signs 20 0xa27332a050319840974084a787a390a3a27380735371a341a940a67587a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1442_run0 : Option (Grid 12) := box27686_22_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1442_run0_eq : (box27686_22_gram1441_left.bind (run row27686Orientation.signs 20 0xa27332a050319840974084a787a390a3a27380735371a341a940a67587a3a07375a1a471a051a341)) = box27686_22_gram1442_run0 := by decide +kernel

private theorem box27686_22_gram1442_run : box27686_22_gram1441_left.bind (run row27686Orientation.signs 20 0xa27332a050319840974084a787a390a3a27380735371a341a940a67587a3a07375a1a471a051a341) = box27686_22_gram1442_run0 :=
  box27686_22_gram1442_run0_eq

private def box27686_22_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1442_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1442_left : Option (Grid 12) := box27686_22_gram1442_leftRows.map Grid.ofRows
private theorem box27686_22_gram1442_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1442_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1442_left := by decide +kernel

private def box27686_22_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1442_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1442_right : Option (Grid 12) := box27686_22_gram1442_rightRows.map Grid.ofRows
private theorem box27686_22_gram1442_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1442_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1442_right := by decide +kernel

private def box27686_22_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1442_left.bind (run row27686Orientation.signs 32 0xa963a653a3828261632186b963a996b896a561a5a6218621a94086b982a761a596a390a38793819398739573a2738273a653635232a0a94097409540914087a390a3a98352732173a0736372a3415431403132a03270a940a073765391436372537143717031))).map Grid.toRows)
private def box27686_22_gram1443_run0 : Option (Grid 12) := box27686_22_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1443_run0_eq : (box27686_22_gram1442_left.bind (run row27686Orientation.signs 32 0xa963a653a3828261632186b963a996b896a561a5a6218621a94086b982a761a596a390a38793819398739573a2738273a653635232a0a94097409540914087a390a3a98352732173a0736372a3415431403132a03270a940a073765391436372537143717031)) = box27686_22_gram1443_run0 := by decide +kernel

private def box27686_22_gram1443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1443_run0.bind (run row27686Orientation.signs 19 0xa963a653a3828261632186b963a996b896a561a5a6218621a94086b982a761a596a390a38793))).map Grid.toRows)
private def box27686_22_gram1443_run32 : Option (Grid 12) := box27686_22_gram1443_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1443_run32_eq : (box27686_22_gram1443_run0.bind (run row27686Orientation.signs 19 0xa963a653a3828261632186b963a996b896a561a5a6218621a94086b982a761a596a390a38793)) = box27686_22_gram1443_run32 := by decide +kernel

private theorem box27686_22_gram1443_run : box27686_22_gram1442_left.bind (run row27686Orientation.signs 51 0xa963a653a3828261632186b963a996b896a561a5a6218621a94086b982a761a596a390a38793819398739573a2738273a653635232a0a94097409540914087a390a3a98352732173a0736372a3415431403132a03270a940a073765391436372537143717031) = box27686_22_gram1443_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa963a653a3828261632186b963a996b896a561a5a6218621a94086b982a761a596a390a38793819398739573a2738273a653635232a0a94097409540914087a390a3a98352732173a0736372a3415431403132a03270a940a073765391436372537143717031 box27686_22_gram1443_run0_eq (box27686_22_gram1443_run32_eq)

def box27686_22_gram1443 : Tree 12 := .close 51 0xa963a653a3828261632186b963a996b896a561a5a6218621a94086b982a761a596a390a38793819398739573a2738273a653635232a0a94097409540914087a390a3a98352732173a0736372a3415431403132a03270a940a073765391436372537143717031
private theorem box27686_22_gram1443_checked : box27686_22_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1442_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1443_run (by decide +kernel)

private def box27686_22_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1442_right.bind (run row27686Orientation.signs 32 0x52969675956276329671762163a996b896a561a598739573a621862192a082a0a9409740954086b961a587a396a392a390a3a9839873a2738273527321738073a653765363528741a34154315031403184a03270a9409740a67587a38493819398735273a073807391436372637153714371327170517531703132a0))).map Grid.toRows)
private def box27686_22_gram1444_run0 : Option (Grid 12) := box27686_22_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1444_run0_eq : (box27686_22_gram1442_right.bind (run row27686Orientation.signs 32 0x52969675956276329671762163a996b896a561a598739573a621862192a082a0a9409740954086b961a587a396a392a390a3a9839873a2738273527321738073a653765363528741a34154315031403184a03270a9409740a67587a38493819398735273a073807391436372637153714371327170517531703132a0)) = box27686_22_gram1444_run0 := by decide +kernel

private def box27686_22_gram1444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1444_run0.bind (run row27686Orientation.signs 30 0x52969675956276329671762163a996b896a561a598739573a621862192a082a0a9409740954086b961a587a396a392a390a3a9839873a27382735273))).map Grid.toRows)
private def box27686_22_gram1444_run32 : Option (Grid 12) := box27686_22_gram1444_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1444_run32_eq : (box27686_22_gram1444_run0.bind (run row27686Orientation.signs 30 0x52969675956276329671762163a996b896a561a598739573a621862192a082a0a9409740954086b961a587a396a392a390a3a9839873a27382735273)) = box27686_22_gram1444_run32 := by decide +kernel

private theorem box27686_22_gram1444_run : box27686_22_gram1442_right.bind (run row27686Orientation.signs 62 0x52969675956276329671762163a996b896a561a598739573a621862192a082a0a9409740954086b961a587a396a392a390a3a9839873a2738273527321738073a653765363528741a34154315031403184a03270a9409740a67587a38493819398735273a073807391436372637153714371327170517531703132a0) = box27686_22_gram1444_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x52969675956276329671762163a996b896a561a598739573a621862192a082a0a9409740954086b961a587a396a392a390a3a9839873a2738273527321738073a653765363528741a34154315031403184a03270a9409740a67587a38493819398735273a073807391436372637153714371327170517531703132a0 box27686_22_gram1444_run0_eq (box27686_22_gram1444_run32_eq)

def box27686_22_gram1444 : Tree 12 := .close 62 0x52969675956276329671762163a996b896a561a598739573a621862192a082a0a9409740954086b961a587a396a392a390a3a9839873a2738273527321738073a653765363528741a34154315031403184a03270a9409740a67587a38493819398735273a073807391436372637153714371327170517531703132a0
private theorem box27686_22_gram1444_checked : box27686_22_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1442_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1444_run (by decide +kernel)

def box27686_22_gram1442 : Tree 12 := .split 20 0xa27332a050319840974084a787a390a3a27380735371a341a940a67587a3a07375a1a471a051a341 3 7 (59900810191492) box27686_22_gram1443 box27686_22_gram1444
private theorem box27686_22_gram1442_checked : box27686_22_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1441_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1442_run box27686_22_gram1442_left_eq box27686_22_gram1442_right_eq box27686_22_gram1443_checked box27686_22_gram1444_checked

private def box27686_22_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1441_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a27321739143a62132a0a94090a3a27321736372a051705154315031403132a0a940a2735371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1445_run0 : Option (Grid 12) := box27686_22_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1445_run0_eq : (box27686_22_gram1441_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a27321739143a62132a0a94090a3a27321736372a051705154315031403132a0a940a2735371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_22_gram1445_run0 := by decide +kernel

private def box27686_22_gram1445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1445_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a2732173))).map Grid.toRows)
private def box27686_22_gram1445_run32 : Option (Grid 12) := box27686_22_gram1445_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1445_run32_eq : (box27686_22_gram1445_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a2732173)) = box27686_22_gram1445_run32 := by decide +kernel

private def box27686_22_gram1445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1445_run32.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967186217621632186b996b898b661a52173))).map Grid.toRows)
private def box27686_22_gram1445_run64 : Option (Grid 12) := box27686_22_gram1445_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1445_run64_eq : (box27686_22_gram1445_run32.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967186217621632186b996b898b661a52173)) = box27686_22_gram1445_run64 := by decide +kernel

private theorem box27686_22_gram1445_run : box27686_22_gram1441_right.bind (run row27686Orientation.signs 77 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a27321739143a62132a0a94090a3a27321736372a051705154315031403132a0a940a2735371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_22_gram1445_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a27321739143a62132a0a94090a3a27321736372a051705154315031403132a0a940a2735371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341 box27686_22_gram1445_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a2732173 box27686_22_gram1445_run32_eq (box27686_22_gram1445_run64_eq))

def box27686_22_gram1445 : Tree 12 := .close 77 0x63b996b8b39898b6967186217621632186b996b898b661a521739671a6218621762186b961a59675a2738273a6539671a6217621632132a061a5819398739573a273217376a2a62132a097409540914061a587a390a3a27321739143a62132a0a94090a3a27321736372a051705154315031403132a0a940a2735371a34132a0984084a743a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_22_gram1445_checked : box27686_22_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1441_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1445_run (by decide +kernel)

def box27686_22_gram1441 : Tree 12 := .split 8 0x403132705073a4716371437197317031 1 10 (150992513048507) box27686_22_gram1442 box27686_22_gram1445
private theorem box27686_22_gram1441_checked : box27686_22_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1440_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1441_run box27686_22_gram1441_left_eq box27686_22_gram1441_right_eq box27686_22_gram1442_checked box27686_22_gram1445_checked

private def box27686_22_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1440_right.bind (run row27686Orientation.signs 3 0x327097417031))).map Grid.toRows)
private def box27686_22_gram1446_run0 : Option (Grid 12) := box27686_22_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1446_run0_eq : (box27686_22_gram1440_right.bind (run row27686Orientation.signs 3 0x327097417031)) = box27686_22_gram1446_run0 := by decide +kernel

private theorem box27686_22_gram1446_run : box27686_22_gram1440_right.bind (run row27686Orientation.signs 3 0x327097417031) = box27686_22_gram1446_run0 :=
  box27686_22_gram1446_run0_eq

private def box27686_22_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1446_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1446_left : Option (Grid 12) := box27686_22_gram1446_leftRows.map Grid.ofRows
private theorem box27686_22_gram1446_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1446_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1446_left := by decide +kernel

private def box27686_22_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1446_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1446_right : Option (Grid 12) := box27686_22_gram1446_rightRows.map Grid.ofRows
private theorem box27686_22_gram1446_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1446_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1446_right := by decide +kernel

private def box27686_22_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1446_left.bind (run row27686Orientation.signs 4 0x7653637275a1a471))).map Grid.toRows)
private def box27686_22_gram1447_run0 : Option (Grid 12) := box27686_22_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1447_run0_eq : (box27686_22_gram1446_left.bind (run row27686Orientation.signs 4 0x7653637275a1a471)) = box27686_22_gram1447_run0 := by decide +kernel

private theorem box27686_22_gram1447_run : box27686_22_gram1446_left.bind (run row27686Orientation.signs 4 0x7653637275a1a471) = box27686_22_gram1447_run0 :=
  box27686_22_gram1447_run0_eq

private def box27686_22_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1447_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1447_left : Option (Grid 12) := box27686_22_gram1447_leftRows.map Grid.ofRows
private theorem box27686_22_gram1447_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1447_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1447_left := by decide +kernel

private def box27686_22_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1447_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1447_right : Option (Grid 12) := box27686_22_gram1447_rightRows.map Grid.ofRows
private theorem box27686_22_gram1447_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1447_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1447_right := by decide +kernel

private def box27686_22_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1447_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a3819398738273914390439671a3414031a621762161a58793a6219840974084a743a761a587a3a27321738073a6537653914390436352a3414031327043a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_22_gram1448_run0 : Option (Grid 12) := box27686_22_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1448_run0_eq : (box27686_22_gram1447_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a3819398738273914390439671a3414031a621762161a58793a6219840974084a743a761a587a3a27321738073a6537653914390436352a3414031327043a787a352736372a371537170313270)) = box27686_22_gram1448_run0 := by decide +kernel

private def box27686_22_gram1448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1448_run0.bind (run row27686Orientation.signs 16 0x98b698739671862176219740914086b961a587a3819398738273914390439671))).map Grid.toRows)
private def box27686_22_gram1448_run32 : Option (Grid 12) := box27686_22_gram1448_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1448_run32_eq : (box27686_22_gram1448_run0.bind (run row27686Orientation.signs 16 0x98b698739671862176219740914086b961a587a3819398738273914390439671)) = box27686_22_gram1448_run32 := by decide +kernel

private theorem box27686_22_gram1448_run : box27686_22_gram1447_left.bind (run row27686Orientation.signs 48 0x98b698739671862176219740914086b961a587a3819398738273914390439671a3414031a621762161a58793a6219840974084a743a761a587a3a27321738073a6537653914390436352a3414031327043a787a352736372a371537170313270) = box27686_22_gram1448_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b698739671862176219740914086b961a587a3819398738273914390439671a3414031a621762161a58793a6219840974084a743a761a587a3a27321738073a6537653914390436352a3414031327043a787a352736372a371537170313270 box27686_22_gram1448_run0_eq (box27686_22_gram1448_run32_eq)

def box27686_22_gram1448 : Tree 12 := .close 48 0x98b698739671862176219740914086b961a587a3819398738273914390439671a3414031a621762161a58793a6219840974084a743a761a587a3a27321738073a6537653914390436352a3414031327043a787a352736372a371537170313270
private theorem box27686_22_gram1448_checked : box27686_22_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1447_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1448_run (by decide +kernel)

private def box27686_22_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1447_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a5967587a38193987382739143904396719571a341a6217621974043a761a5a621984061a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270))).map Grid.toRows)
private def box27686_22_gram1449_run0 : Option (Grid 12) := box27686_22_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1449_run0_eq : (box27686_22_gram1447_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a5967587a38193987382739143904396719571a341a6217621974043a761a5a621984061a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270)) = box27686_22_gram1449_run0 := by decide +kernel

private def box27686_22_gram1449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1449_run0.bind (run row27686Orientation.signs 20 0x86b996b898b69873967186217621974086b961a5967587a38193987382739143904396719571a341))).map Grid.toRows)
private def box27686_22_gram1449_run32 : Option (Grid 12) := box27686_22_gram1449_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1449_run32_eq : (box27686_22_gram1449_run0.bind (run row27686Orientation.signs 20 0x86b996b898b69873967186217621974086b961a5967587a38193987382739143904396719571a341)) = box27686_22_gram1449_run32 := by decide +kernel

private theorem box27686_22_gram1449_run : box27686_22_gram1447_right.bind (run row27686Orientation.signs 52 0x86b996b898b69873967186217621974086b961a5967587a38193987382739143904396719571a341a6217621974043a761a5a621984061a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270) = box27686_22_gram1449_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b69873967186217621974086b961a5967587a38193987382739143904396719571a341a6217621974043a761a5a621984061a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270 box27686_22_gram1449_run0_eq (box27686_22_gram1449_run32_eq)

def box27686_22_gram1449 : Tree 12 := .close 52 0x86b996b898b69873967186217621974086b961a5967587a38193987382739143904396719571a341a6217621974043a761a5a621984061a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a371537170313270
private theorem box27686_22_gram1449_checked : box27686_22_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1447_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1449_run (by decide +kernel)

def box27686_22_gram1447 : Tree 12 := .split 4 0x7653637275a1a471 3 7 (59900810191492) box27686_22_gram1448 box27686_22_gram1449
private theorem box27686_22_gram1447_checked : box27686_22_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1446_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1447_run box27686_22_gram1447_left_eq box27686_22_gram1447_right_eq box27686_22_gram1448_checked box27686_22_gram1449_checked

private def box27686_22_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1446_right.bind (run row27686Orientation.signs 26 0x90436372a341a94084a743a787a38073904376a2a051a3415031403143a787a3a273527350735371a34143a7a67575a1a471a341))).map Grid.toRows)
private def box27686_22_gram1450_run0 : Option (Grid 12) := box27686_22_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1450_run0_eq : (box27686_22_gram1446_right.bind (run row27686Orientation.signs 26 0x90436372a341a94084a743a787a38073904376a2a051a3415031403143a787a3a273527350735371a34143a7a67575a1a471a341)) = box27686_22_gram1450_run0 := by decide +kernel

private theorem box27686_22_gram1450_run : box27686_22_gram1446_right.bind (run row27686Orientation.signs 26 0x90436372a341a94084a743a787a38073904376a2a051a3415031403143a787a3a273527350735371a34143a7a67575a1a471a341) = box27686_22_gram1450_run0 :=
  box27686_22_gram1450_run0_eq

private def box27686_22_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1450_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1450_left : Option (Grid 12) := box27686_22_gram1450_leftRows.map Grid.ofRows
private theorem box27686_22_gram1450_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1450_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1450_left := by decide +kernel

private def box27686_22_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1450_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1450_right : Option (Grid 12) := box27686_22_gram1450_rightRows.map Grid.ofRows
private theorem box27686_22_gram1450_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1450_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1450_right := by decide +kernel

private def box27686_22_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1450_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621974086b996a561a59571a621a94061a581939873a27382732173a6539143904396726352a34140313270974043a787a392a35273703132709840))).map Grid.toRows)
private def box27686_22_gram1451_run0 : Option (Grid 12) := box27686_22_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1451_run0_eq : (box27686_22_gram1450_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621974086b996a561a59571a621a94061a581939873a27382732173a6539143904396726352a34140313270974043a787a392a35273703132709840)) = box27686_22_gram1451_run0 := by decide +kernel

private def box27686_22_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1451_run0.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_22_gram1451_run32 : Option (Grid 12) := box27686_22_gram1451_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1451_run32_eq : (box27686_22_gram1451_run0.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_22_gram1451_run32 := by decide +kernel

private theorem box27686_22_gram1451_run : box27686_22_gram1450_left.bind (run row27686Orientation.signs 34 0x96b898b6967186217621974086b996a561a59571a621a94061a581939873a27382732173a6539143904396726352a34140313270974043a787a392a35273703132709840) = box27686_22_gram1451_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x96b898b6967186217621974086b996a561a59571a621a94061a581939873a27382732173a6539143904396726352a34140313270974043a787a392a35273703132709840 box27686_22_gram1451_run0_eq (box27686_22_gram1451_run32_eq)

def box27686_22_gram1451 : Tree 12 := .close 34 0x96b898b6967186217621974086b996a561a59571a621a94061a581939873a27382732173a6539143904396726352a34140313270974043a787a392a35273703132709840
private theorem box27686_22_gram1451_checked : box27686_22_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1450_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1451_run (by decide +kernel)

private def box27686_22_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1450_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b99675617581939873827395717621974061a521739143904376924031a62192a03270a940974043a761a596a392a3a2732173a073a653635263715371703132709840))).map Grid.toRows)
private def box27686_22_gram1452_run0 : Option (Grid 12) := box27686_22_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1452_run0_eq : (box27686_22_gram1450_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b99675617581939873827395717621974061a521739143904376924031a62192a03270a940974043a761a596a392a3a2732173a073a653635263715371703132709840)) = box27686_22_gram1452_run0 := by decide +kernel

private def box27686_22_gram1452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1452_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762186b99675))).map Grid.toRows)
private def box27686_22_gram1452_run32 : Option (Grid 12) := box27686_22_gram1452_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1452_run32_eq : (box27686_22_gram1452_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762186b99675)) = box27686_22_gram1452_run32 := by decide +kernel

private theorem box27686_22_gram1452_run : box27686_22_gram1450_right.bind (run row27686Orientation.signs 39 0x96b898b696718621762186b99675617581939873827395717621974061a521739143904376924031a62192a03270a940974043a761a596a392a3a2732173a073a653635263715371703132709840) = box27686_22_gram1452_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b696718621762186b99675617581939873827395717621974061a521739143904376924031a62192a03270a940974043a761a596a392a3a2732173a073a653635263715371703132709840 box27686_22_gram1452_run0_eq (box27686_22_gram1452_run32_eq)

def box27686_22_gram1452 : Tree 12 := .close 39 0x96b898b696718621762186b99675617581939873827395717621974061a521739143904376924031a62192a03270a940974043a761a596a392a3a2732173a073a653635263715371703132709840
private theorem box27686_22_gram1452_checked : box27686_22_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1450_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1452_run (by decide +kernel)

def box27686_22_gram1450 : Tree 12 := .split 26 0x90436372a341a94084a743a787a38073904376a2a051a3415031403143a787a3a273527350735371a34143a7a67575a1a471a341 3 7 (59900810191492) box27686_22_gram1451 box27686_22_gram1452
private theorem box27686_22_gram1450_checked : box27686_22_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1446_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1450_run box27686_22_gram1450_left_eq box27686_22_gram1450_right_eq box27686_22_gram1451_checked box27686_22_gram1452_checked

def box27686_22_gram1446 : Tree 12 := .split 3 0x327097417031 1 10 (150992513048507) box27686_22_gram1447 box27686_22_gram1450
private theorem box27686_22_gram1446_checked : box27686_22_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1440_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1446_run box27686_22_gram1446_left_eq box27686_22_gram1446_right_eq box27686_22_gram1447_checked box27686_22_gram1450_checked

def box27686_22_gram1440 : Tree 12 := .split 3 0x923091733270 1 7 (-82539853424831) box27686_22_gram1441 box27686_22_gram1446
theorem box27686_22_gram1440_checked : box27686_22_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1426_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1440_run box27686_22_gram1440_left_eq box27686_22_gram1440_right_eq box27686_22_gram1441_checked box27686_22_gram1446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
