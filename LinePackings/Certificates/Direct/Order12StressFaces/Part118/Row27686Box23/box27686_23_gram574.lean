module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram532_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_23_gram574_run0 : Option (Grid 12) := box27686_23_gram574_run0Rows.map Grid.ofRows
private theorem box27686_23_gram574_run0_eq : (box27686_23_gram532_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_23_gram574_run0 := by decide +kernel

private theorem box27686_23_gram574_run : box27686_23_gram532_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_23_gram574_run0 :=
  box27686_23_gram574_run0_eq

private def box27686_23_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram574_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram574_left : Option (Grid 12) := box27686_23_gram574_leftRows.map Grid.ofRows
private theorem box27686_23_gram574_left_eq : splitChild? row27686Orientation.signs box27686_23_gram574_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram574_left := by decide +kernel

private def box27686_23_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram574_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram574_right : Option (Grid 12) := box27686_23_gram574_rightRows.map Grid.ofRows
private theorem box27686_23_gram574_right_eq : splitChild? row27686Orientation.signs box27686_23_gram574_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram574_right := by decide +kernel

private def box27686_23_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram574_left.bind (run row27686Orientation.signs 22 0x2130632021736052321052732173321075a3217398318431a03150314031213087a39143a371537143713270))).map Grid.toRows)
private def box27686_23_gram575_run0 : Option (Grid 12) := box27686_23_gram575_run0Rows.map Grid.ofRows
private theorem box27686_23_gram575_run0_eq : (box27686_23_gram574_left.bind (run row27686Orientation.signs 22 0x2130632021736052321052732173321075a3217398318431a03150314031213087a39143a371537143713270)) = box27686_23_gram575_run0 := by decide +kernel

private theorem box27686_23_gram575_run : box27686_23_gram574_left.bind (run row27686Orientation.signs 22 0x2130632021736052321052732173321075a3217398318431a03150314031213087a39143a371537143713270) = box27686_23_gram575_run0 :=
  box27686_23_gram575_run0_eq

private def box27686_23_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram575_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram575_left : Option (Grid 12) := box27686_23_gram575_leftRows.map Grid.ofRows
private theorem box27686_23_gram575_left_eq : splitChild? row27686Orientation.signs box27686_23_gram575_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram575_left := by decide +kernel

private def box27686_23_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram575_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram575_right : Option (Grid 12) := box27686_23_gram575_rightRows.map Grid.ofRows
private theorem box27686_23_gram575_right_eq : splitChild? row27686Orientation.signs box27686_23_gram575_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram575_right := by decide +kernel

private def box27686_23_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram575_left.bind (run row27686Orientation.signs 27 0x32a0974090a3a27352739741a03150314031a94098409140321087a375a380a384932173a0739143a4718471a3715371437170313210))).map Grid.toRows)
private def box27686_23_gram576_run0 : Option (Grid 12) := box27686_23_gram576_run0Rows.map Grid.ofRows
private theorem box27686_23_gram576_run0_eq : (box27686_23_gram575_left.bind (run row27686Orientation.signs 27 0x32a0974090a3a27352739741a03150314031a94098409140321087a375a380a384932173a0739143a4718471a3715371437170313210)) = box27686_23_gram576_run0 := by decide +kernel

private theorem box27686_23_gram576_run : box27686_23_gram575_left.bind (run row27686Orientation.signs 27 0x32a0974090a3a27352739741a03150314031a94098409140321087a375a380a384932173a0739143a4718471a3715371437170313210) = box27686_23_gram576_run0 :=
  box27686_23_gram576_run0_eq

private def box27686_23_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram576_run0 0 0 1 10 (151250306973011) false).map Grid.toRows)
private def box27686_23_gram576_left : Option (Grid 12) := box27686_23_gram576_leftRows.map Grid.ofRows
private theorem box27686_23_gram576_left_eq : splitChild? row27686Orientation.signs box27686_23_gram576_run0 0 0 1 10 (151250306973011) false = box27686_23_gram576_left := by decide +kernel

private def box27686_23_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram576_run0 0 0 1 10 (151250306973011) true).map Grid.toRows)
private def box27686_23_gram576_right : Option (Grid 12) := box27686_23_gram576_rightRows.map Grid.ofRows
private theorem box27686_23_gram576_right_eq : splitChild? row27686Orientation.signs box27686_23_gram576_run0 0 0 1 10 (151250306973011) true = box27686_23_gram576_right := by decide +kernel

private def box27686_23_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram576_left.bind (run row27686Orientation.signs 23 0x97319140961061a590a3a6536352605232a0a94090a3a2735273504132a0a940a273a04132a087a175a1a471a031))).map Grid.toRows)
private def box27686_23_gram577_run0 : Option (Grid 12) := box27686_23_gram577_run0Rows.map Grid.ofRows
private theorem box27686_23_gram577_run0_eq : (box27686_23_gram576_left.bind (run row27686Orientation.signs 23 0x97319140961061a590a3a6536352605232a0a94090a3a2735273504132a0a940a273a04132a087a175a1a471a031)) = box27686_23_gram577_run0 := by decide +kernel

private theorem box27686_23_gram577_run : box27686_23_gram576_left.bind (run row27686Orientation.signs 23 0x97319140961061a590a3a6536352605232a0a94090a3a2735273504132a0a940a273a04132a087a175a1a471a031) = box27686_23_gram577_run0 :=
  box27686_23_gram577_run0_eq

private def box27686_23_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram577_run0 0 0 3 7 (-22584324645244) false).map Grid.toRows)
private def box27686_23_gram577_left : Option (Grid 12) := box27686_23_gram577_leftRows.map Grid.ofRows
private theorem box27686_23_gram577_left_eq : splitChild? row27686Orientation.signs box27686_23_gram577_run0 0 0 3 7 (-22584324645244) false = box27686_23_gram577_left := by decide +kernel

private def box27686_23_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram577_run0 0 0 3 7 (-22584324645244) true).map Grid.toRows)
private def box27686_23_gram577_right : Option (Grid 12) := box27686_23_gram577_rightRows.map Grid.ofRows
private theorem box27686_23_gram577_right_eq : splitChild? row27686Orientation.signs box27686_23_gram577_run0 0 0 3 7 (-22584324645244) true = box27686_23_gram577_right := by decide +kernel

private def box27686_23_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram577_left.bind (run row27686Orientation.signs 28 0x52969673957352737692956263527632973132a0961061a592a3a27352739173a653635260526371537132a0a94097405273a073a3717031))).map Grid.toRows)
private def box27686_23_gram578_run0 : Option (Grid 12) := box27686_23_gram578_run0Rows.map Grid.ofRows
private theorem box27686_23_gram578_run0_eq : (box27686_23_gram577_left.bind (run row27686Orientation.signs 28 0x52969673957352737692956263527632973132a0961061a592a3a27352739173a653635260526371537132a0a94097405273a073a3717031)) = box27686_23_gram578_run0 := by decide +kernel

private theorem box27686_23_gram578_run : box27686_23_gram577_left.bind (run row27686Orientation.signs 28 0x52969673957352737692956263527632973132a0961061a592a3a27352739173a653635260526371537132a0a94097405273a073a3717031) = box27686_23_gram578_run0 :=
  box27686_23_gram578_run0_eq

def box27686_23_gram578 : Tree 12 := .close 28 0x52969673957352737692956263527632973132a0961061a592a3a27352739173a653635260526371537132a0a94097405273a073a3717031
private theorem box27686_23_gram578_checked : box27686_23_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram578_run (by decide +kernel)

private def box27686_23_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram577_right.bind (run row27686Orientation.signs 32 0xa965a693a95395626352637132a0961096b861a5a67592a390a398739573a2735273a653635260527632862132a0a940974086b987a39873a2738273527381732173a073a3717031))).map Grid.toRows)
private def box27686_23_gram579_run0 : Option (Grid 12) := box27686_23_gram579_run0Rows.map Grid.ofRows
private theorem box27686_23_gram579_run0_eq : (box27686_23_gram577_right.bind (run row27686Orientation.signs 32 0xa965a693a95395626352637132a0961096b861a5a67592a390a398739573a2735273a653635260527632862132a0a940974086b987a39873a2738273527381732173a073a3717031)) = box27686_23_gram579_run0 := by decide +kernel

private def box27686_23_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram579_run0.bind (run row27686Orientation.signs 4 0xa965a693a9539562))).map Grid.toRows)
private def box27686_23_gram579_run32 : Option (Grid 12) := box27686_23_gram579_run32Rows.map Grid.ofRows
private theorem box27686_23_gram579_run32_eq : (box27686_23_gram579_run0.bind (run row27686Orientation.signs 4 0xa965a693a9539562)) = box27686_23_gram579_run32 := by decide +kernel

private theorem box27686_23_gram579_run : box27686_23_gram577_right.bind (run row27686Orientation.signs 36 0xa965a693a95395626352637132a0961096b861a5a67592a390a398739573a2735273a653635260527632862132a0a940974086b987a39873a2738273527381732173a073a3717031) = box27686_23_gram579_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa965a693a95395626352637132a0961096b861a5a67592a390a398739573a2735273a653635260527632862132a0a940974086b987a39873a2738273527381732173a073a3717031 box27686_23_gram579_run0_eq (box27686_23_gram579_run32_eq)

def box27686_23_gram579 : Tree 12 := .close 36 0xa965a693a95395626352637132a0961096b861a5a67592a390a398739573a2735273a653635260527632862132a0a940974086b987a39873a2738273527381732173a073a3717031
private theorem box27686_23_gram579_checked : box27686_23_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram577_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram579_run (by decide +kernel)

def box27686_23_gram577 : Tree 12 := .split 23 0x97319140961061a590a3a6536352605232a0a94090a3a2735273504132a0a940a273a04132a087a175a1a471a031 3 7 (-22584324645244) box27686_23_gram578 box27686_23_gram579
private theorem box27686_23_gram577_checked : box27686_23_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram576_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram577_run box27686_23_gram577_left_eq box27686_23_gram577_right_eq box27686_23_gram578_checked box27686_23_gram579_checked

private def box27686_23_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram576_right.bind (run row27686Orientation.signs 28 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a2735273605275a1a471a371a031))).map Grid.toRows)
private def box27686_23_gram580_run0 : Option (Grid 12) := box27686_23_gram580_run0Rows.map Grid.ofRows
private theorem box27686_23_gram580_run0_eq : (box27686_23_gram576_right.bind (run row27686Orientation.signs 28 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a2735273605275a1a471a371a031)) = box27686_23_gram580_run0 := by decide +kernel

private theorem box27686_23_gram580_run : box27686_23_gram576_right.bind (run row27686Orientation.signs 28 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a2735273605275a1a471a371a031) = box27686_23_gram580_run0 :=
  box27686_23_gram580_run0_eq

def box27686_23_gram580 : Tree 12 := .close 28 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a2735273605275a1a471a371a031
private theorem box27686_23_gram580_checked : box27686_23_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram580_run (by decide +kernel)

def box27686_23_gram576 : Tree 12 := .split 27 0x32a0974090a3a27352739741a03150314031a94098409140321087a375a380a384932173a0739143a4718471a3715371437170313210 1 10 (151250306973011) box27686_23_gram577 box27686_23_gram580
private theorem box27686_23_gram576_checked : box27686_23_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram575_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram576_run box27686_23_gram576_left_eq box27686_23_gram576_right_eq box27686_23_gram577_checked box27686_23_gram580_checked

private def box27686_23_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram575_right.bind (run row27686Orientation.signs 32 0x926595745273975395629741961061a592a390a3a693a2736352605232a0a940961061a590a3a2735273a65363526052a4715471a03132a0a94075a352a3a2735273a173a07350739143a471a37163715371437170313210))).map Grid.toRows)
private def box27686_23_gram581_run0 : Option (Grid 12) := box27686_23_gram581_run0Rows.map Grid.ofRows
private theorem box27686_23_gram581_run0_eq : (box27686_23_gram575_right.bind (run row27686Orientation.signs 32 0x926595745273975395629741961061a592a390a3a693a2736352605232a0a940961061a590a3a2735273a65363526052a4715471a03132a0a94075a352a3a2735273a173a07350739143a471a37163715371437170313210)) = box27686_23_gram581_run0 := by decide +kernel

private def box27686_23_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram581_run0.bind (run row27686Orientation.signs 12 0x926595745273975395629741961061a592a390a3a693a273))).map Grid.toRows)
private def box27686_23_gram581_run32 : Option (Grid 12) := box27686_23_gram581_run32Rows.map Grid.ofRows
private theorem box27686_23_gram581_run32_eq : (box27686_23_gram581_run0.bind (run row27686Orientation.signs 12 0x926595745273975395629741961061a592a390a3a693a273)) = box27686_23_gram581_run32 := by decide +kernel

private theorem box27686_23_gram581_run : box27686_23_gram575_right.bind (run row27686Orientation.signs 44 0x926595745273975395629741961061a592a390a3a693a2736352605232a0a940961061a590a3a2735273a65363526052a4715471a03132a0a94075a352a3a2735273a173a07350739143a471a37163715371437170313210) = box27686_23_gram581_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x926595745273975395629741961061a592a390a3a693a2736352605232a0a940961061a590a3a2735273a65363526052a4715471a03132a0a94075a352a3a2735273a173a07350739143a471a37163715371437170313210 box27686_23_gram581_run0_eq (box27686_23_gram581_run32_eq)

def box27686_23_gram581 : Tree 12 := .close 44 0x926595745273975395629741961061a592a390a3a693a2736352605232a0a940961061a590a3a2735273a65363526052a4715471a03132a0a94075a352a3a2735273a173a07350739143a471a37163715371437170313210
private theorem box27686_23_gram581_checked : box27686_23_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram575_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram581_run (by decide +kernel)

def box27686_23_gram575 : Tree 12 := .split 22 0x2130632021736052321052732173321075a3217398318431a03150314031213087a39143a371537143713270 1 7 (-82972851789727) box27686_23_gram576 box27686_23_gram581
private theorem box27686_23_gram575_checked : box27686_23_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram574_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram575_run box27686_23_gram575_left_eq box27686_23_gram575_right_eq box27686_23_gram576_checked box27686_23_gram581_checked

private def box27686_23_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram574_right.bind (run row27686Orientation.signs 3 0x2173213087a3))).map Grid.toRows)
private def box27686_23_gram582_run0 : Option (Grid 12) := box27686_23_gram582_run0Rows.map Grid.ofRows
private theorem box27686_23_gram582_run0_eq : (box27686_23_gram574_right.bind (run row27686Orientation.signs 3 0x2173213087a3)) = box27686_23_gram582_run0 := by decide +kernel

private theorem box27686_23_gram582_run : box27686_23_gram574_right.bind (run row27686Orientation.signs 3 0x2173213087a3) = box27686_23_gram582_run0 :=
  box27686_23_gram582_run0_eq

private def box27686_23_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram582_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram582_left : Option (Grid 12) := box27686_23_gram582_leftRows.map Grid.ofRows
private theorem box27686_23_gram582_left_eq : splitChild? row27686Orientation.signs box27686_23_gram582_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram582_left := by decide +kernel

private def box27686_23_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram582_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram582_right : Option (Grid 12) := box27686_23_gram582_rightRows.map Grid.ofRows
private theorem box27686_23_gram582_right_eq : splitChild? row27686Orientation.signs box27686_23_gram582_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram582_right := by decide +kernel

private def box27686_23_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram582_left.bind (run row27686Orientation.signs 16 0x63206052847150314031327087a384735273a07375a1a3715371437170313210))).map Grid.toRows)
private def box27686_23_gram583_run0 : Option (Grid 12) := box27686_23_gram583_run0Rows.map Grid.ofRows
private theorem box27686_23_gram583_run0_eq : (box27686_23_gram582_left.bind (run row27686Orientation.signs 16 0x63206052847150314031327087a384735273a07375a1a3715371437170313210)) = box27686_23_gram583_run0 := by decide +kernel

private theorem box27686_23_gram583_run : box27686_23_gram582_left.bind (run row27686Orientation.signs 16 0x63206052847150314031327087a384735273a07375a1a3715371437170313210) = box27686_23_gram583_run0 :=
  box27686_23_gram583_run0_eq

private def box27686_23_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram583_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram583_left : Option (Grid 12) := box27686_23_gram583_leftRows.map Grid.ofRows
private theorem box27686_23_gram583_left_eq : splitChild? row27686Orientation.signs box27686_23_gram583_run0 0 0 1 10 (151290085734442) false = box27686_23_gram583_left := by decide +kernel

private def box27686_23_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram583_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram583_right : Option (Grid 12) := box27686_23_gram583_rightRows.map Grid.ofRows
private theorem box27686_23_gram583_right_eq : splitChild? row27686Orientation.signs box27686_23_gram583_run0 0 0 1 10 (151290085734442) true = box27686_23_gram583_right := by decide +kernel

private def box27686_23_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram583_left.bind (run row27686Orientation.signs 13 0xa940a0515041984090a35471a051a9408073507375a1a471a031))).map Grid.toRows)
private def box27686_23_gram584_run0 : Option (Grid 12) := box27686_23_gram584_run0Rows.map Grid.ofRows
private theorem box27686_23_gram584_run0_eq : (box27686_23_gram583_left.bind (run row27686Orientation.signs 13 0xa940a0515041984090a35471a051a9408073507375a1a471a031)) = box27686_23_gram584_run0 := by decide +kernel

private theorem box27686_23_gram584_run : box27686_23_gram583_left.bind (run row27686Orientation.signs 13 0xa940a0515041984090a35471a051a9408073507375a1a471a031) = box27686_23_gram584_run0 :=
  box27686_23_gram584_run0_eq

private def box27686_23_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram584_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram584_left : Option (Grid 12) := box27686_23_gram584_leftRows.map Grid.ofRows
private theorem box27686_23_gram584_left_eq : splitChild? row27686Orientation.signs box27686_23_gram584_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram584_left := by decide +kernel

private def box27686_23_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram584_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram584_right : Option (Grid 12) := box27686_23_gram584_rightRows.map Grid.ofRows
private theorem box27686_23_gram584_right_eq : splitChild? row27686Orientation.signs box27686_23_gram584_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram584_right := by decide +kernel

private def box27686_23_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram584_left.bind (run row27686Orientation.signs 32 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0a9409740961061a590a3a27352738173a653635260525371a0519731503140313270a940984087a375a390a384935273a07350739143a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram585_run0 : Option (Grid 12) := box27686_23_gram585_run0Rows.map Grid.ofRows
private theorem box27686_23_gram585_run0_eq : (box27686_23_gram584_left.bind (run row27686Orientation.signs 32 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0a9409740961061a590a3a27352738173a653635260525371a0519731503140313270a940984087a375a390a384935273a07350739143a3715371437170313270)) = box27686_23_gram585_run0 := by decide +kernel

private def box27686_23_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram585_run0.bind (run row27686Orientation.signs 32 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0))).map Grid.toRows)
private def box27686_23_gram585_run32 : Option (Grid 12) := box27686_23_gram585_run32Rows.map Grid.ofRows
private theorem box27686_23_gram585_run32_eq : (box27686_23_gram585_run0.bind (run row27686Orientation.signs 32 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0)) = box27686_23_gram585_run32 := by decide +kernel

private def box27686_23_gram585_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram585_run32.bind (run row27686Orientation.signs 17 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b9))).map Grid.toRows)
private def box27686_23_gram585_run64 : Option (Grid 12) := box27686_23_gram585_run64Rows.map Grid.ofRows
private theorem box27686_23_gram585_run64_eq : (box27686_23_gram585_run32.bind (run row27686Orientation.signs 17 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b9)) = box27686_23_gram585_run64 := by decide +kernel

private theorem box27686_23_gram585_run : box27686_23_gram584_left.bind (run row27686Orientation.signs 81 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0a9409740961061a590a3a27352738173a653635260525371a0519731503140313270a940984087a375a390a384935273a07350739143a3715371437170313270) = box27686_23_gram585_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0a9409740961061a590a3a27352738173a653635260525371a0519731503140313270a940984087a375a390a384935273a07350739143a3715371437170313270 box27686_23_gram585_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0 box27686_23_gram585_run32_eq (box27686_23_gram585_run64_eq))

def box27686_23_gram585 : Tree 12 := .close 81 0x819698a596a586a561a5a965a6939562635286b996b8a67592a36371862132a086b996b861a5a2738273527381732173a6536352763287a1862132a0a940961086b961a590a3987395738573a2738273527381732173a6536352605287a1503132a0a9409740961061a590a3a27352738173a653635260525371a0519731503140313270a940984087a375a390a384935273a07350739143a3715371437170313270
private theorem box27686_23_gram585_checked : box27686_23_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram585_run (by decide +kernel)

private def box27686_23_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram584_right.bind (run row27686Orientation.signs 32 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a56052763282a1a0515031a62161a59873a27382735273817321735073a653635253713270a9409840974097a387a375a390a384935273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram586_run0 : Option (Grid 12) := box27686_23_gram586_run0Rows.map Grid.ofRows
private theorem box27686_23_gram586_run0_eq : (box27686_23_gram584_right.bind (run row27686Orientation.signs 32 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a56052763282a1a0515031a62161a59873a27382735273817321735073a653635253713270a9409840974097a387a375a390a384935273a0739143a3715371437170313270)) = box27686_23_gram586_run0 := by decide +kernel

private def box27686_23_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram586_run0.bind (run row27686Orientation.signs 32 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a560527632))).map Grid.toRows)
private def box27686_23_gram586_run32 : Option (Grid 12) := box27686_23_gram586_run32Rows.map Grid.ofRows
private theorem box27686_23_gram586_run32_eq : (box27686_23_gram586_run0.bind (run row27686Orientation.signs 32 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a560527632)) = box27686_23_gram586_run32 := by decide +kernel

private def box27686_23_gram586_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram586_run32.bind (run row27686Orientation.signs 14 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b8))).map Grid.toRows)
private def box27686_23_gram586_run64 : Option (Grid 12) := box27686_23_gram586_run64Rows.map Grid.ofRows
private theorem box27686_23_gram586_run64_eq : (box27686_23_gram586_run32.bind (run row27686Orientation.signs 14 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b8)) = box27686_23_gram586_run64 := by decide +kernel

private theorem box27686_23_gram586_run : box27686_23_gram584_right.bind (run row27686Orientation.signs 78 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a56052763282a1a0515031a62161a59873a27382735273817321735073a653635253713270a9409840974097a387a375a390a384935273a0739143a3715371437170313270) = box27686_23_gram586_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a56052763282a1a0515031a62161a59873a27382735273817321735073a653635253713270a9409840974097a387a375a390a384935273a0739143a3715371437170313270 box27686_23_gram586_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a560527632 box27686_23_gram586_run32_eq (box27686_23_gram586_run64_eq))

private def box27686_23_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram586_run64 0 0 1 7 (-88665954618454) false).map Grid.toRows)
private def box27686_23_gram586_left : Option (Grid 12) := box27686_23_gram586_leftRows.map Grid.ofRows
private theorem box27686_23_gram586_left_eq : splitChild? row27686Orientation.signs box27686_23_gram586_run64 0 0 1 7 (-88665954618454) false = box27686_23_gram586_left := by decide +kernel

private def box27686_23_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram586_run64 0 0 1 7 (-88665954618454) true).map Grid.toRows)
private def box27686_23_gram586_right : Option (Grid 12) := box27686_23_gram586_rightRows.map Grid.ofRows
private theorem box27686_23_gram586_right_eq : splitChild? row27686Orientation.signs box27686_23_gram586_run64 0 0 1 7 (-88665954618454) true = box27686_23_gram586_right := by decide +kernel

private def box27686_23_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram586_left.bind (run row27686Orientation.signs 32 0x529692a396735273769295626352763295715371962192a03270a9409740914096b875a392a390a3a27352732173a0739143635275a1a471a37163715371437170318621))).map Grid.toRows)
private def box27686_23_gram587_run0 : Option (Grid 12) := box27686_23_gram587_run0Rows.map Grid.ofRows
private theorem box27686_23_gram587_run0_eq : (box27686_23_gram586_left.bind (run row27686Orientation.signs 32 0x529692a396735273769295626352763295715371962192a03270a9409740914096b875a392a390a3a27352732173a0739143635275a1a471a37163715371437170318621)) = box27686_23_gram587_run0 := by decide +kernel

private def box27686_23_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram587_run0.bind (run row27686Orientation.signs 2 0x529692a3))).map Grid.toRows)
private def box27686_23_gram587_run32 : Option (Grid 12) := box27686_23_gram587_run32Rows.map Grid.ofRows
private theorem box27686_23_gram587_run32_eq : (box27686_23_gram587_run0.bind (run row27686Orientation.signs 2 0x529692a3)) = box27686_23_gram587_run32 := by decide +kernel

private theorem box27686_23_gram587_run : box27686_23_gram586_left.bind (run row27686Orientation.signs 34 0x529692a396735273769295626352763295715371962192a03270a9409740914096b875a392a390a3a27352732173a0739143635275a1a471a37163715371437170318621) = box27686_23_gram587_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x529692a396735273769295626352763295715371962192a03270a9409740914096b875a392a390a3a27352732173a0739143635275a1a471a37163715371437170318621 box27686_23_gram587_run0_eq (box27686_23_gram587_run32_eq)

def box27686_23_gram587 : Tree 12 := .close 34 0x529692a396735273769295626352763295715371962192a03270a9409740914096b875a392a390a3a27352732173a0739143635275a1a471a37163715371437170318621
private theorem box27686_23_gram587_checked : box27686_23_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram587_run (by decide +kernel)

private def box27686_23_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram586_right.bind (run row27686Orientation.signs 24 0x529696a592a3a693a273527395436352a94095409610321052732173a073914375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram588_run0 : Option (Grid 12) := box27686_23_gram588_run0Rows.map Grid.ofRows
private theorem box27686_23_gram588_run0_eq : (box27686_23_gram586_right.bind (run row27686Orientation.signs 24 0x529696a592a3a693a273527395436352a94095409610321052732173a073914375a1a4715471a3716371537143717031)) = box27686_23_gram588_run0 := by decide +kernel

private theorem box27686_23_gram588_run : box27686_23_gram586_right.bind (run row27686Orientation.signs 24 0x529696a592a3a693a273527395436352a94095409610321052732173a073914375a1a4715471a3716371537143717031) = box27686_23_gram588_run0 :=
  box27686_23_gram588_run0_eq

def box27686_23_gram588 : Tree 12 := .close 24 0x529696a592a3a693a273527395436352a94095409610321052732173a073914375a1a4715471a3716371537143717031
private theorem box27686_23_gram588_checked : box27686_23_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram586_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram588_run (by decide +kernel)

def box27686_23_gram586 : Tree 12 := .split 78 0x86b996b861a5a6218621961086b996b861a5a6218621961086b996b861a5a6218621961086b996b861a590a3a6218621a940961086b961a590a3a621a940961061a590a3817387a1a62161a5817387a1a62161a5a62161a56052763282a1a0515031a62161a59873a27382735273817321735073a653635253713270a9409840974097a387a375a390a384935273a0739143a3715371437170313270 1 7 (-88665954618454) box27686_23_gram587 box27686_23_gram588
private theorem box27686_23_gram586_checked : box27686_23_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram586_run box27686_23_gram586_left_eq box27686_23_gram586_right_eq box27686_23_gram587_checked box27686_23_gram588_checked

def box27686_23_gram584 : Tree 12 := .split 13 0xa940a0515041984090a35471a051a9408073507375a1a471a031 3 7 (-10748148303349) box27686_23_gram585 box27686_23_gram586
private theorem box27686_23_gram584_checked : box27686_23_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram583_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram584_run box27686_23_gram584_left_eq box27686_23_gram584_right_eq box27686_23_gram585_checked box27686_23_gram586_checked

private def box27686_23_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram583_right.bind (run row27686Orientation.signs 32 0x529696a59574a693a953975395629652635296a392a3a2735273a65395626352637196a092a032a0a9409540a67590a3a273527360525471a03132a0a940a2735273507375a1a471a371a031))).map Grid.toRows)
private def box27686_23_gram589_run0 : Option (Grid 12) := box27686_23_gram589_run0Rows.map Grid.ofRows
private theorem box27686_23_gram589_run0_eq : (box27686_23_gram583_right.bind (run row27686Orientation.signs 32 0x529696a59574a693a953975395629652635296a392a3a2735273a65395626352637196a092a032a0a9409540a67590a3a273527360525471a03132a0a940a2735273507375a1a471a371a031)) = box27686_23_gram589_run0 := by decide +kernel

private def box27686_23_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram589_run0.bind (run row27686Orientation.signs 6 0x529696a59574a693a9539753))).map Grid.toRows)
private def box27686_23_gram589_run32 : Option (Grid 12) := box27686_23_gram589_run32Rows.map Grid.ofRows
private theorem box27686_23_gram589_run32_eq : (box27686_23_gram589_run0.bind (run row27686Orientation.signs 6 0x529696a59574a693a9539753)) = box27686_23_gram589_run32 := by decide +kernel

private theorem box27686_23_gram589_run : box27686_23_gram583_right.bind (run row27686Orientation.signs 38 0x529696a59574a693a953975395629652635296a392a3a2735273a65395626352637196a092a032a0a9409540a67590a3a273527360525471a03132a0a940a2735273507375a1a471a371a031) = box27686_23_gram589_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x529696a59574a693a953975395629652635296a392a3a2735273a65395626352637196a092a032a0a9409540a67590a3a273527360525471a03132a0a940a2735273507375a1a471a371a031 box27686_23_gram589_run0_eq (box27686_23_gram589_run32_eq)

def box27686_23_gram589 : Tree 12 := .close 38 0x529696a59574a693a953975395629652635296a392a3a2735273a65395626352637196a092a032a0a9409540a67590a3a273527360525471a03132a0a940a2735273507375a1a471a371a031
private theorem box27686_23_gram589_checked : box27686_23_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram589_run (by decide +kernel)

def box27686_23_gram583 : Tree 12 := .split 16 0x63206052847150314031327087a384735273a07375a1a3715371437170313210 1 10 (151290085734442) box27686_23_gram584 box27686_23_gram589
private theorem box27686_23_gram583_checked : box27686_23_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram582_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram583_run box27686_23_gram583_left_eq box27686_23_gram583_right_eq box27686_23_gram584_checked box27686_23_gram589_checked

private def box27686_23_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram582_right.bind (run row27686Orientation.signs 32 0xa9402130321090a384935273217321303210217321303210213063203210217398539543857184715471a0315031403132a0a94021303210957487a375a38473a273a1732173a0739143a4715471a3715371437170313210))).map Grid.toRows)
private def box27686_23_gram590_run0 : Option (Grid 12) := box27686_23_gram590_run0Rows.map Grid.ofRows
private theorem box27686_23_gram590_run0_eq : (box27686_23_gram582_right.bind (run row27686Orientation.signs 32 0xa9402130321090a384935273217321303210217321303210213063203210217398539543857184715471a0315031403132a0a94021303210957487a375a38473a273a1732173a0739143a4715471a3715371437170313210)) = box27686_23_gram590_run0 := by decide +kernel

private def box27686_23_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram590_run0.bind (run row27686Orientation.signs 12 0xa9402130321090a384935273217321303210217321303210))).map Grid.toRows)
private def box27686_23_gram590_run32 : Option (Grid 12) := box27686_23_gram590_run32Rows.map Grid.ofRows
private theorem box27686_23_gram590_run32_eq : (box27686_23_gram590_run0.bind (run row27686Orientation.signs 12 0xa9402130321090a384935273217321303210217321303210)) = box27686_23_gram590_run32 := by decide +kernel

private theorem box27686_23_gram590_run : box27686_23_gram582_right.bind (run row27686Orientation.signs 44 0xa9402130321090a384935273217321303210217321303210213063203210217398539543857184715471a0315031403132a0a94021303210957487a375a38473a273a1732173a0739143a4715471a3715371437170313210) = box27686_23_gram590_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa9402130321090a384935273217321303210217321303210213063203210217398539543857184715471a0315031403132a0a94021303210957487a375a38473a273a1732173a0739143a4715471a3715371437170313210 box27686_23_gram590_run0_eq (box27686_23_gram590_run32_eq)

private def box27686_23_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram590_run32 0 0 1 10 (150330653498585) false).map Grid.toRows)
private def box27686_23_gram590_left : Option (Grid 12) := box27686_23_gram590_leftRows.map Grid.ofRows
private theorem box27686_23_gram590_left_eq : splitChild? row27686Orientation.signs box27686_23_gram590_run32 0 0 1 10 (150330653498585) false = box27686_23_gram590_left := by decide +kernel

private def box27686_23_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram590_run32 0 0 1 10 (150330653498585) true).map Grid.toRows)
private def box27686_23_gram590_right : Option (Grid 12) := box27686_23_gram590_rightRows.map Grid.ofRows
private theorem box27686_23_gram590_right_eq : splitChild? row27686Orientation.signs box27686_23_gram590_run32 0 0 1 10 (150330653498585) true = box27686_23_gram590_right := by decide +kernel

private def box27686_23_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram590_left.bind (run row27686Orientation.signs 32 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a273527381732173807350736352605287a18471547163717051a940984021309610321061a590a380a352738173217380735073a6536352605287a175a1a471a03121303210))).map Grid.toRows)
private def box27686_23_gram591_run0 : Option (Grid 12) := box27686_23_gram591_run0Rows.map Grid.ofRows
private theorem box27686_23_gram591_run0_eq : (box27686_23_gram590_left.bind (run row27686Orientation.signs 32 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a273527381732173807350736352605287a18471547163717051a940984021309610321061a590a380a352738173217380735073a6536352605287a175a1a471a03121303210)) = box27686_23_gram591_run0 := by decide +kernel

private def box27686_23_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram591_run0.bind (run row27686Orientation.signs 32 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a27352738173))).map Grid.toRows)
private def box27686_23_gram591_run32 : Option (Grid 12) := box27686_23_gram591_run32Rows.map Grid.ofRows
private theorem box27686_23_gram591_run32_eq : (box27686_23_gram591_run0.bind (run row27686Orientation.signs 32 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a27352738173)) = box27686_23_gram591_run32 := by decide +kernel

private def box27686_23_gram591_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram591_run32.bind (run row27686Orientation.signs 32 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940))).map Grid.toRows)
private def box27686_23_gram591_run64 : Option (Grid 12) := box27686_23_gram591_run64Rows.map Grid.ofRows
private theorem box27686_23_gram591_run64_eq : (box27686_23_gram591_run32.bind (run row27686Orientation.signs 32 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940)) = box27686_23_gram591_run64 := by decide +kernel

private def box27686_23_gram591_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram591_run64.bind (run row27686Orientation.signs 2 0x92659574))).map Grid.toRows)
private def box27686_23_gram591_run96 : Option (Grid 12) := box27686_23_gram591_run96Rows.map Grid.ofRows
private theorem box27686_23_gram591_run96_eq : (box27686_23_gram591_run64.bind (run row27686Orientation.signs 2 0x92659574)) = box27686_23_gram591_run96 := by decide +kernel

private theorem box27686_23_gram591_run : box27686_23_gram590_left.bind (run row27686Orientation.signs 98 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a273527381732173807350736352605287a18471547163717051a940984021309610321061a590a380a352738173217380735073a6536352605287a175a1a471a03121303210) = box27686_23_gram591_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a273527381732173807350736352605287a18471547163717051a940984021309610321061a590a380a352738173217380735073a6536352605287a175a1a471a03121303210 box27686_23_gram591_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a27352738173 box27686_23_gram591_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940 box27686_23_gram591_run64_eq (box27686_23_gram591_run96_eq)))

def box27686_23_gram591 : Tree 12 := .close 98 0x92659574975395629652954096b898b692a390a3956296528621a94098409540321086b998b661a592a390a3a6938493a27382735273217380739562965263528621a940984095402130321086b961a592a390a3a6938493a27382735273817321739562635287a18471a940984021309610321061a592a390a3a6938493a273527381732173807350736352605287a18471547163717051a940984021309610321061a590a380a352738173217380735073a6536352605287a175a1a471a03121303210
private theorem box27686_23_gram591_checked : box27686_23_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram591_run (by decide +kernel)

private def box27686_23_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram590_right.bind (run row27686Orientation.signs 20 0x92659574975395629652547196a092a0a940a675957497a390a3a2735273605275a1a471a371a031))).map Grid.toRows)
private def box27686_23_gram592_run0 : Option (Grid 12) := box27686_23_gram592_run0Rows.map Grid.ofRows
private theorem box27686_23_gram592_run0_eq : (box27686_23_gram590_right.bind (run row27686Orientation.signs 20 0x92659574975395629652547196a092a0a940a675957497a390a3a2735273605275a1a471a371a031)) = box27686_23_gram592_run0 := by decide +kernel

private theorem box27686_23_gram592_run : box27686_23_gram590_right.bind (run row27686Orientation.signs 20 0x92659574975395629652547196a092a0a940a675957497a390a3a2735273605275a1a471a371a031) = box27686_23_gram592_run0 :=
  box27686_23_gram592_run0_eq

def box27686_23_gram592 : Tree 12 := .close 20 0x92659574975395629652547196a092a0a940a675957497a390a3a2735273605275a1a471a371a031
private theorem box27686_23_gram592_checked : box27686_23_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram592_run (by decide +kernel)

def box27686_23_gram590 : Tree 12 := .split 44 0xa9402130321090a384935273217321303210217321303210213063203210217398539543857184715471a0315031403132a0a94021303210957487a375a38473a273a1732173a0739143a4715471a3715371437170313210 1 10 (150330653498585) box27686_23_gram591 box27686_23_gram592
private theorem box27686_23_gram590_checked : box27686_23_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram582_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram590_run box27686_23_gram590_left_eq box27686_23_gram590_right_eq box27686_23_gram591_checked box27686_23_gram592_checked

def box27686_23_gram582 : Tree 12 := .split 3 0x2173213087a3 1 7 (-82972851789727) box27686_23_gram583 box27686_23_gram590
private theorem box27686_23_gram582_checked : box27686_23_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram582_run box27686_23_gram582_left_eq box27686_23_gram582_right_eq box27686_23_gram583_checked box27686_23_gram590_checked

def box27686_23_gram574 : Tree 12 := .split 2 0x87a175a1 3 7 (-16666236474296) box27686_23_gram575 box27686_23_gram582
theorem box27686_23_gram574_checked : box27686_23_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram532_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram574_run box27686_23_gram574_left_eq box27686_23_gram574_right_eq box27686_23_gram575_checked box27686_23_gram582_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
