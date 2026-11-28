module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram602_right.bind (run row27686Orientation.signs 3 0x75a1a471a931))).map Grid.toRows)
private def box27686_25_gram650_run0 : Option (Grid 12) := box27686_25_gram650_run0Rows.map Grid.ofRows
private theorem box27686_25_gram650_run0_eq : (box27686_25_gram602_right.bind (run row27686Orientation.signs 3 0x75a1a471a931)) = box27686_25_gram650_run0 := by decide +kernel

private theorem box27686_25_gram650_run : box27686_25_gram602_right.bind (run row27686Orientation.signs 3 0x75a1a471a931) = box27686_25_gram650_run0 :=
  box27686_25_gram650_run0_eq

private def box27686_25_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram650_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram650_left : Option (Grid 12) := box27686_25_gram650_leftRows.map Grid.ofRows
private theorem box27686_25_gram650_left_eq : splitChild? row27686Orientation.signs box27686_25_gram650_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram650_left := by decide +kernel

private def box27686_25_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram650_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram650_right : Option (Grid 12) := box27686_25_gram650_rightRows.map Grid.ofRows
private theorem box27686_25_gram650_right_eq : splitChild? row27686Orientation.signs box27686_25_gram650_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram650_right := by decide +kernel

private def box27686_25_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram650_left.bind (run row27686Orientation.signs 22 0x6320321021736052527332a0a940213075a3a273985395435471a031503140313270a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram651_run0 : Option (Grid 12) := box27686_25_gram651_run0Rows.map Grid.ofRows
private theorem box27686_25_gram651_run0_eq : (box27686_25_gram650_left.bind (run row27686Orientation.signs 22 0x6320321021736052527332a0a940213075a3a273985395435471a031503140313270a073a371537143717031)) = box27686_25_gram651_run0 := by decide +kernel

private theorem box27686_25_gram651_run : box27686_25_gram650_left.bind (run row27686Orientation.signs 22 0x6320321021736052527332a0a940213075a3a273985395435471a031503140313270a073a371537143717031) = box27686_25_gram651_run0 :=
  box27686_25_gram651_run0_eq

private def box27686_25_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram651_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram651_left : Option (Grid 12) := box27686_25_gram651_leftRows.map Grid.ofRows
private theorem box27686_25_gram651_left_eq : splitChild? row27686Orientation.signs box27686_25_gram651_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram651_left := by decide +kernel

private def box27686_25_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram651_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram651_right : Option (Grid 12) := box27686_25_gram651_rightRows.map Grid.ofRows
private theorem box27686_25_gram651_right_eq : splitChild? row27686Orientation.signs box27686_25_gram651_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram651_right := by decide +kernel

private def box27686_25_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram651_left.bind (run row27686Orientation.signs 28 0x32a052739840974090a38493a27384719741503140313270a9409840914087a375a390a380a38493a173a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram652_run0 : Option (Grid 12) := box27686_25_gram652_run0Rows.map Grid.ofRows
private theorem box27686_25_gram652_run0_eq : (box27686_25_gram651_left.bind (run row27686Orientation.signs 28 0x32a052739840974090a38493a27384719741503140313270a9409840914087a375a390a380a38493a173a0739143a471a371537143717031)) = box27686_25_gram652_run0 := by decide +kernel

private theorem box27686_25_gram652_run : box27686_25_gram651_left.bind (run row27686Orientation.signs 28 0x32a052739840974090a38493a27384719741503140313270a9409840914087a375a390a380a38493a173a0739143a471a371537143717031) = box27686_25_gram652_run0 :=
  box27686_25_gram652_run0_eq

private def box27686_25_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram652_run0 0 0 1 10 (151195701646955) false).map Grid.toRows)
private def box27686_25_gram652_left : Option (Grid 12) := box27686_25_gram652_leftRows.map Grid.ofRows
private theorem box27686_25_gram652_left_eq : splitChild? row27686Orientation.signs box27686_25_gram652_run0 0 0 1 10 (151195701646955) false = box27686_25_gram652_left := by decide +kernel

private def box27686_25_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram652_run0 0 0 1 10 (151195701646955) true).map Grid.toRows)
private def box27686_25_gram652_right : Option (Grid 12) := box27686_25_gram652_rightRows.map Grid.ofRows
private theorem box27686_25_gram652_right_eq : splitChild? row27686Orientation.signs box27686_25_gram652_run0 0 0 1 10 (151195701646955) true = box27686_25_gram652_right := by decide +kernel

private def box27686_25_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram652_left.bind (run row27686Orientation.signs 27 0xa940961061a5a675a653635260527632973132a090a3a2735273635232a0a94090a3a273527332a0a9409140a27387a175a1a471a031))).map Grid.toRows)
private def box27686_25_gram653_run0 : Option (Grid 12) := box27686_25_gram653_run0Rows.map Grid.ofRows
private theorem box27686_25_gram653_run0_eq : (box27686_25_gram652_left.bind (run row27686Orientation.signs 27 0xa940961061a5a675a653635260527632973132a090a3a2735273635232a0a94090a3a273527332a0a9409140a27387a175a1a471a031)) = box27686_25_gram653_run0 := by decide +kernel

private theorem box27686_25_gram653_run : box27686_25_gram652_left.bind (run row27686Orientation.signs 27 0xa940961061a5a675a653635260527632973132a090a3a2735273635232a0a94090a3a273527332a0a9409140a27387a175a1a471a031) = box27686_25_gram653_run0 :=
  box27686_25_gram653_run0_eq

private def box27686_25_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram653_run0 0 0 3 7 (-21638808480306) false).map Grid.toRows)
private def box27686_25_gram653_left : Option (Grid 12) := box27686_25_gram653_leftRows.map Grid.ofRows
private theorem box27686_25_gram653_left_eq : splitChild? row27686Orientation.signs box27686_25_gram653_run0 0 0 3 7 (-21638808480306) false = box27686_25_gram653_left := by decide +kernel

private def box27686_25_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram653_run0 0 0 3 7 (-21638808480306) true).map Grid.toRows)
private def box27686_25_gram653_right : Option (Grid 12) := box27686_25_gram653_rightRows.map Grid.ofRows
private theorem box27686_25_gram653_right_eq : splitChild? row27686Orientation.signs box27686_25_gram653_run0 0 0 3 7 (-21638808480306) true = box27686_25_gram653_right := by decide +kernel

private def box27686_25_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram653_left.bind (run row27686Orientation.signs 32 0x529696a592a3a6939573a6539562635232a0a9409740961061a592a390a3a2735273a6536352605263715371a0315031403132a075a3a2735273a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram654_run0 : Option (Grid 12) := box27686_25_gram654_run0Rows.map Grid.ofRows
private theorem box27686_25_gram654_run0_eq : (box27686_25_gram653_left.bind (run row27686Orientation.signs 32 0x529696a592a3a6939573a6539562635232a0a9409740961061a592a390a3a2735273a6536352605263715371a0315031403132a075a3a2735273a073a371537143717031)) = box27686_25_gram654_run0 := by decide +kernel

private def box27686_25_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram654_run0.bind (run row27686Orientation.signs 2 0x529696a5))).map Grid.toRows)
private def box27686_25_gram654_run32 : Option (Grid 12) := box27686_25_gram654_run32Rows.map Grid.ofRows
private theorem box27686_25_gram654_run32_eq : (box27686_25_gram654_run0.bind (run row27686Orientation.signs 2 0x529696a5)) = box27686_25_gram654_run32 := by decide +kernel

private theorem box27686_25_gram654_run : box27686_25_gram653_left.bind (run row27686Orientation.signs 34 0x529696a592a3a6939573a6539562635232a0a9409740961061a592a390a3a2735273a6536352605263715371a0315031403132a075a3a2735273a073a371537143717031) = box27686_25_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x529696a592a3a6939573a6539562635232a0a9409740961061a592a390a3a2735273a6536352605263715371a0315031403132a075a3a2735273a073a371537143717031 box27686_25_gram654_run0_eq (box27686_25_gram654_run32_eq)

def box27686_25_gram654 : Tree 12 := .close 34 0x529696a592a3a6939573a6539562635232a0a9409740961061a592a390a3a2735273a6536352605263715371a0315031403132a075a3a2735273a073a371537143717031
private theorem box27686_25_gram654_checked : box27686_25_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram653_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram654_run (by decide +kernel)

private def box27686_25_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram653_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a6539562635232a0a94096b896a392a398739573a27352736352862132a0974086b987a396a39873a2738273527381732173a073a37163717031))).map Grid.toRows)
private def box27686_25_gram655_run0 : Option (Grid 12) := box27686_25_gram655_run0Rows.map Grid.ofRows
private theorem box27686_25_gram655_run0_eq : (box27686_25_gram653_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a6539562635232a0a94096b896a392a398739573a27352736352862132a0974086b987a396a39873a2738273527381732173a073a37163717031)) = box27686_25_gram655_run0 := by decide +kernel

private def box27686_25_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram655_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_25_gram655_run32 : Option (Grid 12) := box27686_25_gram655_run32Rows.map Grid.ofRows
private theorem box27686_25_gram655_run32_eq : (box27686_25_gram655_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_25_gram655_run32 := by decide +kernel

private theorem box27686_25_gram655_run : box27686_25_gram653_right.bind (run row27686Orientation.signs 33 0x529696a592a3a693a6539562635232a0a94096b896a392a398739573a27352736352862132a0974086b987a396a39873a2738273527381732173a073a37163717031) = box27686_25_gram655_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a592a3a693a6539562635232a0a94096b896a392a398739573a27352736352862132a0974086b987a396a39873a2738273527381732173a073a37163717031 box27686_25_gram655_run0_eq (box27686_25_gram655_run32_eq)

def box27686_25_gram655 : Tree 12 := .close 33 0x529696a592a3a693a6539562635232a0a94096b896a392a398739573a27352736352862132a0974086b987a396a39873a2738273527381732173a073a37163717031
private theorem box27686_25_gram655_checked : box27686_25_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram653_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram655_run (by decide +kernel)

def box27686_25_gram653 : Tree 12 := .split 27 0xa940961061a5a675a653635260527632973132a090a3a2735273635232a0a94090a3a273527332a0a9409140a27387a175a1a471a031 3 7 (-21638808480306) box27686_25_gram654 box27686_25_gram655
private theorem box27686_25_gram653_checked : box27686_25_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram652_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram653_run box27686_25_gram653_left_eq box27686_25_gram653_right_eq box27686_25_gram654_checked box27686_25_gram655_checked

private def box27686_25_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram652_right.bind (run row27686Orientation.signs 28 0x529696a5a6935273a653954395626352547163715371437196a092a032a0a940a67575a371a390a3a2735273605275a173a1a471a371a031))).map Grid.toRows)
private def box27686_25_gram656_run0 : Option (Grid 12) := box27686_25_gram656_run0Rows.map Grid.ofRows
private theorem box27686_25_gram656_run0_eq : (box27686_25_gram652_right.bind (run row27686Orientation.signs 28 0x529696a5a6935273a653954395626352547163715371437196a092a032a0a940a67575a371a390a3a2735273605275a173a1a471a371a031)) = box27686_25_gram656_run0 := by decide +kernel

private theorem box27686_25_gram656_run : box27686_25_gram652_right.bind (run row27686Orientation.signs 28 0x529696a5a6935273a653954395626352547163715371437196a092a032a0a940a67575a371a390a3a2735273605275a173a1a471a371a031) = box27686_25_gram656_run0 :=
  box27686_25_gram656_run0_eq

def box27686_25_gram656 : Tree 12 := .close 28 0x529696a5a6935273a653954395626352547163715371437196a092a032a0a940a67575a371a390a3a2735273605275a173a1a471a371a031
private theorem box27686_25_gram656_checked : box27686_25_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram656_run (by decide +kernel)

def box27686_25_gram652 : Tree 12 := .split 28 0x32a052739840974090a38493a27384719741503140313270a9409840914087a375a390a380a38493a173a0739143a471a371537143717031 1 10 (151195701646955) box27686_25_gram653 box27686_25_gram656
private theorem box27686_25_gram652_checked : box27686_25_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram652_run box27686_25_gram652_left_eq box27686_25_gram652_right_eq box27686_25_gram653_checked box27686_25_gram656_checked

private def box27686_25_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram651_right.bind (run row27686Orientation.signs 32 0x9265957497539562961061a592a390a3a693a273527363526052637132a09650a9409540961061a5957490a350a3a2735273a65363526052a47154719741a0315031403132a0a94075a352a390a3a2735273a173a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram657_run0 : Option (Grid 12) := box27686_25_gram657_run0Rows.map Grid.ofRows
private theorem box27686_25_gram657_run0_eq : (box27686_25_gram651_right.bind (run row27686Orientation.signs 32 0x9265957497539562961061a592a390a3a693a273527363526052637132a09650a9409540961061a5957490a350a3a2735273a65363526052a47154719741a0315031403132a0a94075a352a390a3a2735273a173a0739143a471a371537143717031)) = box27686_25_gram657_run0 := by decide +kernel

private def box27686_25_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram657_run0.bind (run row27686Orientation.signs 17 0x9265957497539562961061a592a390a3a693a273527363526052637132a09650a940))).map Grid.toRows)
private def box27686_25_gram657_run32 : Option (Grid 12) := box27686_25_gram657_run32Rows.map Grid.ofRows
private theorem box27686_25_gram657_run32_eq : (box27686_25_gram657_run0.bind (run row27686Orientation.signs 17 0x9265957497539562961061a592a390a3a693a273527363526052637132a09650a940)) = box27686_25_gram657_run32 := by decide +kernel

private theorem box27686_25_gram657_run : box27686_25_gram651_right.bind (run row27686Orientation.signs 49 0x9265957497539562961061a592a390a3a693a273527363526052637132a09650a9409540961061a5957490a350a3a2735273a65363526052a47154719741a0315031403132a0a94075a352a390a3a2735273a173a0739143a471a371537143717031) = box27686_25_gram657_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x9265957497539562961061a592a390a3a693a273527363526052637132a09650a9409540961061a5957490a350a3a2735273a65363526052a47154719741a0315031403132a0a94075a352a390a3a2735273a173a0739143a471a371537143717031 box27686_25_gram657_run0_eq (box27686_25_gram657_run32_eq)

def box27686_25_gram657 : Tree 12 := .close 49 0x9265957497539562961061a592a390a3a693a273527363526052637132a09650a9409540961061a5957490a350a3a2735273a65363526052a47154719741a0315031403132a0a94075a352a390a3a2735273a173a0739143a471a371537143717031
private theorem box27686_25_gram657_checked : box27686_25_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram657_run (by decide +kernel)

def box27686_25_gram651 : Tree 12 := .split 22 0x6320321021736052527332a0a940213075a3a273985395435471a031503140313270a073a371537143717031 1 7 (-83839848594067) box27686_25_gram652 box27686_25_gram657
private theorem box27686_25_gram651_checked : box27686_25_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram651_run box27686_25_gram651_left_eq box27686_25_gram651_right_eq box27686_25_gram652_checked box27686_25_gram657_checked

private theorem box27686_25_gram658_run : box27686_25_gram650_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram650_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram650_right

private def box27686_25_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram650_right 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram658_left : Option (Grid 12) := box27686_25_gram658_leftRows.map Grid.ofRows
private theorem box27686_25_gram658_left_eq : splitChild? row27686Orientation.signs box27686_25_gram650_right 0 0 1 7 (-83839848594067) false = box27686_25_gram658_left := by decide +kernel

private def box27686_25_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram650_right 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram658_right : Option (Grid 12) := box27686_25_gram658_rightRows.map Grid.ofRows
private theorem box27686_25_gram658_right_eq : splitChild? row27686Orientation.signs box27686_25_gram650_right 0 0 1 7 (-83839848594067) true = box27686_25_gram658_right := by decide +kernel

private def box27686_25_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram658_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a073985395435471a371537143717031))).map Grid.toRows)
private def box27686_25_gram659_run0 : Option (Grid 12) := box27686_25_gram659_run0Rows.map Grid.ofRows
private theorem box27686_25_gram659_run0_eq : (box27686_25_gram658_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a073985395435471a371537143717031)) = box27686_25_gram659_run0 := by decide +kernel

private theorem box27686_25_gram659_run : box27686_25_gram658_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a073985395435471a371537143717031) = box27686_25_gram659_run0 :=
  box27686_25_gram659_run0_eq

private def box27686_25_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram659_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram659_left : Option (Grid 12) := box27686_25_gram659_leftRows.map Grid.ofRows
private theorem box27686_25_gram659_left_eq : splitChild? row27686Orientation.signs box27686_25_gram659_run0 0 0 1 10 (151801487603032) false = box27686_25_gram659_left := by decide +kernel

private def box27686_25_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram659_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram659_right : Option (Grid 12) := box27686_25_gram659_rightRows.map Grid.ofRows
private theorem box27686_25_gram659_right_eq : splitChild? row27686Orientation.signs box27686_25_gram659_run0 0 0 1 10 (151801487603032) true = box27686_25_gram659_right := by decide +kernel

private def box27686_25_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram659_left.bind (run row27686Orientation.signs 9 0xa9409840847187a380a3849387a175a1a471))).map Grid.toRows)
private def box27686_25_gram660_run0 : Option (Grid 12) := box27686_25_gram660_run0Rows.map Grid.ofRows
private theorem box27686_25_gram660_run0_eq : (box27686_25_gram659_left.bind (run row27686Orientation.signs 9 0xa9409840847187a380a3849387a175a1a471)) = box27686_25_gram660_run0 := by decide +kernel

private theorem box27686_25_gram660_run : box27686_25_gram659_left.bind (run row27686Orientation.signs 9 0xa9409840847187a380a3849387a175a1a471) = box27686_25_gram660_run0 :=
  box27686_25_gram660_run0_eq

private def box27686_25_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram660_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram660_left : Option (Grid 12) := box27686_25_gram660_leftRows.map Grid.ofRows
private theorem box27686_25_gram660_left_eq : splitChild? row27686Orientation.signs box27686_25_gram660_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram660_left := by decide +kernel

private def box27686_25_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram660_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram660_right : Option (Grid 12) := box27686_25_gram660_rightRows.map Grid.ofRows
private theorem box27686_25_gram660_right_eq : splitChild? row27686Orientation.signs box27686_25_gram660_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram660_right := by decide +kernel

private def box27686_25_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram660_left.bind (run row27686Orientation.signs 32 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a6536352605287a132a0a94090a39873a27352738173503132a0a940974090a3a2735371a05140313270a940984097a387a375a38493a073807350739143a371537143717031))).map Grid.toRows)
private def box27686_25_gram661_run0 : Option (Grid 12) := box27686_25_gram661_run0Rows.map Grid.ofRows
private theorem box27686_25_gram661_run0_eq : (box27686_25_gram660_left.bind (run row27686Orientation.signs 32 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a6536352605287a132a0a94090a39873a27352738173503132a0a940974090a3a2735371a05140313270a940984097a387a375a38493a073807350739143a371537143717031)) = box27686_25_gram661_run0 := by decide +kernel

private def box27686_25_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram661_run0.bind (run row27686Orientation.signs 32 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a65363526052))).map Grid.toRows)
private def box27686_25_gram661_run32 : Option (Grid 12) := box27686_25_gram661_run32Rows.map Grid.ofRows
private theorem box27686_25_gram661_run32_eq : (box27686_25_gram661_run0.bind (run row27686Orientation.signs 32 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a65363526052)) = box27686_25_gram661_run32 := by decide +kernel

private def box27686_25_gram661_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram661_run32.bind (run row27686Orientation.signs 30 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052))).map Grid.toRows)
private def box27686_25_gram661_run64 : Option (Grid 12) := box27686_25_gram661_run64Rows.map Grid.ofRows
private theorem box27686_25_gram661_run64_eq : (box27686_25_gram661_run32.bind (run row27686Orientation.signs 30 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052)) = box27686_25_gram661_run64 := by decide +kernel

private theorem box27686_25_gram661_run : box27686_25_gram660_left.bind (run row27686Orientation.signs 94 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a6536352605287a132a0a94090a39873a27352738173503132a0a940974090a3a2735371a05140313270a940984097a387a375a38493a073807350739143a371537143717031) = box27686_25_gram661_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a6536352605287a132a0a94090a39873a27352738173503132a0a940974090a3a2735371a05140313270a940984097a387a375a38493a073807350739143a371537143717031 box27686_25_gram661_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a65363526052 box27686_25_gram661_run32_eq (box27686_25_gram661_run64_eq))

private def box27686_25_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram661_run64 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram661_left : Option (Grid 12) := box27686_25_gram661_leftRows.map Grid.ofRows
private theorem box27686_25_gram661_left_eq : splitChild? row27686Orientation.signs box27686_25_gram661_run64 0 0 1 7 (-89510335018366) false = box27686_25_gram661_left := by decide +kernel

private def box27686_25_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram661_run64 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram661_right : Option (Grid 12) := box27686_25_gram661_rightRows.map Grid.ofRows
private theorem box27686_25_gram661_right_eq : splitChild? row27686Orientation.signs box27686_25_gram661_run64 0 0 1 7 (-89510335018366) true = box27686_25_gram661_right := by decide +kernel

private def box27686_25_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram661_left.bind (run row27686Orientation.signs 31 0x219696a561a5a695a965926592a3a69395732173956263525371a621962192a03270a940974075a390a352732173a0739143a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram662_run0 : Option (Grid 12) := box27686_25_gram662_run0Rows.map Grid.ofRows
private theorem box27686_25_gram662_run0_eq : (box27686_25_gram661_left.bind (run row27686Orientation.signs 31 0x219696a561a5a695a965926592a3a69395732173956263525371a621962192a03270a940974075a390a352732173a0739143a471a3716371537143717031)) = box27686_25_gram662_run0 := by decide +kernel

private theorem box27686_25_gram662_run : box27686_25_gram661_left.bind (run row27686Orientation.signs 31 0x219696a561a5a695a965926592a3a69395732173956263525371a621962192a03270a940974075a390a352732173a0739143a471a3716371537143717031) = box27686_25_gram662_run0 :=
  box27686_25_gram662_run0_eq

def box27686_25_gram662 : Tree 12 := .close 31 0x219696a561a5a695a965926592a3a69395732173956263525371a621962192a03270a940974075a390a352732173a0739143a471a3716371537143717031
private theorem box27686_25_gram662_checked : box27686_25_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram661_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram662_run (by decide +kernel)

private def box27686_25_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram661_right.bind (run row27686Orientation.signs 32 0x9265957496a375a392a3a693a2735273a95397539562635254715371962192a032a0a9409140961096b861a5a67575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram663_run0 : Option (Grid 12) := box27686_25_gram663_run0Rows.map Grid.ofRows
private theorem box27686_25_gram663_run0_eq : (box27686_25_gram661_right.bind (run row27686Orientation.signs 32 0x9265957496a375a392a3a693a2735273a95397539562635254715371962192a032a0a9409140961096b861a5a67575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031)) = box27686_25_gram663_run0 := by decide +kernel

private def box27686_25_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram663_run0.bind (run row27686Orientation.signs 7 0x9265957496a375a392a3a693a273))).map Grid.toRows)
private def box27686_25_gram663_run32 : Option (Grid 12) := box27686_25_gram663_run32Rows.map Grid.ofRows
private theorem box27686_25_gram663_run32_eq : (box27686_25_gram663_run0.bind (run row27686Orientation.signs 7 0x9265957496a375a392a3a693a273)) = box27686_25_gram663_run32 := by decide +kernel

private theorem box27686_25_gram663_run : box27686_25_gram661_right.bind (run row27686Orientation.signs 39 0x9265957496a375a392a3a693a2735273a95397539562635254715371962192a032a0a9409140961096b861a5a67575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031) = box27686_25_gram663_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x9265957496a375a392a3a693a2735273a95397539562635254715371962192a032a0a9409140961096b861a5a67575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031 box27686_25_gram663_run0_eq (box27686_25_gram663_run32_eq)

def box27686_25_gram663 : Tree 12 := .close 39 0x9265957496a375a392a3a693a2735273a95397539562635254715371962192a032a0a9409140961096b861a5a67575a390a3a27352732173a073a6539143635275a1a471a3716371537143717031
private theorem box27686_25_gram663_checked : box27686_25_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram661_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram663_run (by decide +kernel)

def box27686_25_gram661 : Tree 12 := .split 94 0x86b996b88621961086b996b861a582732173a653961086b996b8635260527632862132a0961086b996b861a590a3a273827352732173a65363526052862132a0a94086b996b8961086b961a590a3a2738273527381732173a6536352605287a1862132a0a940961061a590a3a2738273527381732173a6536352605287a132a0a94090a39873a27352738173503132a0a940974090a3a2735371a05140313270a940984097a387a375a38493a073807350739143a371537143717031 1 7 (-89510335018366) box27686_25_gram662 box27686_25_gram663
private theorem box27686_25_gram661_checked : box27686_25_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram660_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram661_run box27686_25_gram661_left_eq box27686_25_gram661_right_eq box27686_25_gram662_checked box27686_25_gram663_checked

private def box27686_25_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram660_right.bind (run row27686Orientation.signs 12 0x605240313270a94097a375a35273a0735371437170313270))).map Grid.toRows)
private def box27686_25_gram664_run0 : Option (Grid 12) := box27686_25_gram664_run0Rows.map Grid.ofRows
private theorem box27686_25_gram664_run0_eq : (box27686_25_gram660_right.bind (run row27686Orientation.signs 12 0x605240313270a94097a375a35273a0735371437170313270)) = box27686_25_gram664_run0 := by decide +kernel

private theorem box27686_25_gram664_run : box27686_25_gram660_right.bind (run row27686Orientation.signs 12 0x605240313270a94097a375a35273a0735371437170313270) = box27686_25_gram664_run0 :=
  box27686_25_gram664_run0_eq

private def box27686_25_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram664_run0 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram664_left : Option (Grid 12) := box27686_25_gram664_leftRows.map Grid.ofRows
private theorem box27686_25_gram664_left_eq : splitChild? row27686Orientation.signs box27686_25_gram664_run0 0 0 1 7 (-89510335018366) false = box27686_25_gram664_left := by decide +kernel

private def box27686_25_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram664_run0 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram664_right : Option (Grid 12) := box27686_25_gram664_rightRows.map Grid.ofRows
private theorem box27686_25_gram664_right_eq : splitChild? row27686Orientation.signs box27686_25_gram664_run0 0 0 1 7 (-89510335018366) true = box27686_25_gram664_right := by decide +kernel

private def box27686_25_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram664_left.bind (run row27686Orientation.signs 32 0x926592a3967395739753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a3a2732173a073a65391436352a371537143717031))).map Grid.toRows)
private def box27686_25_gram665_run0 : Option (Grid 12) := box27686_25_gram665_run0Rows.map Grid.ofRows
private theorem box27686_25_gram665_run0_eq : (box27686_25_gram664_left.bind (run row27686Orientation.signs 32 0x926592a3967395739753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a3a2732173a073a65391436352a371537143717031)) = box27686_25_gram665_run0 := by decide +kernel

private def box27686_25_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram665_run0.bind (run row27686Orientation.signs 7 0x926592a396739573975395626352))).map Grid.toRows)
private def box27686_25_gram665_run32 : Option (Grid 12) := box27686_25_gram665_run32Rows.map Grid.ofRows
private theorem box27686_25_gram665_run32_eq : (box27686_25_gram665_run0.bind (run row27686Orientation.signs 7 0x926592a396739573975395626352)) = box27686_25_gram665_run32 := by decide +kernel

private theorem box27686_25_gram665_run : box27686_25_gram664_left.bind (run row27686Orientation.signs 39 0x926592a3967395739753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a3a2732173a073a65391436352a371537143717031) = box27686_25_gram665_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x926592a3967395739753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a3a2732173a073a65391436352a371537143717031 box27686_25_gram665_run0_eq (box27686_25_gram665_run32_eq)

def box27686_25_gram665 : Tree 12 := .close 39 0x926592a3967395739753956263527632967153717621632192a0a9409740914061a592a390a3a2735273217376534031a6213270a94061a575a3a2732173a073a65391436352a371537143717031
private theorem box27686_25_gram665_checked : box27686_25_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram665_run (by decide +kernel)

private def box27686_25_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram664_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a2735273a65395436352547153713270a9409540961061a575a390a35273a0735073a6539143635275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram666_run0 : Option (Grid 12) := box27686_25_gram666_run0Rows.map Grid.ofRows
private theorem box27686_25_gram666_run0_eq : (box27686_25_gram664_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a2735273a65395436352547153713270a9409540961061a575a390a35273a0735073a6539143635275a1a4715471a3716371537143717031)) = box27686_25_gram666_run0 := by decide +kernel

private def box27686_25_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram666_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_25_gram666_run32 : Option (Grid 12) := box27686_25_gram666_run32Rows.map Grid.ofRows
private theorem box27686_25_gram666_run32_eq : (box27686_25_gram666_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_25_gram666_run32 := by decide +kernel

private theorem box27686_25_gram666_run : box27686_25_gram664_right.bind (run row27686Orientation.signs 33 0x529696a5a67592a3a693a2735273a65395436352547153713270a9409540961061a575a390a35273a0735073a6539143635275a1a4715471a3716371537143717031) = box27686_25_gram666_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a5a67592a3a693a2735273a65395436352547153713270a9409540961061a575a390a35273a0735073a6539143635275a1a4715471a3716371537143717031 box27686_25_gram666_run0_eq (box27686_25_gram666_run32_eq)

def box27686_25_gram666 : Tree 12 := .close 33 0x529696a5a67592a3a693a2735273a65395436352547153713270a9409540961061a575a390a35273a0735073a6539143635275a1a4715471a3716371537143717031
private theorem box27686_25_gram666_checked : box27686_25_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram666_run (by decide +kernel)

def box27686_25_gram664 : Tree 12 := .split 12 0x605240313270a94097a375a35273a0735371437170313270 1 7 (-89510335018366) box27686_25_gram665 box27686_25_gram666
private theorem box27686_25_gram664_checked : box27686_25_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram660_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram664_run box27686_25_gram664_left_eq box27686_25_gram664_right_eq box27686_25_gram665_checked box27686_25_gram666_checked

def box27686_25_gram660 : Tree 12 := .split 9 0xa9409840847187a380a3849387a175a1a471 3 7 (-9832174715745) box27686_25_gram661 box27686_25_gram664
private theorem box27686_25_gram660_checked : box27686_25_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram659_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram660_run box27686_25_gram660_left_eq box27686_25_gram660_right_eq box27686_25_gram661_checked box27686_25_gram664_checked

private def box27686_25_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram659_right.bind (run row27686Orientation.signs 32 0x5296957497539562965296a092a09540a67592a390a350a3a273527395626052537192a032a0a94075a390a3a273527354715371a341a03132a0a940a27375a1a471a371a031))).map Grid.toRows)
private def box27686_25_gram667_run0 : Option (Grid 12) := box27686_25_gram667_run0Rows.map Grid.ofRows
private theorem box27686_25_gram667_run0_eq : (box27686_25_gram659_right.bind (run row27686Orientation.signs 32 0x5296957497539562965296a092a09540a67592a390a350a3a273527395626052537192a032a0a94075a390a3a273527354715371a341a03132a0a940a27375a1a471a371a031)) = box27686_25_gram667_run0 := by decide +kernel

private def box27686_25_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram667_run0.bind (run row27686Orientation.signs 3 0x529695749753))).map Grid.toRows)
private def box27686_25_gram667_run32 : Option (Grid 12) := box27686_25_gram667_run32Rows.map Grid.ofRows
private theorem box27686_25_gram667_run32_eq : (box27686_25_gram667_run0.bind (run row27686Orientation.signs 3 0x529695749753)) = box27686_25_gram667_run32 := by decide +kernel

private theorem box27686_25_gram667_run : box27686_25_gram659_right.bind (run row27686Orientation.signs 35 0x5296957497539562965296a092a09540a67592a390a350a3a273527395626052537192a032a0a94075a390a3a273527354715371a341a03132a0a940a27375a1a471a371a031) = box27686_25_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x5296957497539562965296a092a09540a67592a390a350a3a273527395626052537192a032a0a94075a390a3a273527354715371a341a03132a0a940a27375a1a471a371a031 box27686_25_gram667_run0_eq (box27686_25_gram667_run32_eq)

def box27686_25_gram667 : Tree 12 := .close 35 0x5296957497539562965296a092a09540a67592a390a350a3a273527395626052537192a032a0a94075a390a3a273527354715371a341a03132a0a940a27375a1a471a371a031
private theorem box27686_25_gram667_checked : box27686_25_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram667_run (by decide +kernel)

def box27686_25_gram659 : Tree 12 := .split 14 0x632060525273503140313270a073985395435471a371537143717031 1 10 (151801487603032) box27686_25_gram660 box27686_25_gram667
private theorem box27686_25_gram659_checked : box27686_25_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram659_run box27686_25_gram659_left_eq box27686_25_gram659_right_eq box27686_25_gram660_checked box27686_25_gram667_checked

private def box27686_25_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram658_right.bind (run row27686Orientation.signs 32 0xa27376328471637163526052763232a0a94090a38493a27352738173635232a0a9409840632090a380a38493a2735273a47184715471a031503140313270a94087a375a3a173a0738073607287a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram668_run0 : Option (Grid 12) := box27686_25_gram668_run0Rows.map Grid.ofRows
private theorem box27686_25_gram668_run0_eq : (box27686_25_gram658_right.bind (run row27686Orientation.signs 32 0xa27376328471637163526052763232a0a94090a38493a27352738173635232a0a9409840632090a380a38493a2735273a47184715471a031503140313270a94087a375a3a173a0738073607287a1a471a371537143717031)) = box27686_25_gram668_run0 := by decide +kernel

private def box27686_25_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram668_run0.bind (run row27686Orientation.signs 12 0xa27376328471637163526052763232a0a94090a38493a273))).map Grid.toRows)
private def box27686_25_gram668_run32 : Option (Grid 12) := box27686_25_gram668_run32Rows.map Grid.ofRows
private theorem box27686_25_gram668_run32_eq : (box27686_25_gram668_run0.bind (run row27686Orientation.signs 12 0xa27376328471637163526052763232a0a94090a38493a273)) = box27686_25_gram668_run32 := by decide +kernel

private theorem box27686_25_gram668_run : box27686_25_gram658_right.bind (run row27686Orientation.signs 44 0xa27376328471637163526052763232a0a94090a38493a27352738173635232a0a9409840632090a380a38493a2735273a47184715471a031503140313270a94087a375a3a173a0738073607287a1a471a371537143717031) = box27686_25_gram668_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa27376328471637163526052763232a0a94090a38493a27352738173635232a0a9409840632090a380a38493a2735273a47184715471a031503140313270a94087a375a3a173a0738073607287a1a471a371537143717031 box27686_25_gram668_run0_eq (box27686_25_gram668_run32_eq)

private def box27686_25_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram668_run32 0 0 1 10 (150303328171946) false).map Grid.toRows)
private def box27686_25_gram668_left : Option (Grid 12) := box27686_25_gram668_leftRows.map Grid.ofRows
private theorem box27686_25_gram668_left_eq : splitChild? row27686Orientation.signs box27686_25_gram668_run32 0 0 1 10 (150303328171946) false = box27686_25_gram668_left := by decide +kernel

private def box27686_25_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram668_run32 0 0 1 10 (150303328171946) true).map Grid.toRows)
private def box27686_25_gram668_right : Option (Grid 12) := box27686_25_gram668_rightRows.map Grid.ofRows
private theorem box27686_25_gram668_right_eq : splitChild? row27686Orientation.signs box27686_25_gram668_run32 0 0 1 10 (150303328171946) true = box27686_25_gram668_right := by decide +kernel

private def box27686_25_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram668_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940984096a392a390a38493a2735273817321735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a471a031))).map Grid.toRows)
private def box27686_25_gram669_run0 : Option (Grid 12) := box27686_25_gram669_run0Rows.map Grid.ofRows
private theorem box27686_25_gram669_run0_eq : (box27686_25_gram668_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940984096a392a390a38493a2735273817321735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a471a031)) = box27686_25_gram669_run0 := by decide +kernel

private def box27686_25_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram669_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940))).map Grid.toRows)
private def box27686_25_gram669_run32 : Option (Grid 12) := box27686_25_gram669_run32Rows.map Grid.ofRows
private theorem box27686_25_gram669_run32_eq : (box27686_25_gram669_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940)) = box27686_25_gram669_run32 := by decide +kernel

private def box27686_25_gram669_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram669_run32.bind (run row27686Orientation.signs 16 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6))).map Grid.toRows)
private def box27686_25_gram669_run64 : Option (Grid 12) := box27686_25_gram669_run64Rows.map Grid.ofRows
private theorem box27686_25_gram669_run64_eq : (box27686_25_gram669_run32.bind (run row27686Orientation.signs 16 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6)) = box27686_25_gram669_run64 := by decide +kernel

private theorem box27686_25_gram669_run : box27686_25_gram668_left.bind (run row27686Orientation.signs 80 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940984096a392a390a38493a2735273817321735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a471a031) = box27686_25_gram669_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940984096a392a390a38493a2735273817321735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a471a031 box27686_25_gram669_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940 box27686_25_gram669_run32_eq (box27686_25_gram669_run64_eq))

def box27686_25_gram669 : Tree 12 := .close 80 0x9265957497539562965296b898b692a3527332a0a9409840954086b996b898b6849386b998b69562965286b992a390a3a273956296528471862192a032a0a94098409540213061a596a392a390a38493a27382738073a6539562635232a0a940984096a392a390a38493a2735273817321735073a653635287a184715471705196a092a032a0a9409840a67590a380a3527381738073507387a175a1a471a031
private theorem box27686_25_gram669_checked : box27686_25_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram669_run (by decide +kernel)

private def box27686_25_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram668_right.bind (run row27686Orientation.signs 29 0x917491545493917397539562965254715371437196a092a0a9409540a675957497a375a371a390a350a3a273527375a154a173a1a471a371a031))).map Grid.toRows)
private def box27686_25_gram670_run0 : Option (Grid 12) := box27686_25_gram670_run0Rows.map Grid.ofRows
private theorem box27686_25_gram670_run0_eq : (box27686_25_gram668_right.bind (run row27686Orientation.signs 29 0x917491545493917397539562965254715371437196a092a0a9409540a675957497a375a371a390a350a3a273527375a154a173a1a471a371a031)) = box27686_25_gram670_run0 := by decide +kernel

private theorem box27686_25_gram670_run : box27686_25_gram668_right.bind (run row27686Orientation.signs 29 0x917491545493917397539562965254715371437196a092a0a9409540a675957497a375a371a390a350a3a273527375a154a173a1a471a371a031) = box27686_25_gram670_run0 :=
  box27686_25_gram670_run0_eq

def box27686_25_gram670 : Tree 12 := .close 29 0x917491545493917397539562965254715371437196a092a0a9409540a675957497a375a371a390a350a3a273527375a154a173a1a471a371a031
private theorem box27686_25_gram670_checked : box27686_25_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram670_run (by decide +kernel)

def box27686_25_gram668 : Tree 12 := .split 44 0xa27376328471637163526052763232a0a94090a38493a27352738173635232a0a9409840632090a380a38493a2735273a47184715471a031503140313270a94087a375a3a173a0738073607287a1a471a371537143717031 1 10 (150303328171946) box27686_25_gram669 box27686_25_gram670
private theorem box27686_25_gram668_checked : box27686_25_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram668_run box27686_25_gram668_left_eq box27686_25_gram668_right_eq box27686_25_gram669_checked box27686_25_gram670_checked

def box27686_25_gram658 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram659 box27686_25_gram668
private theorem box27686_25_gram658_checked : box27686_25_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram658_run box27686_25_gram658_left_eq box27686_25_gram658_right_eq box27686_25_gram659_checked box27686_25_gram668_checked

def box27686_25_gram650 : Tree 12 := .split 3 0x75a1a471a931 3 7 (-15735491598025) box27686_25_gram651 box27686_25_gram658
theorem box27686_25_gram650_checked : box27686_25_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram602_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram650_run box27686_25_gram650_left_eq box27686_25_gram650_right_eq box27686_25_gram651_checked box27686_25_gram658_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
