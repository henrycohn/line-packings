module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_1_gram64_run : box27679_1_gram63_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram63_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram63_left

private def box27679_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram63_left 0 0 1 7 (-80025566347091) false).map Grid.toRows)
private def box27679_1_gram64_left : Option (Grid 12) := box27679_1_gram64_leftRows.map Grid.ofRows
private theorem box27679_1_gram64_left_eq : splitChild? row27679Orientation.signs box27679_1_gram63_left 0 0 1 7 (-80025566347091) false = box27679_1_gram64_left := by decide +kernel

private def box27679_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram63_left 0 0 1 7 (-80025566347091) true).map Grid.toRows)
private def box27679_1_gram64_right : Option (Grid 12) := box27679_1_gram64_rightRows.map Grid.ofRows
private theorem box27679_1_gram64_right_eq : splitChild? row27679Orientation.signs box27679_1_gram63_left 0 0 1 7 (-80025566347091) true = box27679_1_gram64_right := by decide +kernel

private theorem box27679_1_gram65_run : box27679_1_gram64_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram64_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram64_left

private def box27679_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram64_left 0 0 3 4 (143394730295796) false).map Grid.toRows)
private def box27679_1_gram65_left : Option (Grid 12) := box27679_1_gram65_leftRows.map Grid.ofRows
private theorem box27679_1_gram65_left_eq : splitChild? row27679Orientation.signs box27679_1_gram64_left 0 0 3 4 (143394730295796) false = box27679_1_gram65_left := by decide +kernel

private def box27679_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram64_left 0 0 3 4 (143394730295796) true).map Grid.toRows)
private def box27679_1_gram65_right : Option (Grid 12) := box27679_1_gram65_rightRows.map Grid.ofRows
private theorem box27679_1_gram65_right_eq : splitChild? row27679Orientation.signs box27679_1_gram64_left 0 0 3 4 (143394730295796) true = box27679_1_gram65_right := by decide +kernel

private def box27679_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram65_left.bind (run row27679Orientation.signs 2 0x54314031))).map Grid.toRows)
private def box27679_1_gram66_run0 : Option (Grid 12) := box27679_1_gram66_run0Rows.map Grid.ofRows
private theorem box27679_1_gram66_run0_eq : (box27679_1_gram65_left.bind (run row27679Orientation.signs 2 0x54314031)) = box27679_1_gram66_run0 := by decide +kernel

private theorem box27679_1_gram66_run : box27679_1_gram65_left.bind (run row27679Orientation.signs 2 0x54314031) = box27679_1_gram66_run0 :=
  box27679_1_gram66_run0_eq

private def box27679_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram66_run0 0 0 1 7 (-90916371700000) false).map Grid.toRows)
private def box27679_1_gram66_left : Option (Grid 12) := box27679_1_gram66_leftRows.map Grid.ofRows
private theorem box27679_1_gram66_left_eq : splitChild? row27679Orientation.signs box27679_1_gram66_run0 0 0 1 7 (-90916371700000) false = box27679_1_gram66_left := by decide +kernel

private def box27679_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram66_run0 0 0 1 7 (-90916371700000) true).map Grid.toRows)
private def box27679_1_gram66_right : Option (Grid 12) := box27679_1_gram66_rightRows.map Grid.ofRows
private theorem box27679_1_gram66_right_eq : splitChild? row27679Orientation.signs box27679_1_gram66_run0 0 0 1 7 (-90916371700000) true = box27679_1_gram66_right := by decide +kernel

private def box27679_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram66_left.bind (run row27679Orientation.signs 15 0x217332102173974032107031984021738073547182719741754173417041))).map Grid.toRows)
private def box27679_1_gram67_run0 : Option (Grid 12) := box27679_1_gram67_run0Rows.map Grid.ofRows
private theorem box27679_1_gram67_run0_eq : (box27679_1_gram66_left.bind (run row27679Orientation.signs 15 0x217332102173974032107031984021738073547182719741754173417041)) = box27679_1_gram67_run0 := by decide +kernel

private theorem box27679_1_gram67_run : box27679_1_gram66_left.bind (run row27679Orientation.signs 15 0x217332102173974032107031984021738073547182719741754173417041) = box27679_1_gram67_run0 :=
  box27679_1_gram67_run0_eq

private def box27679_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram67_run0 0 0 3 4 (133206059519699) false).map Grid.toRows)
private def box27679_1_gram67_left : Option (Grid 12) := box27679_1_gram67_leftRows.map Grid.ofRows
private theorem box27679_1_gram67_left_eq : splitChild? row27679Orientation.signs box27679_1_gram67_run0 0 0 3 4 (133206059519699) false = box27679_1_gram67_left := by decide +kernel

private def box27679_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram67_run0 0 0 3 4 (133206059519699) true).map Grid.toRows)
private def box27679_1_gram67_right : Option (Grid 12) := box27679_1_gram67_rightRows.map Grid.ofRows
private theorem box27679_1_gram67_right_eq : splitChild? row27679Orientation.signs box27679_1_gram67_run0 0 0 3 4 (133206059519699) true = box27679_1_gram67_right := by decide +kernel

private def box27679_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram67_left.bind (run row27679Orientation.signs 32 0x71a5a174a45354818471a49085baa897a397a097a387a087b5848193984385438471547197417031a8212180851085a7a89781939873827380737563984391439043804332717541734170415041543140313210))).map Grid.toRows)
private def box27679_1_gram68_run0 : Option (Grid 12) := box27679_1_gram68_run0Rows.map Grid.ofRows
private theorem box27679_1_gram68_run0_eq : (box27679_1_gram67_left.bind (run row27679Orientation.signs 32 0x71a5a174a45354818471a49085baa897a397a097a387a087b5848193984385438471547197417031a8212180851085a7a89781939873827380737563984391439043804332717541734170415041543140313210)) = box27679_1_gram68_run0 := by decide +kernel

private def box27679_1_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram68_run0.bind (run row27679Orientation.signs 10 0x71a5a174a45354818471a49085baa897a397a097))).map Grid.toRows)
private def box27679_1_gram68_run32 : Option (Grid 12) := box27679_1_gram68_run32Rows.map Grid.ofRows
private theorem box27679_1_gram68_run32_eq : (box27679_1_gram68_run0.bind (run row27679Orientation.signs 10 0x71a5a174a45354818471a49085baa897a397a097)) = box27679_1_gram68_run32 := by decide +kernel

private theorem box27679_1_gram68_run : box27679_1_gram67_left.bind (run row27679Orientation.signs 42 0x71a5a174a45354818471a49085baa897a397a097a387a087b5848193984385438471547197417031a8212180851085a7a89781939873827380737563984391439043804332717541734170415041543140313210) = box27679_1_gram68_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x71a5a174a45354818471a49085baa897a397a097a387a087b5848193984385438471547197417031a8212180851085a7a89781939873827380737563984391439043804332717541734170415041543140313210 box27679_1_gram68_run0_eq (box27679_1_gram68_run32_eq)

def box27679_1_gram68 : Tree 12 := .close 42 0x71a5a174a45354818471a49085baa897a397a097a387a087b5848193984385438471547197417031a8212180851085a7a89781939873827380737563984391439043804332717541734170415041543140313210
private theorem box27679_1_gram68_checked : box27679_1_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram67_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram68_run (by decide +kernel)

private def box27679_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram67_right.bind (run row27679Orientation.signs 32 0x7063765363a260a275a15371a051a341a387a287a187a087a17575a3a653a453a871a471a851854185baa387a187a13284715041a821a3976097a3878193987382732173b54376325471974132709740a897b38475637653984391439043734170414031))).map Grid.toRows)
private def box27679_1_gram69_run0 : Option (Grid 12) := box27679_1_gram69_run0Rows.map Grid.ofRows
private theorem box27679_1_gram69_run0_eq : (box27679_1_gram67_right.bind (run row27679Orientation.signs 32 0x7063765363a260a275a15371a051a341a387a287a187a087a17575a3a653a453a871a471a851854185baa387a187a13284715041a821a3976097a3878193987382732173b54376325471974132709740a897b38475637653984391439043734170414031)) = box27679_1_gram69_run0 := by decide +kernel

private def box27679_1_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram69_run0.bind (run row27679Orientation.signs 18 0x7063765363a260a275a15371a051a341a387a287a187a087a17575a3a653a453a871a471))).map Grid.toRows)
private def box27679_1_gram69_run32 : Option (Grid 12) := box27679_1_gram69_run32Rows.map Grid.ofRows
private theorem box27679_1_gram69_run32_eq : (box27679_1_gram69_run0.bind (run row27679Orientation.signs 18 0x7063765363a260a275a15371a051a341a387a287a187a087a17575a3a653a453a871a471)) = box27679_1_gram69_run32 := by decide +kernel

private theorem box27679_1_gram69_run : box27679_1_gram67_right.bind (run row27679Orientation.signs 50 0x7063765363a260a275a15371a051a341a387a287a187a087a17575a3a653a453a871a471a851854185baa387a187a13284715041a821a3976097a3878193987382732173b54376325471974132709740a897b38475637653984391439043734170414031) = box27679_1_gram69_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x7063765363a260a275a15371a051a341a387a287a187a087a17575a3a653a453a871a471a851854185baa387a187a13284715041a821a3976097a3878193987382732173b54376325471974132709740a897b38475637653984391439043734170414031 box27679_1_gram69_run0_eq (box27679_1_gram69_run32_eq)

def box27679_1_gram69 : Tree 12 := .close 50 0x7063765363a260a275a15371a051a341a387a287a187a087a17575a3a653a453a871a471a851854185baa387a187a13284715041a821a3976097a3878193987382732173b54376325471974132709740a897b38475637653984391439043734170414031
private theorem box27679_1_gram69_checked : box27679_1_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram67_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram69_run (by decide +kernel)

def box27679_1_gram67 : Tree 12 := .split 15 0x217332102173974032107031984021738073547182719741754173417041 3 4 (133206059519699) box27679_1_gram68 box27679_1_gram69
private theorem box27679_1_gram67_checked : box27679_1_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram66_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram67_run box27679_1_gram67_left_eq box27679_1_gram67_right_eq box27679_1_gram68_checked box27679_1_gram69_checked

private def box27679_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram66_right.bind (run row27679Orientation.signs 5 0x70319840807373417041))).map Grid.toRows)
private def box27679_1_gram70_run0 : Option (Grid 12) := box27679_1_gram70_run0Rows.map Grid.ofRows
private theorem box27679_1_gram70_run0_eq : (box27679_1_gram66_right.bind (run row27679Orientation.signs 5 0x70319840807373417041)) = box27679_1_gram70_run0 := by decide +kernel

private theorem box27679_1_gram70_run : box27679_1_gram66_right.bind (run row27679Orientation.signs 5 0x70319840807373417041) = box27679_1_gram70_run0 :=
  box27679_1_gram70_run0_eq

private def box27679_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram70_run0 0 0 3 4 (133206059519699) false).map Grid.toRows)
private def box27679_1_gram70_left : Option (Grid 12) := box27679_1_gram70_leftRows.map Grid.ofRows
private theorem box27679_1_gram70_left_eq : splitChild? row27679Orientation.signs box27679_1_gram70_run0 0 0 3 4 (133206059519699) false = box27679_1_gram70_left := by decide +kernel

private def box27679_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram70_run0 0 0 3 4 (133206059519699) true).map Grid.toRows)
private def box27679_1_gram70_right : Option (Grid 12) := box27679_1_gram70_rightRows.map Grid.ofRows
private theorem box27679_1_gram70_right_eq : splitChild? row27679Orientation.signs box27679_1_gram70_run0 0 0 3 4 (133206059519699) true = box27679_1_gram70_right := by decide +kernel

private def box27679_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram70_left.bind (run row27679Orientation.signs 32 0xa187a175819375839853984385435481957185ba75baa8b7b781b5718471b18481939843b543b781847154719741b1938193b783756398439143754173415431))).map Grid.toRows)
private def box27679_1_gram71_run0 : Option (Grid 12) := box27679_1_gram71_run0Rows.map Grid.ofRows
private theorem box27679_1_gram71_run0_eq : (box27679_1_gram70_left.bind (run row27679Orientation.signs 32 0xa187a175819375839853984385435481957185ba75baa8b7b781b5718471b18481939843b543b781847154719741b1938193b783756398439143754173415431)) = box27679_1_gram71_run0 := by decide +kernel

private theorem box27679_1_gram71_run : box27679_1_gram70_left.bind (run row27679Orientation.signs 32 0xa187a175819375839853984385435481957185ba75baa8b7b781b5718471b18481939843b543b781847154719741b1938193b783756398439143754173415431) = box27679_1_gram71_run0 :=
  box27679_1_gram71_run0_eq

def box27679_1_gram71 : Tree 12 := .close 32 0xa187a175819375839853984385435481957185ba75baa8b7b781b5718471b18481939843b543b781847154719741b1938193b783756398439143754173415431
private theorem box27679_1_gram71_checked : box27679_1_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram70_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram71_run (by decide +kernel)

private def box27679_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram70_right.bind (run row27679Orientation.signs 32 0x71a6a176a17561757583a653a671857185a7a187a376a175617575a3a863a65375ba86b9a387b796b68386738671b57186b9a8978697a3976197b18481939873b6737563b5437632b78184715471974132709840b384b193b783817380737563765398439143734170414031))).map Grid.toRows)
private def box27679_1_gram72_run0 : Option (Grid 12) := box27679_1_gram72_run0Rows.map Grid.ofRows
private theorem box27679_1_gram72_run0_eq : (box27679_1_gram70_right.bind (run row27679Orientation.signs 32 0x71a6a176a17561757583a653a671857185a7a187a376a175617575a3a863a65375ba86b9a387b796b68386738671b57186b9a8978697a3976197b18481939873b6737563b5437632b78184715471974132709840b384b193b783817380737563765398439143734170414031)) = box27679_1_gram72_run0 := by decide +kernel

private def box27679_1_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram72_run0.bind (run row27679Orientation.signs 22 0x71a6a176a17561757583a653a671857185a7a187a376a175617575a3a863a65375ba86b9a387b796b6838673))).map Grid.toRows)
private def box27679_1_gram72_run32 : Option (Grid 12) := box27679_1_gram72_run32Rows.map Grid.ofRows
private theorem box27679_1_gram72_run32_eq : (box27679_1_gram72_run0.bind (run row27679Orientation.signs 22 0x71a6a176a17561757583a653a671857185a7a187a376a175617575a3a863a65375ba86b9a387b796b6838673)) = box27679_1_gram72_run32 := by decide +kernel

private theorem box27679_1_gram72_run : box27679_1_gram70_right.bind (run row27679Orientation.signs 54 0x71a6a176a17561757583a653a671857185a7a187a376a175617575a3a863a65375ba86b9a387b796b68386738671b57186b9a8978697a3976197b18481939873b6737563b5437632b78184715471974132709840b384b193b783817380737563765398439143734170414031) = box27679_1_gram72_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x71a6a176a17561757583a653a671857185a7a187a376a175617575a3a863a65375ba86b9a387b796b68386738671b57186b9a8978697a3976197b18481939873b6737563b5437632b78184715471974132709840b384b193b783817380737563765398439143734170414031 box27679_1_gram72_run0_eq (box27679_1_gram72_run32_eq)

def box27679_1_gram72 : Tree 12 := .close 54 0x71a6a176a17561757583a653a671857185a7a187a376a175617575a3a863a65375ba86b9a387b796b68386738671b57186b9a8978697a3976197b18481939873b6737563b5437632b78184715471974132709840b384b193b783817380737563765398439143734170414031
private theorem box27679_1_gram72_checked : box27679_1_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram70_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram72_run (by decide +kernel)

def box27679_1_gram70 : Tree 12 := .split 5 0x70319840807373417041 3 4 (133206059519699) box27679_1_gram71 box27679_1_gram72
private theorem box27679_1_gram70_checked : box27679_1_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram66_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram70_run box27679_1_gram70_left_eq box27679_1_gram70_right_eq box27679_1_gram71_checked box27679_1_gram72_checked

def box27679_1_gram66 : Tree 12 := .split 2 0x54314031 1 7 (-90916371700000) box27679_1_gram67 box27679_1_gram70
private theorem box27679_1_gram66_checked : box27679_1_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram65_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram66_run box27679_1_gram66_left_eq box27679_1_gram66_right_eq box27679_1_gram67_checked box27679_1_gram70_checked

private def box27679_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram65_right.bind (run row27679Orientation.signs 3 0x703173414031))).map Grid.toRows)
private def box27679_1_gram73_run0 : Option (Grid 12) := box27679_1_gram73_run0Rows.map Grid.ofRows
private theorem box27679_1_gram73_run0_eq : (box27679_1_gram65_right.bind (run row27679Orientation.signs 3 0x703173414031)) = box27679_1_gram73_run0 := by decide +kernel

private theorem box27679_1_gram73_run : box27679_1_gram65_right.bind (run row27679Orientation.signs 3 0x703173414031) = box27679_1_gram73_run0 :=
  box27679_1_gram73_run0_eq

private def box27679_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram73_run0 0 0 1 7 (-90916371700000) false).map Grid.toRows)
private def box27679_1_gram73_left : Option (Grid 12) := box27679_1_gram73_leftRows.map Grid.ofRows
private theorem box27679_1_gram73_left_eq : splitChild? row27679Orientation.signs box27679_1_gram73_run0 0 0 1 7 (-90916371700000) false = box27679_1_gram73_left := by decide +kernel

private def box27679_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram73_run0 0 0 1 7 (-90916371700000) true).map Grid.toRows)
private def box27679_1_gram73_right : Option (Grid 12) := box27679_1_gram73_rightRows.map Grid.ofRows
private theorem box27679_1_gram73_right_eq : splitChild? row27679Orientation.signs box27679_1_gram73_run0 0 0 1 7 (-90916371700000) true = box27679_1_gram73_right := by decide +kernel

private def box27679_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram73_left.bind (run row27679Orientation.signs 4 0x3270765382717041))).map Grid.toRows)
private def box27679_1_gram74_run0 : Option (Grid 12) := box27679_1_gram74_run0Rows.map Grid.ofRows
private theorem box27679_1_gram74_run0_eq : (box27679_1_gram73_left.bind (run row27679Orientation.signs 4 0x3270765382717041)) = box27679_1_gram74_run0 := by decide +kernel

private theorem box27679_1_gram74_run : box27679_1_gram73_left.bind (run row27679Orientation.signs 4 0x3270765382717041) = box27679_1_gram74_run0 :=
  box27679_1_gram74_run0_eq

private def box27679_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram74_run0 0 0 3 4 (153583401071893) false).map Grid.toRows)
private def box27679_1_gram74_left : Option (Grid 12) := box27679_1_gram74_leftRows.map Grid.ofRows
private theorem box27679_1_gram74_left_eq : splitChild? row27679Orientation.signs box27679_1_gram74_run0 0 0 3 4 (153583401071893) false = box27679_1_gram74_left := by decide +kernel

private def box27679_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram74_run0 0 0 3 4 (153583401071893) true).map Grid.toRows)
private def box27679_1_gram74_right : Option (Grid 12) := box27679_1_gram74_rightRows.map Grid.ofRows
private theorem box27679_1_gram74_right_eq : splitChild? row27679Orientation.signs box27679_1_gram74_run0 0 0 3 4 (153583401071893) true = box27679_1_gram74_right := by decide +kernel

private def box27679_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram74_left.bind (run row27679Orientation.signs 32 0x71a6a176a175617575a3a653a651a387a187a132a821a3976197a3878193987382732173756376329741a821327098409740914082732173807391439043734170414031))).map Grid.toRows)
private def box27679_1_gram75_run0 : Option (Grid 12) := box27679_1_gram75_run0Rows.map Grid.ofRows
private theorem box27679_1_gram75_run0_eq : (box27679_1_gram74_left.bind (run row27679Orientation.signs 32 0x71a6a176a175617575a3a653a651a387a187a132a821a3976197a3878193987382732173756376329741a821327098409740914082732173807391439043734170414031)) = box27679_1_gram75_run0 := by decide +kernel

private def box27679_1_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram75_run0.bind (run row27679Orientation.signs 2 0x71a6a176))).map Grid.toRows)
private def box27679_1_gram75_run32 : Option (Grid 12) := box27679_1_gram75_run32Rows.map Grid.ofRows
private theorem box27679_1_gram75_run32_eq : (box27679_1_gram75_run0.bind (run row27679Orientation.signs 2 0x71a6a176)) = box27679_1_gram75_run32 := by decide +kernel

private theorem box27679_1_gram75_run : box27679_1_gram74_left.bind (run row27679Orientation.signs 34 0x71a6a176a175617575a3a653a651a387a187a132a821a3976197a3878193987382732173756376329741a821327098409740914082732173807391439043734170414031) = box27679_1_gram75_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x71a6a176a175617575a3a653a651a387a187a132a821a3976197a3878193987382732173756376329741a821327098409740914082732173807391439043734170414031 box27679_1_gram75_run0_eq (box27679_1_gram75_run32_eq)

def box27679_1_gram75 : Tree 12 := .close 34 0x71a6a176a175617575a3a653a651a387a187a132a821a3976197a3878193987382732173756376329741a821327098409740914082732173807391439043734170414031
private theorem box27679_1_gram75_checked : box27679_1_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram75_run (by decide +kernel)

private def box27679_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram74_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471a861a65181a7a187a175617575a3a132a821a321a387a132a821a387a165a673a1328671a897a3976197a3878273217375638672763297413270984097409140807391439043734170414031))).map Grid.toRows)
private def box27679_1_gram76_run0 : Option (Grid 12) := box27679_1_gram76_run0Rows.map Grid.ofRows
private theorem box27679_1_gram76_run0_eq : (box27679_1_gram74_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471a861a65181a7a187a175617575a3a132a821a321a387a132a821a387a165a673a1328671a897a3976197a3878273217375638672763297413270984097409140807391439043734170414031)) = box27679_1_gram76_run0 := by decide +kernel

private def box27679_1_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram76_run0.bind (run row27679Orientation.signs 9 0xa8b4a871a471a861a65181a7a187a1756175))).map Grid.toRows)
private def box27679_1_gram76_run32 : Option (Grid 12) := box27679_1_gram76_run32Rows.map Grid.ofRows
private theorem box27679_1_gram76_run32_eq : (box27679_1_gram76_run0.bind (run row27679Orientation.signs 9 0xa8b4a871a471a861a65181a7a187a1756175)) = box27679_1_gram76_run32 := by decide +kernel

private theorem box27679_1_gram76_run : box27679_1_gram74_right.bind (run row27679Orientation.signs 41 0xa8b4a871a471a861a65181a7a187a175617575a3a132a821a321a387a132a821a387a165a673a1328671a897a3976197a3878273217375638672763297413270984097409140807391439043734170414031) = box27679_1_gram76_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa8b4a871a471a861a65181a7a187a175617575a3a132a821a321a387a132a821a387a165a673a1328671a897a3976197a3878273217375638672763297413270984097409140807391439043734170414031 box27679_1_gram76_run0_eq (box27679_1_gram76_run32_eq)

def box27679_1_gram76 : Tree 12 := .close 41 0xa8b4a871a471a861a65181a7a187a175617575a3a132a821a321a387a132a821a387a165a673a1328671a897a3976197a3878273217375638672763297413270984097409140807391439043734170414031
private theorem box27679_1_gram76_checked : box27679_1_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram74_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram76_run (by decide +kernel)

def box27679_1_gram74 : Tree 12 := .split 4 0x3270765382717041 3 4 (153583401071893) box27679_1_gram75 box27679_1_gram76
private theorem box27679_1_gram74_checked : box27679_1_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram73_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram74_run box27679_1_gram74_left_eq box27679_1_gram74_right_eq box27679_1_gram75_checked box27679_1_gram76_checked

private def box27679_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram73_right.bind (run row27679Orientation.signs 3 0x327073417041))).map Grid.toRows)
private def box27679_1_gram77_run0 : Option (Grid 12) := box27679_1_gram77_run0Rows.map Grid.ofRows
private theorem box27679_1_gram77_run0_eq : (box27679_1_gram73_right.bind (run row27679Orientation.signs 3 0x327073417041)) = box27679_1_gram77_run0 := by decide +kernel

private theorem box27679_1_gram77_run : box27679_1_gram73_right.bind (run row27679Orientation.signs 3 0x327073417041) = box27679_1_gram77_run0 :=
  box27679_1_gram77_run0_eq

private def box27679_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram77_run0 0 0 3 4 (153583401071893) false).map Grid.toRows)
private def box27679_1_gram77_left : Option (Grid 12) := box27679_1_gram77_leftRows.map Grid.ofRows
private theorem box27679_1_gram77_left_eq : splitChild? row27679Orientation.signs box27679_1_gram77_run0 0 0 3 4 (153583401071893) false = box27679_1_gram77_left := by decide +kernel

private def box27679_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram77_run0 0 0 3 4 (153583401071893) true).map Grid.toRows)
private def box27679_1_gram77_right : Option (Grid 12) := box27679_1_gram77_rightRows.map Grid.ofRows
private theorem box27679_1_gram77_right_eq : splitChild? row27679Orientation.signs box27679_1_gram77_run0 0 0 3 4 (153583401071893) true = box27679_1_gram77_right := by decide +kernel

private def box27679_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram77_left.bind (run row27679Orientation.signs 31 0xa176a175617575a3a65375a1a651a387a187a165a673a132a821a3976197a387a17582732173756376329741a82132708273817321739143734170414031))).map Grid.toRows)
private def box27679_1_gram78_run0 : Option (Grid 12) := box27679_1_gram78_run0Rows.map Grid.ofRows
private theorem box27679_1_gram78_run0_eq : (box27679_1_gram77_left.bind (run row27679Orientation.signs 31 0xa176a175617575a3a65375a1a651a387a187a165a673a132a821a3976197a387a17582732173756376329741a82132708273817321739143734170414031)) = box27679_1_gram78_run0 := by decide +kernel

private theorem box27679_1_gram78_run : box27679_1_gram77_left.bind (run row27679Orientation.signs 31 0xa176a175617575a3a65375a1a651a387a187a165a673a132a821a3976197a387a17582732173756376329741a82132708273817321739143734170414031) = box27679_1_gram78_run0 :=
  box27679_1_gram78_run0_eq

def box27679_1_gram78 : Tree 12 := .close 31 0xa176a175617575a3a65375a1a651a387a187a165a673a132a821a3976197a387a17582732173756376329741a82132708273817321739143734170414031
private theorem box27679_1_gram78_checked : box27679_1_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram77_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram78_run (by decide +kernel)

private def box27679_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram77_right.bind (run row27679Orientation.signs 30 0xa176a175617575a3a653a1325341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031))).map Grid.toRows)
private def box27679_1_gram79_run0 : Option (Grid 12) := box27679_1_gram79_run0Rows.map Grid.ofRows
private theorem box27679_1_gram79_run0_eq : (box27679_1_gram77_right.bind (run row27679Orientation.signs 30 0xa176a175617575a3a653a1325341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031)) = box27679_1_gram79_run0 := by decide +kernel

private theorem box27679_1_gram79_run : box27679_1_gram77_right.bind (run row27679Orientation.signs 30 0xa176a175617575a3a653a1325341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031) = box27679_1_gram79_run0 :=
  box27679_1_gram79_run0_eq

def box27679_1_gram79 : Tree 12 := .close 30 0xa176a175617575a3a653a1325341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031
private theorem box27679_1_gram79_checked : box27679_1_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram77_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram79_run (by decide +kernel)

def box27679_1_gram77 : Tree 12 := .split 3 0x327073417041 3 4 (153583401071893) box27679_1_gram78 box27679_1_gram79
private theorem box27679_1_gram77_checked : box27679_1_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram73_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram77_run box27679_1_gram77_left_eq box27679_1_gram77_right_eq box27679_1_gram78_checked box27679_1_gram79_checked

def box27679_1_gram73 : Tree 12 := .split 3 0x703173414031 1 7 (-90916371700000) box27679_1_gram74 box27679_1_gram77
private theorem box27679_1_gram73_checked : box27679_1_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram65_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram73_run box27679_1_gram73_left_eq box27679_1_gram73_right_eq box27679_1_gram74_checked box27679_1_gram77_checked

def box27679_1_gram65 : Tree 12 := .split 0 0x0 3 4 (143394730295796) box27679_1_gram66 box27679_1_gram73
private theorem box27679_1_gram65_checked : box27679_1_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram65_run box27679_1_gram65_left_eq box27679_1_gram65_right_eq box27679_1_gram66_checked box27679_1_gram73_checked

private theorem box27679_1_gram80_run : box27679_1_gram64_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram64_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram64_right

private def box27679_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram64_right 0 0 3 4 (143394730295796) false).map Grid.toRows)
private def box27679_1_gram80_left : Option (Grid 12) := box27679_1_gram80_leftRows.map Grid.ofRows
private theorem box27679_1_gram80_left_eq : splitChild? row27679Orientation.signs box27679_1_gram64_right 0 0 3 4 (143394730295796) false = box27679_1_gram80_left := by decide +kernel

private def box27679_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram64_right 0 0 3 4 (143394730295796) true).map Grid.toRows)
private def box27679_1_gram80_right : Option (Grid 12) := box27679_1_gram80_rightRows.map Grid.ofRows
private theorem box27679_1_gram80_right_eq : splitChild? row27679Orientation.signs box27679_1_gram64_right 0 0 3 4 (143394730295796) true = box27679_1_gram80_right := by decide +kernel

private def box27679_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram80_left.bind (run row27679Orientation.signs 2 0x80434031))).map Grid.toRows)
private def box27679_1_gram81_run0 : Option (Grid 12) := box27679_1_gram81_run0Rows.map Grid.ofRows
private theorem box27679_1_gram81_run0_eq : (box27679_1_gram80_left.bind (run row27679Orientation.signs 2 0x80434031)) = box27679_1_gram81_run0 := by decide +kernel

private theorem box27679_1_gram81_run : box27679_1_gram80_left.bind (run row27679Orientation.signs 2 0x80434031) = box27679_1_gram81_run0 :=
  box27679_1_gram81_run0_eq

private def box27679_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram81_run0 0 0 1 7 (-69134760994183) false).map Grid.toRows)
private def box27679_1_gram81_left : Option (Grid 12) := box27679_1_gram81_leftRows.map Grid.ofRows
private theorem box27679_1_gram81_left_eq : splitChild? row27679Orientation.signs box27679_1_gram81_run0 0 0 1 7 (-69134760994183) false = box27679_1_gram81_left := by decide +kernel

private def box27679_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram81_run0 0 0 1 7 (-69134760994183) true).map Grid.toRows)
private def box27679_1_gram81_right : Option (Grid 12) := box27679_1_gram81_rightRows.map Grid.ofRows
private theorem box27679_1_gram81_right_eq : splitChild? row27679Orientation.signs box27679_1_gram81_run0 0 0 1 7 (-69134760994183) true = box27679_1_gram81_right := by decide +kernel

private def box27679_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram81_left.bind (run row27679Orientation.signs 7 0x3270703198408073827173417041))).map Grid.toRows)
private def box27679_1_gram82_run0 : Option (Grid 12) := box27679_1_gram82_run0Rows.map Grid.ofRows
private theorem box27679_1_gram82_run0_eq : (box27679_1_gram81_left.bind (run row27679Orientation.signs 7 0x3270703198408073827173417041)) = box27679_1_gram82_run0 := by decide +kernel

private theorem box27679_1_gram82_run : box27679_1_gram81_left.bind (run row27679Orientation.signs 7 0x3270703198408073827173417041) = box27679_1_gram82_run0 :=
  box27679_1_gram82_run0_eq

private def box27679_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram82_run0 0 0 3 4 (133206059519699) false).map Grid.toRows)
private def box27679_1_gram82_left : Option (Grid 12) := box27679_1_gram82_leftRows.map Grid.ofRows
private theorem box27679_1_gram82_left_eq : splitChild? row27679Orientation.signs box27679_1_gram82_run0 0 0 3 4 (133206059519699) false = box27679_1_gram82_left := by decide +kernel

private def box27679_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram82_run0 0 0 3 4 (133206059519699) true).map Grid.toRows)
private def box27679_1_gram82_right : Option (Grid 12) := box27679_1_gram82_rightRows.map Grid.ofRows
private theorem box27679_1_gram82_right_eq : splitChild? row27679Orientation.signs box27679_1_gram82_run0 0 0 3 4 (133206059519699) true = box27679_1_gram82_right := by decide +kernel

private def box27679_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram82_left.bind (run row27679Orientation.signs 32 0x32103297219792a673859265538495835273a653854375815481a97195718471218085ba75baa387a187b5848273854380435481a871327085baa1b8a8b781939843b543a182b78184715471974185412180b184b1938193827321738073756398439143804375417341704154314031))).map Grid.toRows)
private def box27679_1_gram83_run0 : Option (Grid 12) := box27679_1_gram83_run0Rows.map Grid.ofRows
private theorem box27679_1_gram83_run0_eq : (box27679_1_gram82_left.bind (run row27679Orientation.signs 32 0x32103297219792a673859265538495835273a653854375815481a97195718471218085ba75baa387a187b5848273854380435481a871327085baa1b8a8b781939843b543a182b78184715471974185412180b184b1938193827321738073756398439143804375417341704154314031)) = box27679_1_gram83_run0 := by decide +kernel

private def box27679_1_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram83_run0.bind (run row27679Orientation.signs 24 0x32103297219792a673859265538495835273a653854375815481a97195718471218085ba75baa387a187b58482738543))).map Grid.toRows)
private def box27679_1_gram83_run32 : Option (Grid 12) := box27679_1_gram83_run32Rows.map Grid.ofRows
private theorem box27679_1_gram83_run32_eq : (box27679_1_gram83_run0.bind (run row27679Orientation.signs 24 0x32103297219792a673859265538495835273a653854375815481a97195718471218085ba75baa387a187b58482738543)) = box27679_1_gram83_run32 := by decide +kernel

private theorem box27679_1_gram83_run : box27679_1_gram82_left.bind (run row27679Orientation.signs 56 0x32103297219792a673859265538495835273a653854375815481a97195718471218085ba75baa387a187b5848273854380435481a871327085baa1b8a8b781939843b543a182b78184715471974185412180b184b1938193827321738073756398439143804375417341704154314031) = box27679_1_gram83_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x32103297219792a673859265538495835273a653854375815481a97195718471218085ba75baa387a187b5848273854380435481a871327085baa1b8a8b781939843b543a182b78184715471974185412180b184b1938193827321738073756398439143804375417341704154314031 box27679_1_gram83_run0_eq (box27679_1_gram83_run32_eq)

def box27679_1_gram83 : Tree 12 := .close 56 0x32103297219792a673859265538495835273a653854375815481a97195718471218085ba75baa387a187b5848273854380435481a871327085baa1b8a8b781939843b543a182b78184715471974185412180b184b1938193827321738073756398439143804375417341704154314031
private theorem box27679_1_gram83_checked : box27679_1_gram83.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram82_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram83_run (by decide +kernel)

private def box27679_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram82_right.bind (run row27679Orientation.signs 32 0x71a5a17575a3a187a376a863a65386b9a387b6838673867186b9a897a3976197b673756386727632b781974132709840b193b7838173807376539843914390438043734170414031))).map Grid.toRows)
private def box27679_1_gram84_run0 : Option (Grid 12) := box27679_1_gram84_run0Rows.map Grid.ofRows
private theorem box27679_1_gram84_run0_eq : (box27679_1_gram82_right.bind (run row27679Orientation.signs 32 0x71a5a17575a3a187a376a863a65386b9a387b6838673867186b9a897a3976197b673756386727632b781974132709840b193b7838173807376539843914390438043734170414031)) = box27679_1_gram84_run0 := by decide +kernel

private def box27679_1_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram84_run0.bind (run row27679Orientation.signs 4 0x71a5a17575a3a187))).map Grid.toRows)
private def box27679_1_gram84_run32 : Option (Grid 12) := box27679_1_gram84_run32Rows.map Grid.ofRows
private theorem box27679_1_gram84_run32_eq : (box27679_1_gram84_run0.bind (run row27679Orientation.signs 4 0x71a5a17575a3a187)) = box27679_1_gram84_run32 := by decide +kernel

private theorem box27679_1_gram84_run : box27679_1_gram82_right.bind (run row27679Orientation.signs 36 0x71a5a17575a3a187a376a863a65386b9a387b6838673867186b9a897a3976197b673756386727632b781974132709840b193b7838173807376539843914390438043734170414031) = box27679_1_gram84_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x71a5a17575a3a187a376a863a65386b9a387b6838673867186b9a897a3976197b673756386727632b781974132709840b193b7838173807376539843914390438043734170414031 box27679_1_gram84_run0_eq (box27679_1_gram84_run32_eq)

def box27679_1_gram84 : Tree 12 := .close 36 0x71a5a17575a3a187a376a863a65386b9a387b6838673867186b9a897a3976197b673756386727632b781974132709840b193b7838173807376539843914390438043734170414031
private theorem box27679_1_gram84_checked : box27679_1_gram84.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram82_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram84_run (by decide +kernel)

def box27679_1_gram82 : Tree 12 := .split 7 0x3270703198408073827173417041 3 4 (133206059519699) box27679_1_gram83 box27679_1_gram84
private theorem box27679_1_gram82_checked : box27679_1_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram81_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram82_run box27679_1_gram82_left_eq box27679_1_gram82_right_eq box27679_1_gram83_checked box27679_1_gram84_checked

private def box27679_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram81_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_1_gram85_run0 : Option (Grid 12) := box27679_1_gram85_run0Rows.map Grid.ofRows
private theorem box27679_1_gram85_run0_eq : (box27679_1_gram81_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_1_gram85_run0 := by decide +kernel

private theorem box27679_1_gram85_run : box27679_1_gram81_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_1_gram85_run0 :=
  box27679_1_gram85_run0_eq

private def box27679_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram85_run0 0 0 3 4 (133206059519699) false).map Grid.toRows)
private def box27679_1_gram85_left : Option (Grid 12) := box27679_1_gram85_leftRows.map Grid.ofRows
private theorem box27679_1_gram85_left_eq : splitChild? row27679Orientation.signs box27679_1_gram85_run0 0 0 3 4 (133206059519699) false = box27679_1_gram85_left := by decide +kernel

private def box27679_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram85_run0 0 0 3 4 (133206059519699) true).map Grid.toRows)
private def box27679_1_gram85_right : Option (Grid 12) := box27679_1_gram85_rightRows.map Grid.ofRows
private theorem box27679_1_gram85_right_eq : splitChild? row27679Orientation.signs box27679_1_gram85_run0 0 0 3 4 (133206059519699) true = box27679_1_gram85_right := by decide +kernel

private def box27679_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram85_left.bind (run row27679Orientation.signs 32 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387b287a18786727632b781927032707620a897a397b184819382739843b54360435471974170313270984060946493b19375639143904380437341704164314031))).map Grid.toRows)
private def box27679_1_gram86_run0 : Option (Grid 12) := box27679_1_gram86_run0Rows.map Grid.ofRows
private theorem box27679_1_gram86_run0_eq : (box27679_1_gram85_left.bind (run row27679Orientation.signs 32 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387b287a18786727632b781927032707620a897a397b184819382739843b54360435471974170313270984060946493b19375639143904380437341704164314031)) = box27679_1_gram86_run0 := by decide +kernel

private def box27679_1_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram86_run0.bind (run row27679Orientation.signs 32 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387))).map Grid.toRows)
private def box27679_1_gram86_run32 : Option (Grid 12) := box27679_1_gram86_run32Rows.map Grid.ofRows
private theorem box27679_1_gram86_run32_eq : (box27679_1_gram86_run0.bind (run row27679Orientation.signs 32 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387)) = box27679_1_gram86_run32 := by decide +kernel

private def box27679_1_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram86_run32.bind (run row27679Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box27679_1_gram86_run64 : Option (Grid 12) := box27679_1_gram86_run64Rows.map Grid.ofRows
private theorem box27679_1_gram86_run64_eq : (box27679_1_gram86_run32.bind (run row27679Orientation.signs 1 0x21b8)) = box27679_1_gram86_run64 := by decide +kernel

private theorem box27679_1_gram86_run : box27679_1_gram85_left.bind (run row27679Orientation.signs 65 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387b287a18786727632b781927032707620a897a397b184819382739843b54360435471974170313270984060946493b19375639143904380437341704164314031) = box27679_1_gram86_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387b287a18786727632b781927032707620a897a397b184819382739843b54360435471974170313270984060946493b19375639143904380437341704164314031 box27679_1_gram86_run0_eq (run_from_eq row27679Orientation.signs 32 1 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387 box27679_1_gram86_run32_eq (box27679_1_gram86_run64_eq))

def box27679_1_gram86 : Tree 12 := .close 65 0x21b882a7b296a2969276b175a673a653765376327581b281a971a37182718261213085ba86b9a387a18732a6a175617575a3a65375a1a871b671b571a8b76197a387b287a18786727632b781927032707620a897a397b184819382739843b54360435471974170313270984060946493b19375639143904380437341704164314031
private theorem box27679_1_gram86_checked : box27679_1_gram86.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram85_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram86_run (by decide +kernel)

private def box27679_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram85_right.bind (run row27679Orientation.signs 23 0xa176a175617575a37563a6535341a387a8325471a3976197a3878273756376329741327076539143734170414031))).map Grid.toRows)
private def box27679_1_gram87_run0 : Option (Grid 12) := box27679_1_gram87_run0Rows.map Grid.ofRows
private theorem box27679_1_gram87_run0_eq : (box27679_1_gram85_right.bind (run row27679Orientation.signs 23 0xa176a175617575a37563a6535341a387a8325471a3976197a3878273756376329741327076539143734170414031)) = box27679_1_gram87_run0 := by decide +kernel

private theorem box27679_1_gram87_run : box27679_1_gram85_right.bind (run row27679Orientation.signs 23 0xa176a175617575a37563a6535341a387a8325471a3976197a3878273756376329741327076539143734170414031) = box27679_1_gram87_run0 :=
  box27679_1_gram87_run0_eq

def box27679_1_gram87 : Tree 12 := .close 23 0xa176a175617575a37563a6535341a387a8325471a3976197a3878273756376329741327076539143734170414031
private theorem box27679_1_gram87_checked : box27679_1_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram85_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram87_run (by decide +kernel)

def box27679_1_gram85 : Tree 12 := .split 2 0x70317341 3 4 (133206059519699) box27679_1_gram86 box27679_1_gram87
private theorem box27679_1_gram85_checked : box27679_1_gram85.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram81_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram85_run box27679_1_gram85_left_eq box27679_1_gram85_right_eq box27679_1_gram86_checked box27679_1_gram87_checked

def box27679_1_gram81 : Tree 12 := .split 2 0x80434031 1 7 (-69134760994183) box27679_1_gram82 box27679_1_gram85
private theorem box27679_1_gram81_checked : box27679_1_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram80_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram81_run box27679_1_gram81_left_eq box27679_1_gram81_right_eq box27679_1_gram82_checked box27679_1_gram85_checked

private def box27679_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram80_right.bind (run row27679Orientation.signs 9 0xb19370319140b384b0839143804373414031))).map Grid.toRows)
private def box27679_1_gram88_run0 : Option (Grid 12) := box27679_1_gram88_run0Rows.map Grid.ofRows
private theorem box27679_1_gram88_run0_eq : (box27679_1_gram80_right.bind (run row27679Orientation.signs 9 0xb19370319140b384b0839143804373414031)) = box27679_1_gram88_run0 := by decide +kernel

private theorem box27679_1_gram88_run : box27679_1_gram80_right.bind (run row27679Orientation.signs 9 0xb19370319140b384b0839143804373414031) = box27679_1_gram88_run0 :=
  box27679_1_gram88_run0_eq

private def box27679_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram88_run0 0 0 1 7 (-69134760994183) false).map Grid.toRows)
private def box27679_1_gram88_left : Option (Grid 12) := box27679_1_gram88_leftRows.map Grid.ofRows
private theorem box27679_1_gram88_left_eq : splitChild? row27679Orientation.signs box27679_1_gram88_run0 0 0 1 7 (-69134760994183) false = box27679_1_gram88_left := by decide +kernel

private def box27679_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram88_run0 0 0 1 7 (-69134760994183) true).map Grid.toRows)
private def box27679_1_gram88_right : Option (Grid 12) := box27679_1_gram88_rightRows.map Grid.ofRows
private theorem box27679_1_gram88_right_eq : splitChild? row27679Orientation.signs box27679_1_gram88_run0 0 0 1 7 (-69134760994183) true = box27679_1_gram88_right := by decide +kernel

private def box27679_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram88_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27679_1_gram89_run0 : Option (Grid 12) := box27679_1_gram89_run0Rows.map Grid.ofRows
private theorem box27679_1_gram89_run0_eq : (box27679_1_gram88_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_1_gram89_run0 := by decide +kernel

private theorem box27679_1_gram89_run : box27679_1_gram88_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_1_gram89_run0 :=
  box27679_1_gram89_run0_eq

private def box27679_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram89_run0 0 0 3 4 (153583401071893) false).map Grid.toRows)
private def box27679_1_gram89_left : Option (Grid 12) := box27679_1_gram89_leftRows.map Grid.ofRows
private theorem box27679_1_gram89_left_eq : splitChild? row27679Orientation.signs box27679_1_gram89_run0 0 0 3 4 (153583401071893) false = box27679_1_gram89_left := by decide +kernel

private def box27679_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram89_run0 0 0 3 4 (153583401071893) true).map Grid.toRows)
private def box27679_1_gram89_right : Option (Grid 12) := box27679_1_gram89_rightRows.map Grid.ofRows
private theorem box27679_1_gram89_right_eq : splitChild? row27679Orientation.signs box27679_1_gram89_run0 0 0 3 4 (153583401071893) true = box27679_1_gram89_right := by decide +kernel

private def box27679_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram89_left.bind (run row27679Orientation.signs 31 0xa273a263a653a352a371a3415341a387a187a165a673a1325471a821a3976197a387a1758273217375635263763297413270a8b481739143734170414031))).map Grid.toRows)
private def box27679_1_gram90_run0 : Option (Grid 12) := box27679_1_gram90_run0Rows.map Grid.ofRows
private theorem box27679_1_gram90_run0_eq : (box27679_1_gram89_left.bind (run row27679Orientation.signs 31 0xa273a263a653a352a371a3415341a387a187a165a673a1325471a821a3976197a387a1758273217375635263763297413270a8b481739143734170414031)) = box27679_1_gram90_run0 := by decide +kernel

private theorem box27679_1_gram90_run : box27679_1_gram89_left.bind (run row27679Orientation.signs 31 0xa273a263a653a352a371a3415341a387a187a165a673a1325471a821a3976197a387a1758273217375635263763297413270a8b481739143734170414031) = box27679_1_gram90_run0 :=
  box27679_1_gram90_run0_eq

def box27679_1_gram90 : Tree 12 := .close 31 0xa273a263a653a352a371a3415341a387a187a165a673a1325471a821a3976197a387a1758273217375635263763297413270a8b481739143734170414031
private theorem box27679_1_gram90_checked : box27679_1_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram89_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram90_run (by decide +kernel)

private def box27679_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram89_right.bind (run row27679Orientation.signs 29 0xa67575a3a6737563a6535341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031))).map Grid.toRows)
private def box27679_1_gram91_run0 : Option (Grid 12) := box27679_1_gram91_run0Rows.map Grid.ofRows
private theorem box27679_1_gram91_run0_eq : (box27679_1_gram89_right.bind (run row27679Orientation.signs 29 0xa67575a3a6737563a6535341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031)) = box27679_1_gram91_run0 := by decide +kernel

private theorem box27679_1_gram91_run : box27679_1_gram89_right.bind (run row27679Orientation.signs 29 0xa67575a3a6737563a6535341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031) = box27679_1_gram91_run0 :=
  box27679_1_gram91_run0_eq

def box27679_1_gram91 : Tree 12 := .close 29 0xa67575a3a6737563a6535341a321a387a165a673a1325471a821a3976197a387a175827321737563763297413270914091439043734170414031
private theorem box27679_1_gram91_checked : box27679_1_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram89_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram91_run (by decide +kernel)

def box27679_1_gram89 : Tree 12 := .split 1 0x8271 3 4 (153583401071893) box27679_1_gram90 box27679_1_gram91
private theorem box27679_1_gram89_checked : box27679_1_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram88_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram89_run box27679_1_gram89_left_eq box27679_1_gram89_right_eq box27679_1_gram90_checked box27679_1_gram91_checked

private def box27679_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram88_right.bind (run row27679Orientation.signs 19 0x53415471756353415471756353415471a8b775637632b7813270b740b0847653974173417041))).map Grid.toRows)
private def box27679_1_gram92_run0 : Option (Grid 12) := box27679_1_gram92_run0Rows.map Grid.ofRows
private theorem box27679_1_gram92_run0_eq : (box27679_1_gram88_right.bind (run row27679Orientation.signs 19 0x53415471756353415471756353415471a8b775637632b7813270b740b0847653974173417041)) = box27679_1_gram92_run0 := by decide +kernel

private theorem box27679_1_gram92_run : box27679_1_gram88_right.bind (run row27679Orientation.signs 19 0x53415471756353415471756353415471a8b775637632b7813270b740b0847653974173417041) = box27679_1_gram92_run0 :=
  box27679_1_gram92_run0_eq

private def box27679_1_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram92_run0 0 0 3 4 (153583401071893) false).map Grid.toRows)
private def box27679_1_gram92_left : Option (Grid 12) := box27679_1_gram92_leftRows.map Grid.ofRows
private theorem box27679_1_gram92_left_eq : splitChild? row27679Orientation.signs box27679_1_gram92_run0 0 0 3 4 (153583401071893) false = box27679_1_gram92_left := by decide +kernel

private def box27679_1_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram92_run0 0 0 3 4 (153583401071893) true).map Grid.toRows)
private def box27679_1_gram92_right : Option (Grid 12) := box27679_1_gram92_rightRows.map Grid.ofRows
private theorem box27679_1_gram92_right_eq : splitChild? row27679Orientation.signs box27679_1_gram92_run0 0 0 3 4 (153583401071893) true = box27679_1_gram92_right := by decide +kernel

private def box27679_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram92_left.bind (run row27679Orientation.signs 14 0x53a7a376a365a6737563a653763253413270a397a387734170414031))).map Grid.toRows)
private def box27679_1_gram93_run0 : Option (Grid 12) := box27679_1_gram93_run0Rows.map Grid.ofRows
private theorem box27679_1_gram93_run0_eq : (box27679_1_gram92_left.bind (run row27679Orientation.signs 14 0x53a7a376a365a6737563a653763253413270a397a387734170414031)) = box27679_1_gram93_run0 := by decide +kernel

private theorem box27679_1_gram93_run : box27679_1_gram92_left.bind (run row27679Orientation.signs 14 0x53a7a376a365a6737563a653763253413270a397a387734170414031) = box27679_1_gram93_run0 :=
  box27679_1_gram93_run0_eq

def box27679_1_gram93 : Tree 12 := .close 14 0x53a7a376a365a6737563a653763253413270a397a387734170414031
private theorem box27679_1_gram93_checked : box27679_1_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram92_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram93_run (by decide +kernel)

private def box27679_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram92_right.bind (run row27679Orientation.signs 19 0x73a5a365a673756353a25341a39752637632547197413270a387756391437632734170414031))).map Grid.toRows)
private def box27679_1_gram94_run0 : Option (Grid 12) := box27679_1_gram94_run0Rows.map Grid.ofRows
private theorem box27679_1_gram94_run0_eq : (box27679_1_gram92_right.bind (run row27679Orientation.signs 19 0x73a5a365a673756353a25341a39752637632547197413270a387756391437632734170414031)) = box27679_1_gram94_run0 := by decide +kernel

private theorem box27679_1_gram94_run : box27679_1_gram92_right.bind (run row27679Orientation.signs 19 0x73a5a365a673756353a25341a39752637632547197413270a387756391437632734170414031) = box27679_1_gram94_run0 :=
  box27679_1_gram94_run0_eq

def box27679_1_gram94 : Tree 12 := .close 19 0x73a5a365a673756353a25341a39752637632547197413270a387756391437632734170414031
private theorem box27679_1_gram94_checked : box27679_1_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram92_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram94_run (by decide +kernel)

def box27679_1_gram92 : Tree 12 := .split 19 0x53415471756353415471756353415471a8b775637632b7813270b740b0847653974173417041 3 4 (153583401071893) box27679_1_gram93 box27679_1_gram94
private theorem box27679_1_gram92_checked : box27679_1_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram88_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram92_run box27679_1_gram92_left_eq box27679_1_gram92_right_eq box27679_1_gram93_checked box27679_1_gram94_checked

def box27679_1_gram88 : Tree 12 := .split 9 0xb19370319140b384b0839143804373414031 1 7 (-69134760994183) box27679_1_gram89 box27679_1_gram92
private theorem box27679_1_gram88_checked : box27679_1_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram80_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram88_run box27679_1_gram88_left_eq box27679_1_gram88_right_eq box27679_1_gram89_checked box27679_1_gram92_checked

def box27679_1_gram80 : Tree 12 := .split 0 0x0 3 4 (143394730295796) box27679_1_gram81 box27679_1_gram88
private theorem box27679_1_gram80_checked : box27679_1_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram80_run box27679_1_gram80_left_eq box27679_1_gram80_right_eq box27679_1_gram81_checked box27679_1_gram88_checked

def box27679_1_gram64 : Tree 12 := .split 0 0x0 1 7 (-80025566347091) box27679_1_gram65 box27679_1_gram80
theorem box27679_1_gram64_checked : box27679_1_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram64_run box27679_1_gram64_left_eq box27679_1_gram64_right_eq box27679_1_gram65_checked box27679_1_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
