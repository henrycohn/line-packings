module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431))).map Grid.toRows)
private def box27679_7_gram1_run0 : Option (Grid 12) := box27679_7_gram1_run0Rows.map Grid.ofRows
private theorem box27679_7_gram1_run0_eq : (box27679_7_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431)) = box27679_7_gram1_run0 := by decide +kernel

private theorem box27679_7_gram1_run : box27679_7_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431) = box27679_7_gram1_run0 :=
  box27679_7_gram1_run0_eq

private def box27679_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram1_run0 0 0 1 7 (-99952769029780) false).map Grid.toRows)
private def box27679_7_gram1_left : Option (Grid 12) := box27679_7_gram1_leftRows.map Grid.ofRows
private theorem box27679_7_gram1_left_eq : splitChild? row27679Orientation.signs box27679_7_gram1_run0 0 0 1 7 (-99952769029780) false = box27679_7_gram1_left := by decide +kernel

private def box27679_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram1_run0 0 0 1 7 (-99952769029780) true).map Grid.toRows)
private def box27679_7_gram1_right : Option (Grid 12) := box27679_7_gram1_rightRows.map Grid.ofRows
private theorem box27679_7_gram1_right_eq : splitChild? row27679Orientation.signs box27679_7_gram1_run0 0 0 1 7 (-99952769029780) true = box27679_7_gram1_right := by decide +kernel

private def box27679_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram1_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_7_gram2_run0 : Option (Grid 12) := box27679_7_gram2_run0Rows.map Grid.ofRows
private theorem box27679_7_gram2_run0_eq : (box27679_7_gram1_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_7_gram2_run0 := by decide +kernel

private theorem box27679_7_gram2_run : box27679_7_gram1_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_7_gram2_run0 :=
  box27679_7_gram2_run0_eq

private def box27679_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram2_run0 0 0 3 4 (86887694045081) false).map Grid.toRows)
private def box27679_7_gram2_left : Option (Grid 12) := box27679_7_gram2_leftRows.map Grid.ofRows
private theorem box27679_7_gram2_left_eq : splitChild? row27679Orientation.signs box27679_7_gram2_run0 0 0 3 4 (86887694045081) false = box27679_7_gram2_left := by decide +kernel

private def box27679_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram2_run0 0 0 3 4 (86887694045081) true).map Grid.toRows)
private def box27679_7_gram2_right : Option (Grid 12) := box27679_7_gram2_rightRows.map Grid.ofRows
private theorem box27679_7_gram2_right_eq : splitChild? row27679Orientation.signs box27679_7_gram2_run0 0 0 3 4 (86887694045081) true = box27679_7_gram2_right := by decide +kernel

private def box27679_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram2_left.bind (run row27679Orientation.signs 7 0x319663b46194b384649391436431))).map Grid.toRows)
private def box27679_7_gram3_run0 : Option (Grid 12) := box27679_7_gram3_run0Rows.map Grid.ofRows
private theorem box27679_7_gram3_run0_eq : (box27679_7_gram2_left.bind (run row27679Orientation.signs 7 0x319663b46194b384649391436431)) = box27679_7_gram3_run0 := by decide +kernel

private theorem box27679_7_gram3_run : box27679_7_gram2_left.bind (run row27679Orientation.signs 7 0x319663b46194b384649391436431) = box27679_7_gram3_run0 :=
  box27679_7_gram3_run0_eq

def box27679_7_gram3 : Tree 12 := .close 7 0x319663b46194b384649391436431
private theorem box27679_7_gram3_checked : box27679_7_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram3_run (by decide +kernel)

private def box27679_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram2_right.bind (run row27679Orientation.signs 1 0x4031))).map Grid.toRows)
private def box27679_7_gram4_run0 : Option (Grid 12) := box27679_7_gram4_run0Rows.map Grid.ofRows
private theorem box27679_7_gram4_run0_eq : (box27679_7_gram2_right.bind (run row27679Orientation.signs 1 0x4031)) = box27679_7_gram4_run0 := by decide +kernel

private theorem box27679_7_gram4_run : box27679_7_gram2_right.bind (run row27679Orientation.signs 1 0x4031) = box27679_7_gram4_run0 :=
  box27679_7_gram4_run0_eq

private def box27679_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram4_run0 0 0 1 7 (-139355852808280) false).map Grid.toRows)
private def box27679_7_gram4_left : Option (Grid 12) := box27679_7_gram4_leftRows.map Grid.ofRows
private theorem box27679_7_gram4_left_eq : splitChild? row27679Orientation.signs box27679_7_gram4_run0 0 0 1 7 (-139355852808280) false = box27679_7_gram4_left := by decide +kernel

private def box27679_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram4_run0 0 0 1 7 (-139355852808280) true).map Grid.toRows)
private def box27679_7_gram4_right : Option (Grid 12) := box27679_7_gram4_rightRows.map Grid.ofRows
private theorem box27679_7_gram4_right_eq : splitChild? row27679Orientation.signs box27679_7_gram4_run0 0 0 1 7 (-139355852808280) true = box27679_7_gram4_right := by decide +kernel

private def box27679_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram4_left.bind (run row27679Orientation.signs 18 0x21a771a5a1757563a172763275417321532171302130321021a7a1755263327175417041))).map Grid.toRows)
private def box27679_7_gram5_run0 : Option (Grid 12) := box27679_7_gram5_run0Rows.map Grid.ofRows
private theorem box27679_7_gram5_run0_eq : (box27679_7_gram4_left.bind (run row27679Orientation.signs 18 0x21a771a5a1757563a172763275417321532171302130321021a7a1755263327175417041)) = box27679_7_gram5_run0 := by decide +kernel

private theorem box27679_7_gram5_run : box27679_7_gram4_left.bind (run row27679Orientation.signs 18 0x21a771a5a1757563a172763275417321532171302130321021a7a1755263327175417041) = box27679_7_gram5_run0 :=
  box27679_7_gram5_run0_eq

def box27679_7_gram5 : Tree 12 := .close 18 0x21a771a5a1757563a172763275417321532171302130321021a7a1755263327175417041
private theorem box27679_7_gram5_checked : box27679_7_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram5_run (by decide +kernel)

private theorem box27679_7_gram6_run : box27679_7_gram4_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram4_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram4_right

private def box27679_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram4_right 0 0 3 4 (106633399521639) false).map Grid.toRows)
private def box27679_7_gram6_left : Option (Grid 12) := box27679_7_gram6_leftRows.map Grid.ofRows
private theorem box27679_7_gram6_left_eq : splitChild? row27679Orientation.signs box27679_7_gram4_right 0 0 3 4 (106633399521639) false = box27679_7_gram6_left := by decide +kernel

private def box27679_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram4_right 0 0 3 4 (106633399521639) true).map Grid.toRows)
private def box27679_7_gram6_right : Option (Grid 12) := box27679_7_gram6_rightRows.map Grid.ofRows
private theorem box27679_7_gram6_right_eq : splitChild? row27679Orientation.signs box27679_7_gram4_right 0 0 3 4 (106633399521639) true = box27679_7_gram6_right := by decide +kernel

private def box27679_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram6_left.bind (run row27679Orientation.signs 16 0x5483845385a7a8548543a4715471a82185a721a7a17575638541754173415431))).map Grid.toRows)
private def box27679_7_gram7_run0 : Option (Grid 12) := box27679_7_gram7_run0Rows.map Grid.ofRows
private theorem box27679_7_gram7_run0_eq : (box27679_7_gram6_left.bind (run row27679Orientation.signs 16 0x5483845385a7a8548543a4715471a82185a721a7a17575638541754173415431)) = box27679_7_gram7_run0 := by decide +kernel

private theorem box27679_7_gram7_run : box27679_7_gram6_left.bind (run row27679Orientation.signs 16 0x5483845385a7a8548543a4715471a82185a721a7a17575638541754173415431) = box27679_7_gram7_run0 :=
  box27679_7_gram7_run0_eq

def box27679_7_gram7 : Tree 12 := .close 16 0x5483845385a7a8548543a4715471a82185a721a7a17575638541754173415431
private theorem box27679_7_gram7_checked : box27679_7_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram7_run (by decide +kernel)

private def box27679_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram6_right.bind (run row27679Orientation.signs 3 0x914390434031))).map Grid.toRows)
private def box27679_7_gram8_run0 : Option (Grid 12) := box27679_7_gram8_run0Rows.map Grid.ofRows
private theorem box27679_7_gram8_run0_eq : (box27679_7_gram6_right.bind (run row27679Orientation.signs 3 0x914390434031)) = box27679_7_gram8_run0 := by decide +kernel

private theorem box27679_7_gram8_run : box27679_7_gram6_right.bind (run row27679Orientation.signs 3 0x914390434031) = box27679_7_gram8_run0 :=
  box27679_7_gram8_run0_eq

private def box27679_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram8_run0 0 0 1 7 (-119654310919030) false).map Grid.toRows)
private def box27679_7_gram8_left : Option (Grid 12) := box27679_7_gram8_leftRows.map Grid.ofRows
private theorem box27679_7_gram8_left_eq : splitChild? row27679Orientation.signs box27679_7_gram8_run0 0 0 1 7 (-119654310919030) false = box27679_7_gram8_left := by decide +kernel

private def box27679_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram8_run0 0 0 1 7 (-119654310919030) true).map Grid.toRows)
private def box27679_7_gram8_right : Option (Grid 12) := box27679_7_gram8_rightRows.map Grid.ofRows
private theorem box27679_7_gram8_right_eq : splitChild? row27679Orientation.signs box27679_7_gram8_run0 0 0 1 7 (-119654310919030) true = box27679_7_gram8_right := by decide +kernel

private def box27679_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram8_left.bind (run row27679Orientation.signs 13 0x75a3a387a821a32121303210a397a17521733271974175417341))).map Grid.toRows)
private def box27679_7_gram9_run0 : Option (Grid 12) := box27679_7_gram9_run0Rows.map Grid.ofRows
private theorem box27679_7_gram9_run0_eq : (box27679_7_gram8_left.bind (run row27679Orientation.signs 13 0x75a3a387a821a32121303210a397a17521733271974175417341)) = box27679_7_gram9_run0 := by decide +kernel

private theorem box27679_7_gram9_run : box27679_7_gram8_left.bind (run row27679Orientation.signs 13 0x75a3a387a821a32121303210a397a17521733271974175417341) = box27679_7_gram9_run0 :=
  box27679_7_gram9_run0_eq

def box27679_7_gram9 : Tree 12 := .close 13 0x75a3a387a821a32121303210a397a17521733271974175417341
private theorem box27679_7_gram9_checked : box27679_7_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram9_run (by decide +kernel)

private def box27679_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram8_right.bind (run row27679Orientation.signs 32 0x85a7a1757563a1325341a3875471a82121303210a17582737563a132534121303210a387213032105471a82121303210a175819375635341984021303210a39780435471974021303210217380737563327173417041))).map Grid.toRows)
private def box27679_7_gram10_run0 : Option (Grid 12) := box27679_7_gram10_run0Rows.map Grid.ofRows
private theorem box27679_7_gram10_run0_eq : (box27679_7_gram8_right.bind (run row27679Orientation.signs 32 0x85a7a1757563a1325341a3875471a82121303210a17582737563a132534121303210a387213032105471a82121303210a175819375635341984021303210a39780435471974021303210217380737563327173417041)) = box27679_7_gram10_run0 := by decide +kernel

private def box27679_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram10_run0.bind (run row27679Orientation.signs 11 0x85a7a1757563a1325341a3875471a82121303210a175))).map Grid.toRows)
private def box27679_7_gram10_run32 : Option (Grid 12) := box27679_7_gram10_run32Rows.map Grid.ofRows
private theorem box27679_7_gram10_run32_eq : (box27679_7_gram10_run0.bind (run row27679Orientation.signs 11 0x85a7a1757563a1325341a3875471a82121303210a175)) = box27679_7_gram10_run32 := by decide +kernel

private theorem box27679_7_gram10_run : box27679_7_gram8_right.bind (run row27679Orientation.signs 43 0x85a7a1757563a1325341a3875471a82121303210a17582737563a132534121303210a387213032105471a82121303210a175819375635341984021303210a39780435471974021303210217380737563327173417041) = box27679_7_gram10_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x85a7a1757563a1325341a3875471a82121303210a17582737563a132534121303210a387213032105471a82121303210a175819375635341984021303210a39780435471974021303210217380737563327173417041 box27679_7_gram10_run0_eq (box27679_7_gram10_run32_eq)

private def box27679_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram10_run32 0 0 3 4 (116506252259918) false).map Grid.toRows)
private def box27679_7_gram10_left : Option (Grid 12) := box27679_7_gram10_leftRows.map Grid.ofRows
private theorem box27679_7_gram10_left_eq : splitChild? row27679Orientation.signs box27679_7_gram10_run32 0 0 3 4 (116506252259918) false = box27679_7_gram10_left := by decide +kernel

private def box27679_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram10_run32 0 0 3 4 (116506252259918) true).map Grid.toRows)
private def box27679_7_gram10_right : Option (Grid 12) := box27679_7_gram10_rightRows.map Grid.ofRows
private theorem box27679_7_gram10_right_eq : splitChild? row27679Orientation.signs box27679_7_gram10_run32 0 0 3 4 (116506252259918) true = box27679_7_gram10_right := by decide +kernel

private def box27679_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram10_left.bind (run row27679Orientation.signs 15 0x53a7a38773a5a854a354a47375638543a471547185417541734153415431))).map Grid.toRows)
private def box27679_7_gram11_run0 : Option (Grid 12) := box27679_7_gram11_run0Rows.map Grid.ofRows
private theorem box27679_7_gram11_run0_eq : (box27679_7_gram10_left.bind (run row27679Orientation.signs 15 0x53a7a38773a5a854a354a47375638543a471547185417541734153415431)) = box27679_7_gram11_run0 := by decide +kernel

private theorem box27679_7_gram11_run : box27679_7_gram10_left.bind (run row27679Orientation.signs 15 0x53a7a38773a5a854a354a47375638543a471547185417541734153415431) = box27679_7_gram11_run0 :=
  box27679_7_gram11_run0_eq

def box27679_7_gram11 : Tree 12 := .close 15 0x53a7a38773a5a854a354a47375638543a471547185417541734153415431
private theorem box27679_7_gram11_checked : box27679_7_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram11_run (by decide +kernel)

private def box27679_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram10_right.bind (run row27679Orientation.signs 19 0xa175a17475a3a4535481a471847185a7a387a821a3212130a175819382737563984332717341))).map Grid.toRows)
private def box27679_7_gram12_run0 : Option (Grid 12) := box27679_7_gram12_run0Rows.map Grid.ofRows
private theorem box27679_7_gram12_run0_eq : (box27679_7_gram10_right.bind (run row27679Orientation.signs 19 0xa175a17475a3a4535481a471847185a7a387a821a3212130a175819382737563984332717341)) = box27679_7_gram12_run0 := by decide +kernel

private theorem box27679_7_gram12_run : box27679_7_gram10_right.bind (run row27679Orientation.signs 19 0xa175a17475a3a4535481a471847185a7a387a821a3212130a175819382737563984332717341) = box27679_7_gram12_run0 :=
  box27679_7_gram12_run0_eq

def box27679_7_gram12 : Tree 12 := .close 19 0xa175a17475a3a4535481a471847185a7a387a821a3212130a175819382737563984332717341
private theorem box27679_7_gram12_checked : box27679_7_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram12_run (by decide +kernel)

def box27679_7_gram10 : Tree 12 := .split 43 0x85a7a1757563a1325341a3875471a82121303210a17582737563a132534121303210a387213032105471a82121303210a175819375635341984021303210a39780435471974021303210217380737563327173417041 3 4 (116506252259918) box27679_7_gram11 box27679_7_gram12
private theorem box27679_7_gram10_checked : box27679_7_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram10_run box27679_7_gram10_left_eq box27679_7_gram10_right_eq box27679_7_gram11_checked box27679_7_gram12_checked

def box27679_7_gram8 : Tree 12 := .split 3 0x914390434031 1 7 (-119654310919030) box27679_7_gram9 box27679_7_gram10
private theorem box27679_7_gram8_checked : box27679_7_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram8_run box27679_7_gram8_left_eq box27679_7_gram8_right_eq box27679_7_gram9_checked box27679_7_gram10_checked

def box27679_7_gram6 : Tree 12 := .split 0 0x0 3 4 (106633399521639) box27679_7_gram7 box27679_7_gram8
private theorem box27679_7_gram6_checked : box27679_7_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram6_run box27679_7_gram6_left_eq box27679_7_gram6_right_eq box27679_7_gram7_checked box27679_7_gram8_checked

def box27679_7_gram4 : Tree 12 := .split 1 0x4031 1 7 (-139355852808280) box27679_7_gram5 box27679_7_gram6
private theorem box27679_7_gram4_checked : box27679_7_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram4_run box27679_7_gram4_left_eq box27679_7_gram4_right_eq box27679_7_gram5_checked box27679_7_gram6_checked

def box27679_7_gram2 : Tree 12 := .split 2 0x82717541 3 4 (86887694045081) box27679_7_gram3 box27679_7_gram4
private theorem box27679_7_gram2_checked : box27679_7_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram2_run box27679_7_gram2_left_eq box27679_7_gram2_right_eq box27679_7_gram3_checked box27679_7_gram4_checked

private theorem box27679_7_gram13_run : box27679_7_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram1_right

private def box27679_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram1_right 0 0 3 4 (86887694045081) false).map Grid.toRows)
private def box27679_7_gram13_left : Option (Grid 12) := box27679_7_gram13_leftRows.map Grid.ofRows
private theorem box27679_7_gram13_left_eq : splitChild? row27679Orientation.signs box27679_7_gram1_right 0 0 3 4 (86887694045081) false = box27679_7_gram13_left := by decide +kernel

private def box27679_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram1_right 0 0 3 4 (86887694045081) true).map Grid.toRows)
private def box27679_7_gram13_right : Option (Grid 12) := box27679_7_gram13_rightRows.map Grid.ofRows
private theorem box27679_7_gram13_right_eq : splitChild? row27679Orientation.signs box27679_7_gram1_right 0 0 3 4 (86887694045081) true = box27679_7_gram13_right := by decide +kernel

private def box27679_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram13_left.bind (run row27679Orientation.signs 7 0x319663b46194b384649391436431))).map Grid.toRows)
private def box27679_7_gram14_run0 : Option (Grid 12) := box27679_7_gram14_run0Rows.map Grid.ofRows
private theorem box27679_7_gram14_run0_eq : (box27679_7_gram13_left.bind (run row27679Orientation.signs 7 0x319663b46194b384649391436431)) = box27679_7_gram14_run0 := by decide +kernel

private theorem box27679_7_gram14_run : box27679_7_gram13_left.bind (run row27679Orientation.signs 7 0x319663b46194b384649391436431) = box27679_7_gram14_run0 :=
  box27679_7_gram14_run0_eq

def box27679_7_gram14 : Tree 12 := .close 7 0x319663b46194b384649391436431
private theorem box27679_7_gram14_checked : box27679_7_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram14_run (by decide +kernel)

private def box27679_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram13_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_7_gram15_run0 : Option (Grid 12) := box27679_7_gram15_run0Rows.map Grid.ofRows
private theorem box27679_7_gram15_run0_eq : (box27679_7_gram13_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_7_gram15_run0 := by decide +kernel

private theorem box27679_7_gram15_run : box27679_7_gram13_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_7_gram15_run0 :=
  box27679_7_gram15_run0_eq

private def box27679_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram15_run0 0 0 1 7 (-60549685251280) false).map Grid.toRows)
private def box27679_7_gram15_left : Option (Grid 12) := box27679_7_gram15_leftRows.map Grid.ofRows
private theorem box27679_7_gram15_left_eq : splitChild? row27679Orientation.signs box27679_7_gram15_run0 0 0 1 7 (-60549685251280) false = box27679_7_gram15_left := by decide +kernel

private def box27679_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram15_run0 0 0 1 7 (-60549685251280) true).map Grid.toRows)
private def box27679_7_gram15_right : Option (Grid 12) := box27679_7_gram15_rightRows.map Grid.ofRows
private theorem box27679_7_gram15_right_eq : splitChild? row27679Orientation.signs box27679_7_gram15_run0 0 0 1 7 (-60549685251280) true = box27679_7_gram15_right := by decide +kernel

private theorem box27679_7_gram16_run : box27679_7_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram15_left

private def box27679_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram15_left 0 0 3 4 (106633399521639) false).map Grid.toRows)
private def box27679_7_gram16_left : Option (Grid 12) := box27679_7_gram16_leftRows.map Grid.ofRows
private theorem box27679_7_gram16_left_eq : splitChild? row27679Orientation.signs box27679_7_gram15_left 0 0 3 4 (106633399521639) false = box27679_7_gram16_left := by decide +kernel

private def box27679_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram15_left 0 0 3 4 (106633399521639) true).map Grid.toRows)
private def box27679_7_gram16_right : Option (Grid 12) := box27679_7_gram16_rightRows.map Grid.ofRows
private theorem box27679_7_gram16_right_eq : splitChild? row27679Orientation.signs box27679_7_gram15_left 0 0 3 4 (106633399521639) true = box27679_7_gram16_right := by decide +kernel

private def box27679_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram16_left.bind (run row27679Orientation.signs 32 0x548385ba84a7a895a490a9408510a098a095a0656094a97481939853a45354815081805185baa3b8a8b7b364b5936493b78163b9a397a695b19381939843b6435043974195419840b740b384b084b3646493b08391439043804360437341643154314031))).map Grid.toRows)
private def box27679_7_gram17_run0 : Option (Grid 12) := box27679_7_gram17_run0Rows.map Grid.ofRows
private theorem box27679_7_gram17_run0_eq : (box27679_7_gram16_left.bind (run row27679Orientation.signs 32 0x548385ba84a7a895a490a9408510a098a095a0656094a97481939853a45354815081805185baa3b8a8b7b364b5936493b78163b9a397a695b19381939843b6435043974195419840b740b384b084b3646493b08391439043804360437341643154314031)) = box27679_7_gram17_run0 := by decide +kernel

private def box27679_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram17_run0.bind (run row27679Orientation.signs 18 0x548385ba84a7a895a490a9408510a098a095a0656094a97481939853a453548150818051))).map Grid.toRows)
private def box27679_7_gram17_run32 : Option (Grid 12) := box27679_7_gram17_run32Rows.map Grid.ofRows
private theorem box27679_7_gram17_run32_eq : (box27679_7_gram17_run0.bind (run row27679Orientation.signs 18 0x548385ba84a7a895a490a9408510a098a095a0656094a97481939853a453548150818051)) = box27679_7_gram17_run32 := by decide +kernel

private theorem box27679_7_gram17_run : box27679_7_gram16_left.bind (run row27679Orientation.signs 50 0x548385ba84a7a895a490a9408510a098a095a0656094a97481939853a45354815081805185baa3b8a8b7b364b5936493b78163b9a397a695b19381939843b6435043974195419840b740b384b084b3646493b08391439043804360437341643154314031) = box27679_7_gram17_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x548385ba84a7a895a490a9408510a098a095a0656094a97481939853a45354815081805185baa3b8a8b7b364b5936493b78163b9a397a695b19381939843b6435043974195419840b740b384b084b3646493b08391439043804360437341643154314031 box27679_7_gram17_run0_eq (box27679_7_gram17_run32_eq)

def box27679_7_gram17 : Tree 12 := .close 50 0x548385ba84a7a895a490a9408510a098a095a0656094a97481939853a45354815081805185baa3b8a8b7b364b5936493b78163b9a397a695b19381939843b6435043974195419840b740b384b084b3646493b08391439043804360437341643154314031
private theorem box27679_7_gram17_checked : box27679_7_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram17_run (by decide +kernel)

private def box27679_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram16_right.bind (run row27679Orientation.signs 3 0xb19391434031))).map Grid.toRows)
private def box27679_7_gram18_run0 : Option (Grid 12) := box27679_7_gram18_run0Rows.map Grid.ofRows
private theorem box27679_7_gram18_run0_eq : (box27679_7_gram16_right.bind (run row27679Orientation.signs 3 0xb19391434031)) = box27679_7_gram18_run0 := by decide +kernel

private theorem box27679_7_gram18_run : box27679_7_gram16_right.bind (run row27679Orientation.signs 3 0xb19391434031) = box27679_7_gram18_run0 :=
  box27679_7_gram18_run0_eq

private def box27679_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram18_run0 0 0 1 7 (-80251227140530) false).map Grid.toRows)
private def box27679_7_gram18_left : Option (Grid 12) := box27679_7_gram18_leftRows.map Grid.ofRows
private theorem box27679_7_gram18_left_eq : splitChild? row27679Orientation.signs box27679_7_gram18_run0 0 0 1 7 (-80251227140530) false = box27679_7_gram18_left := by decide +kernel

private def box27679_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram18_run0 0 0 1 7 (-80251227140530) true).map Grid.toRows)
private def box27679_7_gram18_right : Option (Grid 12) := box27679_7_gram18_rightRows.map Grid.ofRows
private theorem box27679_7_gram18_right_eq : splitChild? row27679Orientation.signs box27679_7_gram18_run0 0 0 1 7 (-80251227140530) true = box27679_7_gram18_right := by decide +kernel

private def box27679_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram18_left.bind (run row27679Orientation.signs 7 0x9840804380739741754173417041))).map Grid.toRows)
private def box27679_7_gram19_run0 : Option (Grid 12) := box27679_7_gram19_run0Rows.map Grid.ofRows
private theorem box27679_7_gram19_run0_eq : (box27679_7_gram18_left.bind (run row27679Orientation.signs 7 0x9840804380739741754173417041)) = box27679_7_gram19_run0 := by decide +kernel

private theorem box27679_7_gram19_run : box27679_7_gram18_left.bind (run row27679Orientation.signs 7 0x9840804380739741754173417041) = box27679_7_gram19_run0 :=
  box27679_7_gram19_run0_eq

private def box27679_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram19_run0 0 0 3 4 (116506252259918) false).map Grid.toRows)
private def box27679_7_gram19_left : Option (Grid 12) := box27679_7_gram19_leftRows.map Grid.ofRows
private theorem box27679_7_gram19_left_eq : splitChild? row27679Orientation.signs box27679_7_gram19_run0 0 0 3 4 (116506252259918) false = box27679_7_gram19_left := by decide +kernel

private def box27679_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram19_run0 0 0 3 4 (116506252259918) true).map Grid.toRows)
private def box27679_7_gram19_right : Option (Grid 12) := box27679_7_gram19_rightRows.map Grid.ofRows
private theorem box27679_7_gram19_right_eq : splitChild? row27679Orientation.signs box27679_7_gram19_run0 0 0 3 4 (116506252259918) true = box27679_7_gram19_right := by decide +kernel

private def box27679_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram19_left.bind (run row27679Orientation.signs 28 0xa185a175819398539843758184719541854185baa1b8a8b781939843b543b7815481847185a7a897b384b184819375639843914375415431))).map Grid.toRows)
private def box27679_7_gram20_run0 : Option (Grid 12) := box27679_7_gram20_run0Rows.map Grid.ofRows
private theorem box27679_7_gram20_run0_eq : (box27679_7_gram19_left.bind (run row27679Orientation.signs 28 0xa185a175819398539843758184719541854185baa1b8a8b781939843b543b7815481847185a7a897b384b184819375639843914375415431)) = box27679_7_gram20_run0 := by decide +kernel

private theorem box27679_7_gram20_run : box27679_7_gram19_left.bind (run row27679Orientation.signs 28 0xa185a175819398539843758184719541854185baa1b8a8b781939843b543b7815481847185a7a897b384b184819375639843914375415431) = box27679_7_gram20_run0 :=
  box27679_7_gram20_run0_eq

def box27679_7_gram20 : Tree 12 := .close 28 0xa185a175819398539843758184719541854185baa1b8a8b781939843b543b7815481847185a7a897b384b184819375639843914375415431
private theorem box27679_7_gram20_checked : box27679_7_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram20_run (by decide +kernel)

private def box27679_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram19_right.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a4517541a18771a5a175758185baa187b5848193984375a15481a8718471a851854185baa18781939843b5718471a8b7b18481939843b7818471b1848193984384718193756398439143))).map Grid.toRows)
private def box27679_7_gram21_run0 : Option (Grid 12) := box27679_7_gram21_run0Rows.map Grid.ofRows
private theorem box27679_7_gram21_run0_eq : (box27679_7_gram19_right.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a4517541a18771a5a175758185baa187b5848193984375a15481a8718471a851854185baa18781939843b5718471a8b7b18481939843b7818471b1848193984384718193756398439143)) = box27679_7_gram21_run0 := by decide +kernel

private def box27679_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram21_run0.bind (run row27679Orientation.signs 9 0xa175a17475a1a471a4517541a18771a5a175))).map Grid.toRows)
private def box27679_7_gram21_run32 : Option (Grid 12) := box27679_7_gram21_run32Rows.map Grid.ofRows
private theorem box27679_7_gram21_run32_eq : (box27679_7_gram21_run0.bind (run row27679Orientation.signs 9 0xa175a17475a1a471a4517541a18771a5a175)) = box27679_7_gram21_run32 := by decide +kernel

private theorem box27679_7_gram21_run : box27679_7_gram19_right.bind (run row27679Orientation.signs 41 0xa175a17475a1a471a4517541a18771a5a175758185baa187b5848193984375a15481a8718471a851854185baa18781939843b5718471a8b7b18481939843b7818471b1848193984384718193756398439143) = box27679_7_gram21_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa175a17475a1a471a4517541a18771a5a175758185baa187b5848193984375a15481a8718471a851854185baa18781939843b5718471a8b7b18481939843b7818471b1848193984384718193756398439143 box27679_7_gram21_run0_eq (box27679_7_gram21_run32_eq)

def box27679_7_gram21 : Tree 12 := .close 41 0xa175a17475a1a471a4517541a18771a5a175758185baa187b5848193984375a15481a8718471a851854185baa18781939843b5718471a8b7b18481939843b7818471b1848193984384718193756398439143
private theorem box27679_7_gram21_checked : box27679_7_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram21_run (by decide +kernel)

def box27679_7_gram19 : Tree 12 := .split 7 0x9840804380739741754173417041 3 4 (116506252259918) box27679_7_gram20 box27679_7_gram21
private theorem box27679_7_gram19_checked : box27679_7_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram19_run box27679_7_gram19_left_eq box27679_7_gram19_right_eq box27679_7_gram20_checked box27679_7_gram21_checked

private theorem box27679_7_gram22_run : box27679_7_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram18_right

private def box27679_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram18_right 0 0 3 4 (116506252259918) false).map Grid.toRows)
private def box27679_7_gram22_left : Option (Grid 12) := box27679_7_gram22_leftRows.map Grid.ofRows
private theorem box27679_7_gram22_left_eq : splitChild? row27679Orientation.signs box27679_7_gram18_right 0 0 3 4 (116506252259918) false = box27679_7_gram22_left := by decide +kernel

private def box27679_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram18_right 0 0 3 4 (116506252259918) true).map Grid.toRows)
private def box27679_7_gram22_right : Option (Grid 12) := box27679_7_gram22_rightRows.map Grid.ofRows
private theorem box27679_7_gram22_right_eq : splitChild? row27679Orientation.signs box27679_7_gram18_right 0 0 3 4 (116506252259918) true = box27679_7_gram22_right := by decide +kernel

private def box27679_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram22_left.bind (run row27679Orientation.signs 32 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b78176815481708160815081854185ba86b9a897a397b593b19381939843b643b543504395719741903198406094b384b364649354936193914380437341643154314031))).map Grid.toRows)
private def box27679_7_gram23_run0 : Option (Grid 12) := box27679_7_gram23_run0Rows.map Grid.ofRows
private theorem box27679_7_gram23_run0_eq : (box27679_7_gram22_left.bind (run row27679Orientation.signs 32 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b78176815481708160815081854185ba86b9a897a397b593b19381939843b643b543504395719741903198406094b384b364649354936193914380437341643154314031)) = box27679_7_gram23_run0 := by decide +kernel

private def box27679_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram23_run0.bind (run row27679Orientation.signs 32 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b7817681))).map Grid.toRows)
private def box27679_7_gram23_run32 : Option (Grid 12) := box27679_7_gram23_run32Rows.map Grid.ofRows
private theorem box27679_7_gram23_run32_eq : (box27679_7_gram23_run0.bind (run row27679Orientation.signs 32 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b7817681)) = box27679_7_gram23_run32 := by decide +kernel

private def box27679_7_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram23_run32.bind (run row27679Orientation.signs 4 0xa096a695a095a074))).map Grid.toRows)
private def box27679_7_gram23_run64 : Option (Grid 12) := box27679_7_gram23_run64Rows.map Grid.ofRows
private theorem box27679_7_gram23_run64_eq : (box27679_7_gram23_run32.bind (run row27679Orientation.signs 4 0xa096a695a095a074)) = box27679_7_gram23_run64 := by decide +kernel

private theorem box27679_7_gram23_run : box27679_7_gram22_left.bind (run row27679Orientation.signs 68 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b78176815481708160815081854185ba86b9a897a397b593b19381939843b643b543504395719741903198406094b384b364649354936193914380437341643154314031) = box27679_7_gram23_run64 :=
  run_from_eq row27679Orientation.signs 32 36 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b78176815481708160815081854185ba86b9a897a397b593b19381939843b643b543504395719741903198406094b384b364649354936193914380437341643154314031 box27679_7_gram23_run0_eq (run_from_eq row27679Orientation.signs 32 4 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b7817681 box27679_7_gram23_run32_eq (box27679_7_gram23_run64_eq))

def box27679_7_gram23 : Tree 12 := .close 68 0xa096a695a095a074a953a6536072706276816081a9719571a4517051534186b9a387a1877385a3549853758154819571a451a49085baa8b7a097a187a0877563b5437062b78176815481708160815081854185ba86b9a897a397b593b19381939843b643b543504395719741903198406094b384b364649354936193914380437341643154314031
private theorem box27679_7_gram23_checked : box27679_7_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram23_run (by decide +kernel)

private def box27679_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram22_right.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481a971a871a451a051a49085baa387a187a087b571a051a1b8a8b7b781a397b18481939843709150919571974190319840b3846193756391438043734170414031))).map Grid.toRows)
private def box27679_7_gram24_run0 : Option (Grid 12) := box27679_7_gram24_run0Rows.map Grid.ofRows
private theorem box27679_7_gram24_run0_eq : (box27679_7_gram22_right.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481a971a871a451a051a49085baa387a187a087b571a051a1b8a8b7b781a397b18481939843709150919571974190319840b3846193756391438043734170414031)) = box27679_7_gram24_run0 := by decide +kernel

private def box27679_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram24_run0.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481))).map Grid.toRows)
private def box27679_7_gram24_run32 : Option (Grid 12) := box27679_7_gram24_run32Rows.map Grid.ofRows
private theorem box27679_7_gram24_run32_eq : (box27679_7_gram24_run0.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481)) = box27679_7_gram24_run32 := by decide +kernel

private def box27679_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram24_run32.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584))).map Grid.toRows)
private def box27679_7_gram24_run64 : Option (Grid 12) := box27679_7_gram24_run64Rows.map Grid.ofRows
private theorem box27679_7_gram24_run64_eq : (box27679_7_gram24_run32.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584)) = box27679_7_gram24_run64 := by decide +kernel

private def box27679_7_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram24_run64.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081))).map Grid.toRows)
private def box27679_7_gram24_run96 : Option (Grid 12) := box27679_7_gram24_run96Rows.map Grid.ofRows
private theorem box27679_7_gram24_run96_eq : (box27679_7_gram24_run64.bind (run row27679Orientation.signs 32 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081)) = box27679_7_gram24_run96 := by decide +kernel

private def box27679_7_gram24_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram24_run96.bind (run row27679Orientation.signs 3 0x604360727681))).map Grid.toRows)
private def box27679_7_gram24_run128 : Option (Grid 12) := box27679_7_gram24_run128Rows.map Grid.ofRows
private theorem box27679_7_gram24_run128_eq : (box27679_7_gram24_run96.bind (run row27679Orientation.signs 3 0x604360727681)) = box27679_7_gram24_run128 := by decide +kernel

private theorem box27679_7_gram24_run : box27679_7_gram22_right.bind (run row27679Orientation.signs 131 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481a971a871a451a051a49085baa387a187a087b571a051a1b8a8b7b781a397b18481939843709150919571974190319840b3846193756391438043734170414031) = box27679_7_gram24_run128 :=
  run_from_eq row27679Orientation.signs 32 99 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481a971a871a451a051a49085baa387a187a087b571a051a1b8a8b7b781a397b18481939843709150919571974190319840b3846193756391438043734170414031 box27679_7_gram24_run0_eq (run_from_eq row27679Orientation.signs 32 67 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481 box27679_7_gram24_run32_eq (run_from_eq row27679Orientation.signs 32 35 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584 box27679_7_gram24_run64_eq (run_from_eq row27679Orientation.signs 32 3 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081 box27679_7_gram24_run96_eq (box27679_7_gram24_run128_eq))))

def box27679_7_gram24 : Tree 12 := .close 131 0x604360727681705164906480618086b98193985398438043607276817581805170516180861085ba86b963b984a7b3a5a395819398539843b643804360727681758160815081a8719571805170515341a490a94085ba86b984a7a3877385a1758193985364539843b6438043a09175815481a871a451a051a49085ba84a7a187a095a175b584b38475a3819398438543a0915481a871854175415341a490a940a34085ba84a7a187a09581939843b54350435481a490a94085ba84a7a095b593b543a0915481a971a871a451a051a49085baa387a187a087b571a051a1b8a8b7b781a397b18481939843709150919571974190319840b3846193756391438043734170414031
private theorem box27679_7_gram24_checked : box27679_7_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram24_run (by decide +kernel)

def box27679_7_gram22 : Tree 12 := .split 0 0x0 3 4 (116506252259918) box27679_7_gram23 box27679_7_gram24
private theorem box27679_7_gram22_checked : box27679_7_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram22_run box27679_7_gram22_left_eq box27679_7_gram22_right_eq box27679_7_gram23_checked box27679_7_gram24_checked

def box27679_7_gram18 : Tree 12 := .split 3 0xb19391434031 1 7 (-80251227140530) box27679_7_gram19 box27679_7_gram22
private theorem box27679_7_gram18_checked : box27679_7_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram18_run box27679_7_gram18_left_eq box27679_7_gram18_right_eq box27679_7_gram19_checked box27679_7_gram22_checked

def box27679_7_gram16 : Tree 12 := .split 0 0x0 3 4 (106633399521639) box27679_7_gram17 box27679_7_gram18
private theorem box27679_7_gram16_checked : box27679_7_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram16_run box27679_7_gram16_left_eq box27679_7_gram16_right_eq box27679_7_gram17_checked box27679_7_gram18_checked

private theorem box27679_7_gram25_run : box27679_7_gram15_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram15_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram15_right

private def box27679_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram15_right 0 0 3 4 (106633399521639) false).map Grid.toRows)
private def box27679_7_gram25_left : Option (Grid 12) := box27679_7_gram25_leftRows.map Grid.ofRows
private theorem box27679_7_gram25_left_eq : splitChild? row27679Orientation.signs box27679_7_gram15_right 0 0 3 4 (106633399521639) false = box27679_7_gram25_left := by decide +kernel

private def box27679_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram15_right 0 0 3 4 (106633399521639) true).map Grid.toRows)
private def box27679_7_gram25_right : Option (Grid 12) := box27679_7_gram25_rightRows.map Grid.ofRows
private theorem box27679_7_gram25_right_eq : splitChild? row27679Orientation.signs box27679_7_gram15_right 0 0 3 4 (106633399521639) true = box27679_7_gram25_right := by decide +kernel

private def box27679_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram25_left.bind (run row27679Orientation.signs 32 0x10636072768170816081805185ba86b963b9a8b76194b3646493819398538543b78185ba63b9a8b7b19381939843b643b5435043b781954185419840b740b384b084b36464935493b193b083914380437041643154314031))).map Grid.toRows)
private def box27679_7_gram26_run0 : Option (Grid 12) := box27679_7_gram26_run0Rows.map Grid.ofRows
private theorem box27679_7_gram26_run0_eq : (box27679_7_gram25_left.bind (run row27679Orientation.signs 32 0x10636072768170816081805185ba86b963b9a8b76194b3646493819398538543b78185ba63b9a8b7b19381939843b643b5435043b781954185419840b740b384b084b36464935493b193b083914380437041643154314031)) = box27679_7_gram26_run0 := by decide +kernel

private def box27679_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram26_run0.bind (run row27679Orientation.signs 12 0x10636072768170816081805185ba86b963b9a8b76194b364))).map Grid.toRows)
private def box27679_7_gram26_run32 : Option (Grid 12) := box27679_7_gram26_run32Rows.map Grid.ofRows
private theorem box27679_7_gram26_run32_eq : (box27679_7_gram26_run0.bind (run row27679Orientation.signs 12 0x10636072768170816081805185ba86b963b9a8b76194b364)) = box27679_7_gram26_run32 := by decide +kernel

private theorem box27679_7_gram26_run : box27679_7_gram25_left.bind (run row27679Orientation.signs 44 0x10636072768170816081805185ba86b963b9a8b76194b3646493819398538543b78185ba63b9a8b7b19381939843b643b5435043b781954185419840b740b384b084b36464935493b193b083914380437041643154314031) = box27679_7_gram26_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x10636072768170816081805185ba86b963b9a8b76194b3646493819398538543b78185ba63b9a8b7b19381939843b643b5435043b781954185419840b740b384b084b36464935493b193b083914380437041643154314031 box27679_7_gram26_run0_eq (box27679_7_gram26_run32_eq)

def box27679_7_gram26 : Tree 12 := .close 44 0x10636072768170816081805185ba86b963b9a8b76194b3646493819398538543b78185ba63b9a8b7b19381939843b643b5435043b781954185419840b740b384b084b36464935493b193b083914380437041643154314031
private theorem box27679_7_gram26_checked : box27679_7_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram26_run (by decide +kernel)

private def box27679_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram25_right.bind (run row27679Orientation.signs 4 0xb193619391434031))).map Grid.toRows)
private def box27679_7_gram27_run0 : Option (Grid 12) := box27679_7_gram27_run0Rows.map Grid.ofRows
private theorem box27679_7_gram27_run0_eq : (box27679_7_gram25_right.bind (run row27679Orientation.signs 4 0xb193619391434031)) = box27679_7_gram27_run0 := by decide +kernel

private theorem box27679_7_gram27_run : box27679_7_gram25_right.bind (run row27679Orientation.signs 4 0xb193619391434031) = box27679_7_gram27_run0 :=
  box27679_7_gram27_run0_eq

private def box27679_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram27_run0 0 0 1 7 (-40848143362030) false).map Grid.toRows)
private def box27679_7_gram27_left : Option (Grid 12) := box27679_7_gram27_leftRows.map Grid.ofRows
private theorem box27679_7_gram27_left_eq : splitChild? row27679Orientation.signs box27679_7_gram27_run0 0 0 1 7 (-40848143362030) false = box27679_7_gram27_left := by decide +kernel

private def box27679_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram27_run0 0 0 1 7 (-40848143362030) true).map Grid.toRows)
private def box27679_7_gram27_right : Option (Grid 12) := box27679_7_gram27_rightRows.map Grid.ofRows
private theorem box27679_7_gram27_right_eq : splitChild? row27679Orientation.signs box27679_7_gram27_run0 0 0 1 7 (-40848143362030) true = box27679_7_gram27_right := by decide +kernel

private theorem box27679_7_gram28_run : box27679_7_gram27_left.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram27_left :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram27_left

private def box27679_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram27_left 0 0 3 4 (116506252259918) false).map Grid.toRows)
private def box27679_7_gram28_left : Option (Grid 12) := box27679_7_gram28_leftRows.map Grid.ofRows
private theorem box27679_7_gram28_left_eq : splitChild? row27679Orientation.signs box27679_7_gram27_left 0 0 3 4 (116506252259918) false = box27679_7_gram28_left := by decide +kernel

private def box27679_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram27_left 0 0 3 4 (116506252259918) true).map Grid.toRows)
private def box27679_7_gram28_right : Option (Grid 12) := box27679_7_gram28_rightRows.map Grid.ofRows
private theorem box27679_7_gram28_right_eq : splitChild? row27679Orientation.signs box27679_7_gram27_left 0 0 3 4 (116506252259918) true = box27679_7_gram28_right := by decide +kernel

private def box27679_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram28_left.bind (run row27679Orientation.signs 17 0x762076106072706276816081863186b981939843b643984061939143804370414031))).map Grid.toRows)
private def box27679_7_gram29_run0 : Option (Grid 12) := box27679_7_gram29_run0Rows.map Grid.ofRows
private theorem box27679_7_gram29_run0_eq : (box27679_7_gram28_left.bind (run row27679Orientation.signs 17 0x762076106072706276816081863186b981939843b643984061939143804370414031)) = box27679_7_gram29_run0 := by decide +kernel

private theorem box27679_7_gram29_run : box27679_7_gram28_left.bind (run row27679Orientation.signs 17 0x762076106072706276816081863186b981939843b643984061939143804370414031) = box27679_7_gram29_run0 :=
  box27679_7_gram29_run0_eq

def box27679_7_gram29 : Tree 12 := .close 17 0x762076106072706276816081863186b981939843b643984061939143804370414031
private theorem box27679_7_gram29_checked : box27679_7_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram29_run (by decide +kernel)

private def box27679_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram28_right.bind (run row27679Orientation.signs 32 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7a187a087a175b384b7818471a8b7a097b19381939843b543604370915091b7819571974190319840b740b384b08464936193b083756391438043734170414031))).map Grid.toRows)
private def box27679_7_gram30_run0 : Option (Grid 12) := box27679_7_gram30_run0Rows.map Grid.ofRows
private theorem box27679_7_gram30_run0_eq : (box27679_7_gram28_right.bind (run row27679Orientation.signs 32 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7a187a087a175b384b7818471a8b7a097b19381939843b543604370915091b7819571974190319840b740b384b08464936193b083756391438043734170414031)) = box27679_7_gram30_run0 := by decide +kernel

private def box27679_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram30_run0.bind (run row27679Orientation.signs 32 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7))).map Grid.toRows)
private def box27679_7_gram30_run32 : Option (Grid 12) := box27679_7_gram30_run32Rows.map Grid.ofRows
private theorem box27679_7_gram30_run32_eq : (box27679_7_gram30_run0.bind (run row27679Orientation.signs 32 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7)) = box27679_7_gram30_run32 := by decide +kernel

private def box27679_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram30_run32.bind (run row27679Orientation.signs 32 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481))).map Grid.toRows)
private def box27679_7_gram30_run64 : Option (Grid 12) := box27679_7_gram30_run64Rows.map Grid.ofRows
private theorem box27679_7_gram30_run64_eq : (box27679_7_gram30_run32.bind (run row27679Orientation.signs 32 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481)) = box27679_7_gram30_run64 := by decide +kernel

private def box27679_7_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram30_run64.bind (run row27679Orientation.signs 11 0x7630762063b960a9a087a096a695a6857385b3757354))).map Grid.toRows)
private def box27679_7_gram30_run96 : Option (Grid 12) := box27679_7_gram30_run96Rows.map Grid.ofRows
private theorem box27679_7_gram30_run96_eq : (box27679_7_gram30_run64.bind (run row27679Orientation.signs 11 0x7630762063b960a9a087a096a695a6857385b3757354)) = box27679_7_gram30_run96 := by decide +kernel

private theorem box27679_7_gram30_run : box27679_7_gram28_right.bind (run row27679Orientation.signs 107 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7a187a087a175b384b7818471a8b7a097b19381939843b543604370915091b7819571974190319840b740b384b08464936193b083756391438043734170414031) = box27679_7_gram30_run96 :=
  run_from_eq row27679Orientation.signs 32 75 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7a187a087a175b384b7818471a8b7a097b19381939843b543604370915091b7819571974190319840b740b384b08464936193b083756391438043734170414031 box27679_7_gram30_run0_eq (run_from_eq row27679Orientation.signs 32 43 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7 box27679_7_gram30_run32_eq (run_from_eq row27679Orientation.signs 32 11 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481 box27679_7_gram30_run64_eq (box27679_7_gram30_run96_eq)))

def box27679_7_gram30 : Tree 12 := .close 107 0x7630762063b960a9a087a096a695a6857385b3757354a6538653b643804360727062b781768175815481a971b5718571a0517051534185ba86b9a3b8a1878695b175a175b584b384b1845084a3548193984375815481a8718571a471847185ba84a7a17581939843b54375a15481a8718541a49085ba84a7a387a187a095a175b593b64375a1a091a971a871b571a471a051a490a8b7a187a087a175b384b7818471a8b7a097b19381939843b543604370915091b7819571974190319840b740b384b08464936193b083756391438043734170414031
private theorem box27679_7_gram30_checked : box27679_7_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram30_run (by decide +kernel)

def box27679_7_gram28 : Tree 12 := .split 0 0x0 3 4 (116506252259918) box27679_7_gram29 box27679_7_gram30
private theorem box27679_7_gram28_checked : box27679_7_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram28_run box27679_7_gram28_left_eq box27679_7_gram28_right_eq box27679_7_gram29_checked box27679_7_gram30_checked

private def box27679_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram27_right.bind (run row27679Orientation.signs 32 0x406364536072706276b1b7815481705185baa8b7b5a7b1a7b17550846043b7817581847185417541503185baa187b593549381939843a871b54153419840a8b7b384b174a17481748043b781957184715471b7419741))).map Grid.toRows)
private def box27679_7_gram31_run0 : Option (Grid 12) := box27679_7_gram31_run0Rows.map Grid.ofRows
private theorem box27679_7_gram31_run0_eq : (box27679_7_gram27_right.bind (run row27679Orientation.signs 32 0x406364536072706276b1b7815481705185baa8b7b5a7b1a7b17550846043b7817581847185417541503185baa187b593549381939843a871b54153419840a8b7b384b174a17481748043b781957184715471b7419741)) = box27679_7_gram31_run0 := by decide +kernel

private def box27679_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram31_run0.bind (run row27679Orientation.signs 11 0x406364536072706276b1b7815481705185baa8b7b5a7))).map Grid.toRows)
private def box27679_7_gram31_run32 : Option (Grid 12) := box27679_7_gram31_run32Rows.map Grid.ofRows
private theorem box27679_7_gram31_run32_eq : (box27679_7_gram31_run0.bind (run row27679Orientation.signs 11 0x406364536072706276b1b7815481705185baa8b7b5a7)) = box27679_7_gram31_run32 := by decide +kernel

private theorem box27679_7_gram31_run : box27679_7_gram27_right.bind (run row27679Orientation.signs 43 0x406364536072706276b1b7815481705185baa8b7b5a7b1a7b17550846043b7817581847185417541503185baa187b593549381939843a871b54153419840a8b7b384b174a17481748043b781957184715471b7419741) = box27679_7_gram31_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x406364536072706276b1b7815481705185baa8b7b5a7b1a7b17550846043b7817581847185417541503185baa187b593549381939843a871b54153419840a8b7b384b174a17481748043b781957184715471b7419741 box27679_7_gram31_run0_eq (box27679_7_gram31_run32_eq)

def box27679_7_gram31 : Tree 12 := .close 43 0x406364536072706276b1b7815481705185baa8b7b5a7b1a7b17550846043b7817581847185417541503185baa187b593549381939843a871b54153419840a8b7b384b174a17481748043b781957184715471b7419741
private theorem box27679_7_gram31_checked : box27679_7_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram31_run (by decide +kernel)

def box27679_7_gram27 : Tree 12 := .split 4 0xb193619391434031 1 7 (-40848143362030) box27679_7_gram28 box27679_7_gram31
private theorem box27679_7_gram27_checked : box27679_7_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram27_run box27679_7_gram27_left_eq box27679_7_gram27_right_eq box27679_7_gram28_checked box27679_7_gram31_checked

def box27679_7_gram25 : Tree 12 := .split 0 0x0 3 4 (106633399521639) box27679_7_gram26 box27679_7_gram27
private theorem box27679_7_gram25_checked : box27679_7_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram25_run box27679_7_gram25_left_eq box27679_7_gram25_right_eq box27679_7_gram26_checked box27679_7_gram27_checked

def box27679_7_gram15 : Tree 12 := .split 1 0xb384 1 7 (-60549685251280) box27679_7_gram16 box27679_7_gram25
private theorem box27679_7_gram15_checked : box27679_7_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram15_run box27679_7_gram15_left_eq box27679_7_gram15_right_eq box27679_7_gram16_checked box27679_7_gram25_checked

def box27679_7_gram13 : Tree 12 := .split 0 0x0 3 4 (86887694045081) box27679_7_gram14 box27679_7_gram15
private theorem box27679_7_gram13_checked : box27679_7_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram13_run box27679_7_gram13_left_eq box27679_7_gram13_right_eq box27679_7_gram14_checked box27679_7_gram15_checked

def box27679_7_gram1 : Tree 12 := .split 3 0x549364315431 1 7 (-99952769029780) box27679_7_gram2 box27679_7_gram13
theorem box27679_7_gram1_checked : box27679_7_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram1_run box27679_7_gram1_left_eq box27679_7_gram1_right_eq box27679_7_gram2_checked box27679_7_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
