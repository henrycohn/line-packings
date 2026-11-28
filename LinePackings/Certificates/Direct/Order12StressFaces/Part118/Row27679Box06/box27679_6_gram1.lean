module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram0_left.bind (run row27679Orientation.signs 4 0x5493914364315431))).map Grid.toRows)
private def box27679_6_gram1_run0 : Option (Grid 12) := box27679_6_gram1_run0Rows.map Grid.ofRows
private theorem box27679_6_gram1_run0_eq : (box27679_6_gram0_left.bind (run row27679Orientation.signs 4 0x5493914364315431)) = box27679_6_gram1_run0 := by decide +kernel

private theorem box27679_6_gram1_run : box27679_6_gram0_left.bind (run row27679Orientation.signs 4 0x5493914364315431) = box27679_6_gram1_run0 :=
  box27679_6_gram1_run0_eq

private def box27679_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram1_run0 0 0 1 7 (-100332104379002) false).map Grid.toRows)
private def box27679_6_gram1_left : Option (Grid 12) := box27679_6_gram1_leftRows.map Grid.ofRows
private theorem box27679_6_gram1_left_eq : splitChild? row27679Orientation.signs box27679_6_gram1_run0 0 0 1 7 (-100332104379002) false = box27679_6_gram1_left := by decide +kernel

private def box27679_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram1_run0 0 0 1 7 (-100332104379002) true).map Grid.toRows)
private def box27679_6_gram1_right : Option (Grid 12) := box27679_6_gram1_rightRows.map Grid.ofRows
private theorem box27679_6_gram1_right_eq : splitChild? row27679Orientation.signs box27679_6_gram1_run0 0 0 1 7 (-100332104379002) true = box27679_6_gram1_right := by decide +kernel

private def box27679_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram1_left.bind (run row27679Orientation.signs 3 0x827197417541))).map Grid.toRows)
private def box27679_6_gram2_run0 : Option (Grid 12) := box27679_6_gram2_run0Rows.map Grid.ofRows
private theorem box27679_6_gram2_run0_eq : (box27679_6_gram1_left.bind (run row27679Orientation.signs 3 0x827197417541)) = box27679_6_gram2_run0 := by decide +kernel

private theorem box27679_6_gram2_run : box27679_6_gram1_left.bind (run row27679Orientation.signs 3 0x827197417541) = box27679_6_gram2_run0 :=
  box27679_6_gram2_run0_eq

private def box27679_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram2_run0 0 0 3 4 (85536448378964) false).map Grid.toRows)
private def box27679_6_gram2_left : Option (Grid 12) := box27679_6_gram2_leftRows.map Grid.ofRows
private theorem box27679_6_gram2_left_eq : splitChild? row27679Orientation.signs box27679_6_gram2_run0 0 0 3 4 (85536448378964) false = box27679_6_gram2_left := by decide +kernel

private def box27679_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram2_run0 0 0 3 4 (85536448378964) true).map Grid.toRows)
private def box27679_6_gram2_right : Option (Grid 12) := box27679_6_gram2_rightRows.map Grid.ofRows
private theorem box27679_6_gram2_right_eq : splitChild? row27679Orientation.signs box27679_6_gram2_run0 0 0 3 4 (85536448378964) true = box27679_6_gram2_right := by decide +kernel

private def box27679_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram2_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431))).map Grid.toRows)
private def box27679_6_gram3_run0 : Option (Grid 12) := box27679_6_gram3_run0Rows.map Grid.ofRows
private theorem box27679_6_gram3_run0_eq : (box27679_6_gram2_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431)) = box27679_6_gram3_run0 := by decide +kernel

private theorem box27679_6_gram3_run : box27679_6_gram2_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431) = box27679_6_gram3_run0 :=
  box27679_6_gram3_run0_eq

def box27679_6_gram3 : Tree 12 := .close 7 0x319663b46194b384b36491436431
private theorem box27679_6_gram3_checked : box27679_6_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram3_run (by decide +kernel)

private def box27679_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram2_right.bind (run row27679Orientation.signs 1 0x4031))).map Grid.toRows)
private def box27679_6_gram4_run0 : Option (Grid 12) := box27679_6_gram4_run0Rows.map Grid.ofRows
private theorem box27679_6_gram4_run0_eq : (box27679_6_gram2_right.bind (run row27679Orientation.signs 1 0x4031)) = box27679_6_gram4_run0 := by decide +kernel

private theorem box27679_6_gram4_run : box27679_6_gram2_right.bind (run row27679Orientation.signs 1 0x4031) = box27679_6_gram4_run0 :=
  box27679_6_gram4_run0_eq

private def box27679_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram4_run0 0 0 1 7 (-140466102525514) false).map Grid.toRows)
private def box27679_6_gram4_left : Option (Grid 12) := box27679_6_gram4_leftRows.map Grid.ofRows
private theorem box27679_6_gram4_left_eq : splitChild? row27679Orientation.signs box27679_6_gram4_run0 0 0 1 7 (-140466102525514) false = box27679_6_gram4_left := by decide +kernel

private def box27679_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram4_run0 0 0 1 7 (-140466102525514) true).map Grid.toRows)
private def box27679_6_gram4_right : Option (Grid 12) := box27679_6_gram4_rightRows.map Grid.ofRows
private theorem box27679_6_gram4_right_eq : splitChild? row27679Orientation.signs box27679_6_gram4_run0 0 0 1 7 (-140466102525514) true = box27679_6_gram4_right := by decide +kernel

private def box27679_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram4_left.bind (run row27679Orientation.signs 16 0x21a771a5a1757563a17276327541732171302130321021a7a175327175417041))).map Grid.toRows)
private def box27679_6_gram5_run0 : Option (Grid 12) := box27679_6_gram5_run0Rows.map Grid.ofRows
private theorem box27679_6_gram5_run0_eq : (box27679_6_gram4_left.bind (run row27679Orientation.signs 16 0x21a771a5a1757563a17276327541732171302130321021a7a175327175417041)) = box27679_6_gram5_run0 := by decide +kernel

private theorem box27679_6_gram5_run : box27679_6_gram4_left.bind (run row27679Orientation.signs 16 0x21a771a5a1757563a17276327541732171302130321021a7a175327175417041) = box27679_6_gram5_run0 :=
  box27679_6_gram5_run0_eq

def box27679_6_gram5 : Tree 12 := .close 16 0x21a771a5a1757563a17276327541732171302130321021a7a175327175417041
private theorem box27679_6_gram5_checked : box27679_6_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram5_run (by decide +kernel)

private def box27679_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram4_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_6_gram6_run0 : Option (Grid 12) := box27679_6_gram6_run0Rows.map Grid.ofRows
private theorem box27679_6_gram6_run0_eq : (box27679_6_gram4_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_6_gram6_run0 := by decide +kernel

private theorem box27679_6_gram6_run : box27679_6_gram4_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_6_gram6_run0 :=
  box27679_6_gram6_run0_eq

private def box27679_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram6_run0 0 0 3 4 (105676029396977) false).map Grid.toRows)
private def box27679_6_gram6_left : Option (Grid 12) := box27679_6_gram6_leftRows.map Grid.ofRows
private theorem box27679_6_gram6_left_eq : splitChild? row27679Orientation.signs box27679_6_gram6_run0 0 0 3 4 (105676029396977) false = box27679_6_gram6_left := by decide +kernel

private def box27679_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram6_run0 0 0 3 4 (105676029396977) true).map Grid.toRows)
private def box27679_6_gram6_right : Option (Grid 12) := box27679_6_gram6_rightRows.map Grid.ofRows
private theorem box27679_6_gram6_right_eq : splitChild? row27679Orientation.signs box27679_6_gram6_run0 0 0 3 4 (105676029396977) true = box27679_6_gram6_right := by decide +kernel

private def box27679_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram6_left.bind (run row27679Orientation.signs 32 0xa4535481a471a3b853b8a1b8b5a785a7b796b7a5b184a854a354b19381939843b643b543a4715471a341a8219840974085a721a7a475a175b384b36464937563765385439143804385417541734153417041643154314031))).map Grid.toRows)
private def box27679_6_gram7_run0 : Option (Grid 12) := box27679_6_gram7_run0Rows.map Grid.ofRows
private theorem box27679_6_gram7_run0_eq : (box27679_6_gram6_left.bind (run row27679Orientation.signs 32 0xa4535481a471a3b853b8a1b8b5a785a7b796b7a5b184a854a354b19381939843b643b543a4715471a341a8219840974085a721a7a475a175b384b36464937563765385439143804385417541734153417041643154314031)) = box27679_6_gram7_run0 := by decide +kernel

private def box27679_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram7_run0.bind (run row27679Orientation.signs 12 0xa4535481a471a3b853b8a1b8b5a785a7b796b7a5b184a854))).map Grid.toRows)
private def box27679_6_gram7_run32 : Option (Grid 12) := box27679_6_gram7_run32Rows.map Grid.ofRows
private theorem box27679_6_gram7_run32_eq : (box27679_6_gram7_run0.bind (run row27679Orientation.signs 12 0xa4535481a471a3b853b8a1b8b5a785a7b796b7a5b184a854)) = box27679_6_gram7_run32 := by decide +kernel

private theorem box27679_6_gram7_run : box27679_6_gram6_left.bind (run row27679Orientation.signs 44 0xa4535481a471a3b853b8a1b8b5a785a7b796b7a5b184a854a354b19381939843b643b543a4715471a341a8219840974085a721a7a475a175b384b36464937563765385439143804385417541734153417041643154314031) = box27679_6_gram7_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0xa4535481a471a3b853b8a1b8b5a785a7b796b7a5b184a854a354b19381939843b643b543a4715471a341a8219840974085a721a7a475a175b384b36464937563765385439143804385417541734153417041643154314031 box27679_6_gram7_run0_eq (box27679_6_gram7_run32_eq)

def box27679_6_gram7 : Tree 12 := .close 44 0xa4535481a471a3b853b8a1b8b5a785a7b796b7a5b184a854a354b19381939843b643b543a4715471a341a8219840974085a721a7a475a175b384b36464937563765385439143804385417541734153417041643154314031
private theorem box27679_6_gram7_checked : box27679_6_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram7_run (by decide +kernel)

private def box27679_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram6_right.bind (run row27679Orientation.signs 9 0xa89781939843984097409143804370414031))).map Grid.toRows)
private def box27679_6_gram8_run0 : Option (Grid 12) := box27679_6_gram8_run0Rows.map Grid.ofRows
private theorem box27679_6_gram8_run0_eq : (box27679_6_gram6_right.bind (run row27679Orientation.signs 9 0xa89781939843984097409143804370414031)) = box27679_6_gram8_run0 := by decide +kernel

private theorem box27679_6_gram8_run : box27679_6_gram6_right.bind (run row27679Orientation.signs 9 0xa89781939843984097409143804370414031) = box27679_6_gram8_run0 :=
  box27679_6_gram8_run0_eq

private def box27679_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram8_run0 0 0 1 7 (-120399103452258) false).map Grid.toRows)
private def box27679_6_gram8_left : Option (Grid 12) := box27679_6_gram8_leftRows.map Grid.ofRows
private theorem box27679_6_gram8_left_eq : splitChild? row27679Orientation.signs box27679_6_gram8_run0 0 0 1 7 (-120399103452258) false = box27679_6_gram8_left := by decide +kernel

private def box27679_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram8_run0 0 0 1 7 (-120399103452258) true).map Grid.toRows)
private def box27679_6_gram8_right : Option (Grid 12) := box27679_6_gram8_rightRows.map Grid.ofRows
private theorem box27679_6_gram8_right_eq : splitChild? row27679Orientation.signs box27679_6_gram8_run0 0 0 1 7 (-120399103452258) true = box27679_6_gram8_right := by decide +kernel

private def box27679_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram8_left.bind (run row27679Orientation.signs 14 0x71a5a174a453a32121303210a3972197a387a1755471327175417341))).map Grid.toRows)
private def box27679_6_gram9_run0 : Option (Grid 12) := box27679_6_gram9_run0Rows.map Grid.ofRows
private theorem box27679_6_gram9_run0_eq : (box27679_6_gram8_left.bind (run row27679Orientation.signs 14 0x71a5a174a453a32121303210a3972197a387a1755471327175417341)) = box27679_6_gram9_run0 := by decide +kernel

private theorem box27679_6_gram9_run : box27679_6_gram8_left.bind (run row27679Orientation.signs 14 0x71a5a174a453a32121303210a3972197a387a1755471327175417341) = box27679_6_gram9_run0 :=
  box27679_6_gram9_run0_eq

def box27679_6_gram9 : Tree 12 := .close 14 0x71a5a174a453a32121303210a3972197a387a1755471327175417341
private theorem box27679_6_gram9_checked : box27679_6_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram9_run (by decide +kernel)

private def box27679_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram8_right.bind (run row27679Orientation.signs 32 0xa175a17475a3a453a38773a5a3545481a471534185a7a1757563a13254815341a821321085a7a38782735471a82121303210a1757563534121303210a3975471974021307563327173417041))).map Grid.toRows)
private def box27679_6_gram10_run0 : Option (Grid 12) := box27679_6_gram10_run0Rows.map Grid.ofRows
private theorem box27679_6_gram10_run0_eq : (box27679_6_gram8_right.bind (run row27679Orientation.signs 32 0xa175a17475a3a453a38773a5a3545481a471534185a7a1757563a13254815341a821321085a7a38782735471a82121303210a1757563534121303210a3975471974021307563327173417041)) = box27679_6_gram10_run0 := by decide +kernel

private def box27679_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram10_run0.bind (run row27679Orientation.signs 6 0xa175a17475a3a453a38773a5))).map Grid.toRows)
private def box27679_6_gram10_run32 : Option (Grid 12) := box27679_6_gram10_run32Rows.map Grid.ofRows
private theorem box27679_6_gram10_run32_eq : (box27679_6_gram10_run0.bind (run row27679Orientation.signs 6 0xa175a17475a3a453a38773a5)) = box27679_6_gram10_run32 := by decide +kernel

private theorem box27679_6_gram10_run : box27679_6_gram8_right.bind (run row27679Orientation.signs 38 0xa175a17475a3a453a38773a5a3545481a471534185a7a1757563a13254815341a821321085a7a38782735471a82121303210a1757563534121303210a3975471974021307563327173417041) = box27679_6_gram10_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa175a17475a3a453a38773a5a3545481a471534185a7a1757563a13254815341a821321085a7a38782735471a82121303210a1757563534121303210a3975471974021307563327173417041 box27679_6_gram10_run0_eq (box27679_6_gram10_run32_eq)

def box27679_6_gram10 : Tree 12 := .close 38 0xa175a17475a3a453a38773a5a3545481a471534185a7a1757563a13254815341a821321085a7a38782735471a82121303210a1757563534121303210a3975471974021307563327173417041
private theorem box27679_6_gram10_checked : box27679_6_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram10_run (by decide +kernel)

def box27679_6_gram8 : Tree 12 := .split 9 0xa89781939843984097409143804370414031 1 7 (-120399103452258) box27679_6_gram9 box27679_6_gram10
private theorem box27679_6_gram8_checked : box27679_6_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram8_run box27679_6_gram8_left_eq box27679_6_gram8_right_eq box27679_6_gram9_checked box27679_6_gram10_checked

def box27679_6_gram6 : Tree 12 := .split 1 0x5471 3 4 (105676029396977) box27679_6_gram7 box27679_6_gram8
private theorem box27679_6_gram6_checked : box27679_6_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram6_run box27679_6_gram6_left_eq box27679_6_gram6_right_eq box27679_6_gram7_checked box27679_6_gram8_checked

def box27679_6_gram4 : Tree 12 := .split 1 0x4031 1 7 (-140466102525514) box27679_6_gram5 box27679_6_gram6
private theorem box27679_6_gram4_checked : box27679_6_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram4_run box27679_6_gram4_left_eq box27679_6_gram4_right_eq box27679_6_gram5_checked box27679_6_gram6_checked

def box27679_6_gram2 : Tree 12 := .split 3 0x827197417541 3 4 (85536448378964) box27679_6_gram3 box27679_6_gram4
private theorem box27679_6_gram2_checked : box27679_6_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram2_run box27679_6_gram2_left_eq box27679_6_gram2_right_eq box27679_6_gram3_checked box27679_6_gram4_checked

private theorem box27679_6_gram11_run : box27679_6_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram1_right

private def box27679_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram1_right 0 0 3 4 (85536448378964) false).map Grid.toRows)
private def box27679_6_gram11_left : Option (Grid 12) := box27679_6_gram11_leftRows.map Grid.ofRows
private theorem box27679_6_gram11_left_eq : splitChild? row27679Orientation.signs box27679_6_gram1_right 0 0 3 4 (85536448378964) false = box27679_6_gram11_left := by decide +kernel

private def box27679_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram1_right 0 0 3 4 (85536448378964) true).map Grid.toRows)
private def box27679_6_gram11_right : Option (Grid 12) := box27679_6_gram11_rightRows.map Grid.ofRows
private theorem box27679_6_gram11_right_eq : splitChild? row27679Orientation.signs box27679_6_gram1_right 0 0 3 4 (85536448378964) true = box27679_6_gram11_right := by decide +kernel

private def box27679_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram11_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431))).map Grid.toRows)
private def box27679_6_gram12_run0 : Option (Grid 12) := box27679_6_gram12_run0Rows.map Grid.ofRows
private theorem box27679_6_gram12_run0_eq : (box27679_6_gram11_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431)) = box27679_6_gram12_run0 := by decide +kernel

private theorem box27679_6_gram12_run : box27679_6_gram11_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431) = box27679_6_gram12_run0 :=
  box27679_6_gram12_run0_eq

def box27679_6_gram12 : Tree 12 := .close 7 0x319663b46194b384b36491436431
private theorem box27679_6_gram12_checked : box27679_6_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram12_run (by decide +kernel)

private def box27679_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram11_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_6_gram13_run0 : Option (Grid 12) := box27679_6_gram13_run0Rows.map Grid.ofRows
private theorem box27679_6_gram13_run0_eq : (box27679_6_gram11_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_6_gram13_run0 := by decide +kernel

private theorem box27679_6_gram13_run : box27679_6_gram11_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_6_gram13_run0 :=
  box27679_6_gram13_run0_eq

private def box27679_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram13_run0 0 0 1 7 (-60198106232490) false).map Grid.toRows)
private def box27679_6_gram13_left : Option (Grid 12) := box27679_6_gram13_leftRows.map Grid.ofRows
private theorem box27679_6_gram13_left_eq : splitChild? row27679Orientation.signs box27679_6_gram13_run0 0 0 1 7 (-60198106232490) false = box27679_6_gram13_left := by decide +kernel

private def box27679_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram13_run0 0 0 1 7 (-60198106232490) true).map Grid.toRows)
private def box27679_6_gram13_right : Option (Grid 12) := box27679_6_gram13_rightRows.map Grid.ofRows
private theorem box27679_6_gram13_right_eq : splitChild? row27679Orientation.signs box27679_6_gram13_run0 0 0 1 7 (-60198106232490) true = box27679_6_gram13_right := by decide +kernel

private theorem box27679_6_gram14_run : box27679_6_gram13_left.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram13_left :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram13_left

private def box27679_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram13_left 0 0 3 4 (105676029396977) false).map Grid.toRows)
private def box27679_6_gram14_left : Option (Grid 12) := box27679_6_gram14_leftRows.map Grid.ofRows
private theorem box27679_6_gram14_left_eq : splitChild? row27679Orientation.signs box27679_6_gram13_left 0 0 3 4 (105676029396977) false = box27679_6_gram14_left := by decide +kernel

private def box27679_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram13_left 0 0 3 4 (105676029396977) true).map Grid.toRows)
private def box27679_6_gram14_right : Option (Grid 12) := box27679_6_gram14_rightRows.map Grid.ofRows
private theorem box27679_6_gram14_right_eq : splitChild? row27679Orientation.signs box27679_6_gram13_left 0 0 3 4 (105676029396977) true = box27679_6_gram14_right := by decide +kernel

private def box27679_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram14_left.bind (run row27679Orientation.signs 32 0x807480547054548384538543706276817581608185ba86b9a89575a4619460945384a9746493819354839853a45385435481a45185ba63b9a3b8a1b8a8b7b36464938643b78186b963b9b593b19381939843b643974195419840b740b384b084b3646493b08391438043643154314031))).map Grid.toRows)
private def box27679_6_gram15_run0 : Option (Grid 12) := box27679_6_gram15_run0Rows.map Grid.ofRows
private theorem box27679_6_gram15_run0_eq : (box27679_6_gram14_left.bind (run row27679Orientation.signs 32 0x807480547054548384538543706276817581608185ba86b9a89575a4619460945384a9746493819354839853a45385435481a45185ba63b9a3b8a1b8a8b7b36464938643b78186b963b9b593b19381939843b643974195419840b740b384b084b3646493b08391438043643154314031)) = box27679_6_gram15_run0 := by decide +kernel

private def box27679_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram15_run0.bind (run row27679Orientation.signs 24 0x807480547054548384538543706276817581608185ba86b9a89575a4619460945384a9746493819354839853a4538543))).map Grid.toRows)
private def box27679_6_gram15_run32 : Option (Grid 12) := box27679_6_gram15_run32Rows.map Grid.ofRows
private theorem box27679_6_gram15_run32_eq : (box27679_6_gram15_run0.bind (run row27679Orientation.signs 24 0x807480547054548384538543706276817581608185ba86b9a89575a4619460945384a9746493819354839853a4538543)) = box27679_6_gram15_run32 := by decide +kernel

private theorem box27679_6_gram15_run : box27679_6_gram14_left.bind (run row27679Orientation.signs 56 0x807480547054548384538543706276817581608185ba86b9a89575a4619460945384a9746493819354839853a45385435481a45185ba63b9a3b8a1b8a8b7b36464938643b78186b963b9b593b19381939843b643974195419840b740b384b084b3646493b08391438043643154314031) = box27679_6_gram15_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x807480547054548384538543706276817581608185ba86b9a89575a4619460945384a9746493819354839853a45385435481a45185ba63b9a3b8a1b8a8b7b36464938643b78186b963b9b593b19381939843b643974195419840b740b384b084b3646493b08391438043643154314031 box27679_6_gram15_run0_eq (box27679_6_gram15_run32_eq)

def box27679_6_gram15 : Tree 12 := .close 56 0x807480547054548384538543706276817581608185ba86b9a89575a4619460945384a9746493819354839853a45385435481a45185ba63b9a3b8a1b8a8b7b36464938643b78186b963b9b593b19381939843b643974195419840b740b384b084b3646493b08391438043643154314031
private theorem box27679_6_gram15_checked : box27679_6_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram15_run (by decide +kernel)

private def box27679_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram14_right.bind (run row27679Orientation.signs 13 0xb184819398439840b740b084b193b083b5439143804350434031))).map Grid.toRows)
private def box27679_6_gram16_run0 : Option (Grid 12) := box27679_6_gram16_run0Rows.map Grid.ofRows
private theorem box27679_6_gram16_run0_eq : (box27679_6_gram14_right.bind (run row27679Orientation.signs 13 0xb184819398439840b740b084b193b083b5439143804350434031)) = box27679_6_gram16_run0 := by decide +kernel

private theorem box27679_6_gram16_run : box27679_6_gram14_right.bind (run row27679Orientation.signs 13 0xb184819398439840b740b084b193b083b5439143804350434031) = box27679_6_gram16_run0 :=
  box27679_6_gram16_run0_eq

private def box27679_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram16_run0 0 0 1 7 (-80265105305746) false).map Grid.toRows)
private def box27679_6_gram16_left : Option (Grid 12) := box27679_6_gram16_leftRows.map Grid.ofRows
private theorem box27679_6_gram16_left_eq : splitChild? row27679Orientation.signs box27679_6_gram16_run0 0 0 1 7 (-80265105305746) false = box27679_6_gram16_left := by decide +kernel

private def box27679_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram16_run0 0 0 1 7 (-80265105305746) true).map Grid.toRows)
private def box27679_6_gram16_right : Option (Grid 12) := box27679_6_gram16_rightRows.map Grid.ofRows
private theorem box27679_6_gram16_right_eq : splitChild? row27679Orientation.signs box27679_6_gram16_run0 0 0 1 7 (-80265105305746) true = box27679_6_gram16_right := by decide +kernel

private def box27679_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram16_left.bind (run row27679Orientation.signs 3 0xa89797417541))).map Grid.toRows)
private def box27679_6_gram17_run0 : Option (Grid 12) := box27679_6_gram17_run0Rows.map Grid.ofRows
private theorem box27679_6_gram17_run0_eq : (box27679_6_gram16_left.bind (run row27679Orientation.signs 3 0xa89797417541)) = box27679_6_gram17_run0 := by decide +kernel

private theorem box27679_6_gram17_run : box27679_6_gram16_left.bind (run row27679Orientation.signs 3 0xa89797417541) = box27679_6_gram17_run0 :=
  box27679_6_gram17_run0_eq

private def box27679_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram17_run0 0 0 3 4 (115745819905983) false).map Grid.toRows)
private def box27679_6_gram17_left : Option (Grid 12) := box27679_6_gram17_leftRows.map Grid.ofRows
private theorem box27679_6_gram17_left_eq : splitChild? row27679Orientation.signs box27679_6_gram17_run0 0 0 3 4 (115745819905983) false = box27679_6_gram17_left := by decide +kernel

private def box27679_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram17_run0 0 0 3 4 (115745819905983) true).map Grid.toRows)
private def box27679_6_gram17_right : Option (Grid 12) := box27679_6_gram17_rightRows.map Grid.ofRows
private theorem box27679_6_gram17_right_eq : splitChild? row27679Orientation.signs box27679_6_gram17_run0 0 0 3 4 (115745819905983) true = box27679_6_gram17_right := by decide +kernel

private def box27679_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram17_left.bind (run row27679Orientation.signs 22 0x843181a7a187a175a854a4538543758154818471854185a7a897a397a3878193756398439143754173415431))).map Grid.toRows)
private def box27679_6_gram18_run0 : Option (Grid 12) := box27679_6_gram18_run0Rows.map Grid.ofRows
private theorem box27679_6_gram18_run0_eq : (box27679_6_gram17_left.bind (run row27679Orientation.signs 22 0x843181a7a187a175a854a4538543758154818471854185a7a897a397a3878193756398439143754173415431)) = box27679_6_gram18_run0 := by decide +kernel

private theorem box27679_6_gram18_run : box27679_6_gram17_left.bind (run row27679Orientation.signs 22 0x843181a7a187a175a854a4538543758154818471854185a7a897a397a3878193756398439143754173415431) = box27679_6_gram18_run0 :=
  box27679_6_gram18_run0_eq

def box27679_6_gram18 : Tree 12 := .close 22 0x843181a7a187a175a854a4538543758154818471854185a7a897a397a3878193756398439143754173415431
private theorem box27679_6_gram18_checked : box27679_6_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram18_run (by decide +kernel)

private def box27679_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram17_right.bind (run row27679Orientation.signs 32 0x843184a781a771a5a475a1757581548185baa18781939843b54375a15481a8718471a4518541a8b785a7a187b38481939843b7818471a1b8a8b781939843b7818471b184819398439143))).map Grid.toRows)
private def box27679_6_gram19_run0 : Option (Grid 12) := box27679_6_gram19_run0Rows.map Grid.ofRows
private theorem box27679_6_gram19_run0_eq : (box27679_6_gram17_right.bind (run row27679Orientation.signs 32 0x843184a781a771a5a475a1757581548185baa18781939843b54375a15481a8718471a4518541a8b785a7a187b38481939843b7818471a1b8a8b781939843b7818471b184819398439143)) = box27679_6_gram19_run0 := by decide +kernel

private def box27679_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram19_run0.bind (run row27679Orientation.signs 5 0x843184a781a771a5a475))).map Grid.toRows)
private def box27679_6_gram19_run32 : Option (Grid 12) := box27679_6_gram19_run32Rows.map Grid.ofRows
private theorem box27679_6_gram19_run32_eq : (box27679_6_gram19_run0.bind (run row27679Orientation.signs 5 0x843184a781a771a5a475)) = box27679_6_gram19_run32 := by decide +kernel

private theorem box27679_6_gram19_run : box27679_6_gram17_right.bind (run row27679Orientation.signs 37 0x843184a781a771a5a475a1757581548185baa18781939843b54375a15481a8718471a4518541a8b785a7a187b38481939843b7818471a1b8a8b781939843b7818471b184819398439143) = box27679_6_gram19_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x843184a781a771a5a475a1757581548185baa18781939843b54375a15481a8718471a4518541a8b785a7a187b38481939843b7818471a1b8a8b781939843b7818471b184819398439143 box27679_6_gram19_run0_eq (box27679_6_gram19_run32_eq)

def box27679_6_gram19 : Tree 12 := .close 37 0x843184a781a771a5a475a1757581548185baa18781939843b54375a15481a8718471a4518541a8b785a7a187b38481939843b7818471a1b8a8b781939843b7818471b184819398439143
private theorem box27679_6_gram19_checked : box27679_6_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram19_run (by decide +kernel)

def box27679_6_gram17 : Tree 12 := .split 3 0xa89797417541 3 4 (115745819905983) box27679_6_gram18 box27679_6_gram19
private theorem box27679_6_gram17_checked : box27679_6_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram17_run box27679_6_gram17_left_eq box27679_6_gram17_right_eq box27679_6_gram18_checked box27679_6_gram19_checked

private def box27679_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram16_right.bind (run row27679Orientation.signs 6 0xa051a187a8b77563b7817341))).map Grid.toRows)
private def box27679_6_gram20_run0 : Option (Grid 12) := box27679_6_gram20_run0Rows.map Grid.ofRows
private theorem box27679_6_gram20_run0_eq : (box27679_6_gram16_right.bind (run row27679Orientation.signs 6 0xa051a187a8b77563b7817341)) = box27679_6_gram20_run0 := by decide +kernel

private theorem box27679_6_gram20_run : box27679_6_gram16_right.bind (run row27679Orientation.signs 6 0xa051a187a8b77563b7817341) = box27679_6_gram20_run0 :=
  box27679_6_gram20_run0_eq

private def box27679_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram20_run0 0 0 3 4 (115745819905983) false).map Grid.toRows)
private def box27679_6_gram20_left : Option (Grid 12) := box27679_6_gram20_leftRows.map Grid.ofRows
private theorem box27679_6_gram20_left_eq : splitChild? row27679Orientation.signs box27679_6_gram20_run0 0 0 3 4 (115745819905983) false = box27679_6_gram20_left := by decide +kernel

private def box27679_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram20_run0 0 0 3 4 (115745819905983) true).map Grid.toRows)
private def box27679_6_gram20_right : Option (Grid 12) := box27679_6_gram20_rightRows.map Grid.ofRows
private theorem box27679_6_gram20_right_eq : splitChild? row27679Orientation.signs box27679_6_gram20_run0 0 0 3 4 (115745819905983) true = box27679_6_gram20_right := by decide +kernel

private def box27679_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram20_left.bind (run row27679Orientation.signs 32 0x861086b99853984380436072768170819571805185ba50a984a76197b54375a1a09176815481a971a8719741a49085ba86b9a187a087b38481936193865376539843b6439543914390438043b571a451854175417341704154314031))).map Grid.toRows)
private def box27679_6_gram21_run0 : Option (Grid 12) := box27679_6_gram21_run0Rows.map Grid.ofRows
private theorem box27679_6_gram21_run0_eq : (box27679_6_gram20_left.bind (run row27679Orientation.signs 32 0x861086b99853984380436072768170819571805185ba50a984a76197b54375a1a09176815481a971a8719741a49085ba86b9a187a087b38481936193865376539843b6439543914390438043b571a451854175417341704154314031)) = box27679_6_gram21_run0 := by decide +kernel

private def box27679_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram21_run0.bind (run row27679Orientation.signs 14 0x861086b99853984380436072768170819571805185ba50a984a76197))).map Grid.toRows)
private def box27679_6_gram21_run32 : Option (Grid 12) := box27679_6_gram21_run32Rows.map Grid.ofRows
private theorem box27679_6_gram21_run32_eq : (box27679_6_gram21_run0.bind (run row27679Orientation.signs 14 0x861086b99853984380436072768170819571805185ba50a984a76197)) = box27679_6_gram21_run32 := by decide +kernel

private theorem box27679_6_gram21_run : box27679_6_gram20_left.bind (run row27679Orientation.signs 46 0x861086b99853984380436072768170819571805185ba50a984a76197b54375a1a09176815481a971a8719741a49085ba86b9a187a087b38481936193865376539843b6439543914390438043b571a451854175417341704154314031) = box27679_6_gram21_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x861086b99853984380436072768170819571805185ba50a984a76197b54375a1a09176815481a971a8719741a49085ba86b9a187a087b38481936193865376539843b6439543914390438043b571a451854175417341704154314031 box27679_6_gram21_run0_eq (box27679_6_gram21_run32_eq)

def box27679_6_gram21 : Tree 12 := .close 46 0x861086b99853984380436072768170819571805185ba50a984a76197b54375a1a09176815481a971a8719741a49085ba86b9a187a087b38481936193865376539843b6439543914390438043b571a451854175417341704154314031
private theorem box27679_6_gram21_checked : box27679_6_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram21_run (by decide +kernel)

private def box27679_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram20_right.bind (run row27679Orientation.signs 32 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba84a7a0958193984350435481a871b57195718541a490a94085baa8b784a775a1a091b781b571a451a0519741a490a187a0878193984391439043804370414031))).map Grid.toRows)
private def box27679_6_gram22_run0 : Option (Grid 12) := box27679_6_gram22_run0Rows.map Grid.ofRows
private theorem box27679_6_gram22_run0_eq : (box27679_6_gram20_right.bind (run row27679Orientation.signs 32 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba84a7a0958193984350435481a871b57195718541a490a94085baa8b784a775a1a091b781b571a451a0519741a490a187a0878193984391439043804370414031)) = box27679_6_gram22_run0 := by decide +kernel

private def box27679_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram22_run0.bind (run row27679Orientation.signs 32 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba))).map Grid.toRows)
private def box27679_6_gram22_run32 : Option (Grid 12) := box27679_6_gram22_run32Rows.map Grid.ofRows
private theorem box27679_6_gram22_run32_eq : (box27679_6_gram22_run0.bind (run row27679Orientation.signs 32 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba)) = box27679_6_gram22_run32 := by decide +kernel

private def box27679_6_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram22_run32.bind (run row27679Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box27679_6_gram22_run64 : Option (Grid 12) := box27679_6_gram22_run64Rows.map Grid.ofRows
private theorem box27679_6_gram22_run64_eq : (box27679_6_gram22_run32.bind (run row27679Orientation.signs 3 0x706276816081)) = box27679_6_gram22_run64 := by decide +kernel

private theorem box27679_6_gram22_run : box27679_6_gram20_right.bind (run row27679Orientation.signs 67 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba84a7a0958193984350435481a871b57195718541a490a94085baa8b784a775a1a091b781b571a451a0519741a490a187a0878193984391439043804370414031) = box27679_6_gram22_run64 :=
  run_from_eq row27679Orientation.signs 32 35 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba84a7a0958193984350435481a871b57195718541a490a94085baa8b784a775a1a091b781b571a451a0519741a490a187a0878193984391439043804370414031 box27679_6_gram22_run0_eq (run_from_eq row27679Orientation.signs 32 3 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba box27679_6_gram22_run32_eq (box27679_6_gram22_run64_eq))

def box27679_6_gram22 : Tree 12 := .close 67 0x7062768160817051618060727681758160818051705186b9619481939853865364539843b643804375815481534185ba84a7b584b38481939843854354815081a871a49085ba84a7a0958193984350435481a871b57195718541a490a94085baa8b784a775a1a091b781b571a451a0519741a490a187a0878193984391439043804370414031
private theorem box27679_6_gram22_checked : box27679_6_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram22_run (by decide +kernel)

def box27679_6_gram20 : Tree 12 := .split 6 0xa051a187a8b77563b7817341 3 4 (115745819905983) box27679_6_gram21 box27679_6_gram22
private theorem box27679_6_gram20_checked : box27679_6_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram20_run box27679_6_gram20_left_eq box27679_6_gram20_right_eq box27679_6_gram21_checked box27679_6_gram22_checked

def box27679_6_gram16 : Tree 12 := .split 13 0xb184819398439840b740b084b193b083b5439143804350434031 1 7 (-80265105305746) box27679_6_gram17 box27679_6_gram20
private theorem box27679_6_gram16_checked : box27679_6_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram16_run box27679_6_gram16_left_eq box27679_6_gram16_right_eq box27679_6_gram17_checked box27679_6_gram20_checked

def box27679_6_gram14 : Tree 12 := .split 0 0x0 3 4 (105676029396977) box27679_6_gram15 box27679_6_gram16
private theorem box27679_6_gram14_checked : box27679_6_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram14_run box27679_6_gram14_left_eq box27679_6_gram14_right_eq box27679_6_gram15_checked box27679_6_gram16_checked

private theorem box27679_6_gram23_run : box27679_6_gram13_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram13_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram13_right

private def box27679_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram13_right 0 0 3 4 (105676029396977) false).map Grid.toRows)
private def box27679_6_gram23_left : Option (Grid 12) := box27679_6_gram23_leftRows.map Grid.ofRows
private theorem box27679_6_gram23_left_eq : splitChild? row27679Orientation.signs box27679_6_gram13_right 0 0 3 4 (105676029396977) false = box27679_6_gram23_left := by decide +kernel

private def box27679_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram13_right 0 0 3 4 (105676029396977) true).map Grid.toRows)
private def box27679_6_gram23_right : Option (Grid 12) := box27679_6_gram23_rightRows.map Grid.ofRows
private theorem box27679_6_gram23_right_eq : splitChild? row27679Orientation.signs box27679_6_gram13_right 0 0 3 4 (105676029396977) true = box27679_6_gram23_right := by decide +kernel

private def box27679_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram23_left.bind (run row27679Orientation.signs 32 0x8071805185baa8b7819398537062b7817681608185ba86b9a8b76194609464b3b593b19381939843b6435043b781954185419840b740b140b194b384b084b364b083914380437041643154314031))).map Grid.toRows)
private def box27679_6_gram24_run0 : Option (Grid 12) := box27679_6_gram24_run0Rows.map Grid.ofRows
private theorem box27679_6_gram24_run0_eq : (box27679_6_gram23_left.bind (run row27679Orientation.signs 32 0x8071805185baa8b7819398537062b7817681608185ba86b9a8b76194609464b3b593b19381939843b6435043b781954185419840b740b140b194b384b084b364b083914380437041643154314031)) = box27679_6_gram24_run0 := by decide +kernel

private def box27679_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram24_run0.bind (run row27679Orientation.signs 7 0x8071805185baa8b7819398537062))).map Grid.toRows)
private def box27679_6_gram24_run32 : Option (Grid 12) := box27679_6_gram24_run32Rows.map Grid.ofRows
private theorem box27679_6_gram24_run32_eq : (box27679_6_gram24_run0.bind (run row27679Orientation.signs 7 0x8071805185baa8b7819398537062)) = box27679_6_gram24_run32 := by decide +kernel

private theorem box27679_6_gram24_run : box27679_6_gram23_left.bind (run row27679Orientation.signs 39 0x8071805185baa8b7819398537062b7817681608185ba86b9a8b76194609464b3b593b19381939843b6435043b781954185419840b740b140b194b384b084b364b083914380437041643154314031) = box27679_6_gram24_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x8071805185baa8b7819398537062b7817681608185ba86b9a8b76194609464b3b593b19381939843b6435043b781954185419840b740b140b194b384b084b364b083914380437041643154314031 box27679_6_gram24_run0_eq (box27679_6_gram24_run32_eq)

def box27679_6_gram24 : Tree 12 := .close 39 0x8071805185baa8b7819398537062b7817681608185ba86b9a8b76194609464b3b593b19381939843b6435043b781954185419840b740b140b194b384b084b364b083914380437041643154314031
private theorem box27679_6_gram24_checked : box27679_6_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram24_run (by decide +kernel)

private def box27679_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram23_right.bind (run row27679Orientation.signs 18 0xa8b7b7818541b18481939843b643b54360439840b3846493b19361939143904380434031))).map Grid.toRows)
private def box27679_6_gram25_run0 : Option (Grid 12) := box27679_6_gram25_run0Rows.map Grid.ofRows
private theorem box27679_6_gram25_run0_eq : (box27679_6_gram23_right.bind (run row27679Orientation.signs 18 0xa8b7b7818541b18481939843b643b54360439840b3846493b19361939143904380434031)) = box27679_6_gram25_run0 := by decide +kernel

private theorem box27679_6_gram25_run : box27679_6_gram23_right.bind (run row27679Orientation.signs 18 0xa8b7b7818541b18481939843b643b54360439840b3846493b19361939143904380434031) = box27679_6_gram25_run0 :=
  box27679_6_gram25_run0_eq

private def box27679_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram25_run0 0 0 1 7 (-40131107159234) false).map Grid.toRows)
private def box27679_6_gram25_left : Option (Grid 12) := box27679_6_gram25_leftRows.map Grid.ofRows
private theorem box27679_6_gram25_left_eq : splitChild? row27679Orientation.signs box27679_6_gram25_run0 0 0 1 7 (-40131107159234) false = box27679_6_gram25_left := by decide +kernel

private def box27679_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram25_run0 0 0 1 7 (-40131107159234) true).map Grid.toRows)
private def box27679_6_gram25_right : Option (Grid 12) := box27679_6_gram25_rightRows.map Grid.ofRows
private theorem box27679_6_gram25_right_eq : splitChild? row27679Orientation.signs box27679_6_gram25_run0 0 0 1 7 (-40131107159234) true = box27679_6_gram25_right := by decide +kernel

private def box27679_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram25_left.bind (run row27679Orientation.signs 32 0x6043607276816490618086b9618581939853865398438043607285718051705186b984a776537581a49085ba7385a871b5718571a471a051534185baa175758154815081a871b571857185baa175504375a15481a871b57185baa17575a1b571a187a1757563957197417341))).map Grid.toRows)
private def box27679_6_gram26_run0 : Option (Grid 12) := box27679_6_gram26_run0Rows.map Grid.ofRows
private theorem box27679_6_gram26_run0_eq : (box27679_6_gram25_left.bind (run row27679Orientation.signs 32 0x6043607276816490618086b9618581939853865398438043607285718051705186b984a776537581a49085ba7385a871b5718571a471a051534185baa175758154815081a871b571857185baa175504375a15481a871b57185baa17575a1b571a187a1757563957197417341)) = box27679_6_gram26_run0 := by decide +kernel

private def box27679_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram26_run0.bind (run row27679Orientation.signs 22 0x6043607276816490618086b9618581939853865398438043607285718051705186b984a776537581a49085ba))).map Grid.toRows)
private def box27679_6_gram26_run32 : Option (Grid 12) := box27679_6_gram26_run32Rows.map Grid.ofRows
private theorem box27679_6_gram26_run32_eq : (box27679_6_gram26_run0.bind (run row27679Orientation.signs 22 0x6043607276816490618086b9618581939853865398438043607285718051705186b984a776537581a49085ba)) = box27679_6_gram26_run32 := by decide +kernel

private theorem box27679_6_gram26_run : box27679_6_gram25_left.bind (run row27679Orientation.signs 54 0x6043607276816490618086b9618581939853865398438043607285718051705186b984a776537581a49085ba7385a871b5718571a471a051534185baa175758154815081a871b571857185baa175504375a15481a871b57185baa17575a1b571a187a1757563957197417341) = box27679_6_gram26_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x6043607276816490618086b9618581939853865398438043607285718051705186b984a776537581a49085ba7385a871b5718571a471a051534185baa175758154815081a871b571857185baa175504375a15481a871b57185baa17575a1b571a187a1757563957197417341 box27679_6_gram26_run0_eq (box27679_6_gram26_run32_eq)

def box27679_6_gram26 : Tree 12 := .close 54 0x6043607276816490618086b9618581939853865398438043607285718051705186b984a776537581a49085ba7385a871b5718571a471a051534185baa175758154815081a871b571857185baa175504375a15481a871b57185baa17575a1b571a187a1757563957197417341
private theorem box27679_6_gram26_checked : box27679_6_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram26_run (by decide +kernel)

private def box27679_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram25_right.bind (run row27679Orientation.signs 25 0x706276b161806140861086b9b1a7b6438043604360727062b781768186b9a187b384b1748174865364539843847154717041))).map Grid.toRows)
private def box27679_6_gram27_run0 : Option (Grid 12) := box27679_6_gram27_run0Rows.map Grid.ofRows
private theorem box27679_6_gram27_run0_eq : (box27679_6_gram25_right.bind (run row27679Orientation.signs 25 0x706276b161806140861086b9b1a7b6438043604360727062b781768186b9a187b384b1748174865364539843847154717041)) = box27679_6_gram27_run0 := by decide +kernel

private theorem box27679_6_gram27_run : box27679_6_gram25_right.bind (run row27679Orientation.signs 25 0x706276b161806140861086b9b1a7b6438043604360727062b781768186b9a187b384b1748174865364539843847154717041) = box27679_6_gram27_run0 :=
  box27679_6_gram27_run0_eq

def box27679_6_gram27 : Tree 12 := .close 25 0x706276b161806140861086b9b1a7b6438043604360727062b781768186b9a187b384b1748174865364539843847154717041
private theorem box27679_6_gram27_checked : box27679_6_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram27_run (by decide +kernel)

def box27679_6_gram25 : Tree 12 := .split 18 0xa8b7b7818541b18481939843b643b54360439840b3846493b19361939143904380434031 1 7 (-40131107159234) box27679_6_gram26 box27679_6_gram27
private theorem box27679_6_gram25_checked : box27679_6_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram25_run box27679_6_gram25_left_eq box27679_6_gram25_right_eq box27679_6_gram26_checked box27679_6_gram27_checked

def box27679_6_gram23 : Tree 12 := .split 0 0x0 3 4 (105676029396977) box27679_6_gram24 box27679_6_gram25
private theorem box27679_6_gram23_checked : box27679_6_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram23_run box27679_6_gram23_left_eq box27679_6_gram23_right_eq box27679_6_gram24_checked box27679_6_gram25_checked

def box27679_6_gram13 : Tree 12 := .split 1 0xb384 1 7 (-60198106232490) box27679_6_gram14 box27679_6_gram23
private theorem box27679_6_gram13_checked : box27679_6_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram13_run box27679_6_gram13_left_eq box27679_6_gram13_right_eq box27679_6_gram14_checked box27679_6_gram23_checked

def box27679_6_gram11 : Tree 12 := .split 0 0x0 3 4 (85536448378964) box27679_6_gram12 box27679_6_gram13
private theorem box27679_6_gram11_checked : box27679_6_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram11_run box27679_6_gram11_left_eq box27679_6_gram11_right_eq box27679_6_gram12_checked box27679_6_gram13_checked

def box27679_6_gram1 : Tree 12 := .split 4 0x5493914364315431 1 7 (-100332104379002) box27679_6_gram2 box27679_6_gram11
theorem box27679_6_gram1_checked : box27679_6_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram1_run box27679_6_gram1_left_eq box27679_6_gram1_right_eq box27679_6_gram2_checked box27679_6_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
