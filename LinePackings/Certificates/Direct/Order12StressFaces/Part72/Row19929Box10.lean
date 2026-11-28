module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box19929_10_start : Option (Grid 12) := box19929_10_startRows.map Grid.ofRows
private theorem box19929_10_start_eq : (some (angleStart row19929Pattern row19929Cuts (207851678114774, 208221114021707))) = box19929_10_start := by decide +kernel

private def box19929_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_start.bind (run row19929Orientation.signs 30 0xa5322130321086b9a387b986a8b3a2b3a873b2532153321086b9a387b986a8b321532130321086b963b8a387b265a8b3b08321533251753121303210))).map Grid.toRows)
private def box19929_10_gram0_run0 : Option (Grid 12) := box19929_10_gram0_run0Rows.map Grid.ofRows
private theorem box19929_10_gram0_run0_eq : (box19929_10_start.bind (run row19929Orientation.signs 30 0xa5322130321086b9a387b986a8b3a2b3a873b2532153321086b9a387b986a8b321532130321086b963b8a387b265a8b3b08321533251753121303210)) = box19929_10_gram0_run0 := by decide +kernel

private theorem box19929_10_gram0_run : box19929_10_start.bind (run row19929Orientation.signs 30 0xa5322130321086b9a387b986a8b3a2b3a873b2532153321086b9a387b986a8b321532130321086b963b8a387b265a8b3b08321533251753121303210) = box19929_10_gram0_run0 :=
  box19929_10_gram0_run0_eq

private def box19929_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram0_run0 0 0 0 10 (-67109811713465) false).map Grid.toRows)
private def box19929_10_gram0_left : Option (Grid 12) := box19929_10_gram0_leftRows.map Grid.ofRows
private theorem box19929_10_gram0_left_eq : splitChild? row19929Orientation.signs box19929_10_gram0_run0 0 0 0 10 (-67109811713465) false = box19929_10_gram0_left := by decide +kernel

private def box19929_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram0_run0 0 0 0 10 (-67109811713465) true).map Grid.toRows)
private def box19929_10_gram0_right : Option (Grid 12) := box19929_10_gram0_rightRows.map Grid.ofRows
private theorem box19929_10_gram0_right_eq : splitChild? row19929Orientation.signs box19929_10_gram0_run0 0 0 0 10 (-67109811713465) true = box19929_10_gram0_right := by decide +kernel

private def box19929_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215361526032502121303210a387a8b3a873215365b263b221303210))).map Grid.toRows)
private def box19929_10_gram1_run0 : Option (Grid 12) := box19929_10_gram1_run0Rows.map Grid.ofRows
private theorem box19929_10_gram1_run0_eq : (box19929_10_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215361526032502121303210a387a8b3a873215365b263b221303210)) = box19929_10_gram1_run0 := by decide +kernel

private def box19929_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram1_run0.bind (run row19929Orientation.signs 21 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253))).map Grid.toRows)
private def box19929_10_gram1_run32 : Option (Grid 12) := box19929_10_gram1_run32Rows.map Grid.ofRows
private theorem box19929_10_gram1_run32_eq : (box19929_10_gram1_run0.bind (run row19929Orientation.signs 21 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253)) = box19929_10_gram1_run32 := by decide +kernel

private theorem box19929_10_gram1_run : box19929_10_gram0_left.bind (run row19929Orientation.signs 53 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215361526032502121303210a387a8b3a873215365b263b221303210) = box19929_10_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 21 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215361526032502121303210a387a8b3a873215365b263b221303210 box19929_10_gram1_run0_eq (box19929_10_gram1_run32_eq)

private def box19929_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram1_run32 0 0 0 7 (133979820964668) false).map Grid.toRows)
private def box19929_10_gram1_left : Option (Grid 12) := box19929_10_gram1_leftRows.map Grid.ofRows
private theorem box19929_10_gram1_left_eq : splitChild? row19929Orientation.signs box19929_10_gram1_run32 0 0 0 7 (133979820964668) false = box19929_10_gram1_left := by decide +kernel

private def box19929_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram1_run32 0 0 0 7 (133979820964668) true).map Grid.toRows)
private def box19929_10_gram1_right : Option (Grid 12) := box19929_10_gram1_rightRows.map Grid.ofRows
private theorem box19929_10_gram1_right_eq : splitChild? row19929Orientation.signs box19929_10_gram1_run32 0 0 0 7 (133979820964668) true = box19929_10_gram1_right := by decide +kernel

private def box19929_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram1_left.bind (run row19929Orientation.signs 12 0xa08770a3a073a8b0a387b087a870b7a880a7a87070a3a073))).map Grid.toRows)
private def box19929_10_gram2_run0 : Option (Grid 12) := box19929_10_gram2_run0Rows.map Grid.ofRows
private theorem box19929_10_gram2_run0_eq : (box19929_10_gram1_left.bind (run row19929Orientation.signs 12 0xa08770a3a073a8b0a387b087a870b7a880a7a87070a3a073)) = box19929_10_gram2_run0 := by decide +kernel

private theorem box19929_10_gram2_run : box19929_10_gram1_left.bind (run row19929Orientation.signs 12 0xa08770a3a073a8b0a387b087a870b7a880a7a87070a3a073) = box19929_10_gram2_run0 :=
  box19929_10_gram2_run0_eq

def box19929_10_gram2 : Tree 12 := .close 12 0xa08770a3a073a8b0a387b087a870b7a880a7a87070a3a073
private theorem box19929_10_gram2_checked : box19929_10_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram2_run (by decide +kernel)

private def box19929_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram1_right.bind (run row19929Orientation.signs 8 0x60b2a5b3a387b0a3a873a387a8b3a873))).map Grid.toRows)
private def box19929_10_gram3_run0 : Option (Grid 12) := box19929_10_gram3_run0Rows.map Grid.ofRows
private theorem box19929_10_gram3_run0_eq : (box19929_10_gram1_right.bind (run row19929Orientation.signs 8 0x60b2a5b3a387b0a3a873a387a8b3a873)) = box19929_10_gram3_run0 := by decide +kernel

private theorem box19929_10_gram3_run : box19929_10_gram1_right.bind (run row19929Orientation.signs 8 0x60b2a5b3a387b0a3a873a387a8b3a873) = box19929_10_gram3_run0 :=
  box19929_10_gram3_run0_eq

private def box19929_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram3_run0 0 0 0 10 (-137665462867586) false).map Grid.toRows)
private def box19929_10_gram3_left : Option (Grid 12) := box19929_10_gram3_leftRows.map Grid.ofRows
private theorem box19929_10_gram3_left_eq : splitChild? row19929Orientation.signs box19929_10_gram3_run0 0 0 0 10 (-137665462867586) false = box19929_10_gram3_left := by decide +kernel

private def box19929_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram3_run0 0 0 0 10 (-137665462867586) true).map Grid.toRows)
private def box19929_10_gram3_right : Option (Grid 12) := box19929_10_gram3_rightRows.map Grid.ofRows
private theorem box19929_10_gram3_right_eq : splitChild? row19929Orientation.signs box19929_10_gram3_run0 0 0 0 10 (-137665462867586) true = box19929_10_gram3_right := by decide +kernel

private def box19929_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram3_left.bind (run row19929Orientation.signs 4 0xa051b4a0a180a230))).map Grid.toRows)
private def box19929_10_gram4_run0 : Option (Grid 12) := box19929_10_gram4_run0Rows.map Grid.ofRows
private theorem box19929_10_gram4_run0_eq : (box19929_10_gram3_left.bind (run row19929Orientation.signs 4 0xa051b4a0a180a230)) = box19929_10_gram4_run0 := by decide +kernel

private theorem box19929_10_gram4_run : box19929_10_gram3_left.bind (run row19929Orientation.signs 4 0xa051b4a0a180a230) = box19929_10_gram4_run0 :=
  box19929_10_gram4_run0_eq

private def box19929_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram4_run0 0 0 0 7 (171100467493187) false).map Grid.toRows)
private def box19929_10_gram4_left : Option (Grid 12) := box19929_10_gram4_leftRows.map Grid.ofRows
private theorem box19929_10_gram4_left_eq : splitChild? row19929Orientation.signs box19929_10_gram4_run0 0 0 0 7 (171100467493187) false = box19929_10_gram4_left := by decide +kernel

private def box19929_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram4_run0 0 0 0 7 (171100467493187) true).map Grid.toRows)
private def box19929_10_gram4_right : Option (Grid 12) := box19929_10_gram4_rightRows.map Grid.ofRows
private theorem box19929_10_gram4_right_eq : splitChild? row19929Orientation.signs box19929_10_gram4_run0 0 0 0 7 (171100467493187) true = box19929_10_gram4_right := by decide +kernel

private def box19929_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram4_left.bind (run row19929Orientation.signs 7 0xa871a8b0a1808170b08380737130))).map Grid.toRows)
private def box19929_10_gram5_run0 : Option (Grid 12) := box19929_10_gram5_run0Rows.map Grid.ofRows
private theorem box19929_10_gram5_run0_eq : (box19929_10_gram4_left.bind (run row19929Orientation.signs 7 0xa871a8b0a1808170b08380737130)) = box19929_10_gram5_run0 := by decide +kernel

private theorem box19929_10_gram5_run : box19929_10_gram4_left.bind (run row19929Orientation.signs 7 0xa871a8b0a1808170b08380737130) = box19929_10_gram5_run0 :=
  box19929_10_gram5_run0_eq

def box19929_10_gram5 : Tree 12 := .close 7 0xa871a8b0a1808170b08380737130
private theorem box19929_10_gram5_checked : box19929_10_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram5_run (by decide +kernel)

private def box19929_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram4_right.bind (run row19929Orientation.signs 32 0x312032b9b3a892a621a6a29661a493b261b2a971a87164b092b032b0b180a1806180b940a230b0a8a387a18792a69081a971a871a8b0a180813090879174807381707130))).map Grid.toRows)
private def box19929_10_gram6_run0 : Option (Grid 12) := box19929_10_gram6_run0Rows.map Grid.ofRows
private theorem box19929_10_gram6_run0_eq : (box19929_10_gram4_right.bind (run row19929Orientation.signs 32 0x312032b9b3a892a621a6a29661a493b261b2a971a87164b092b032b0b180a1806180b940a230b0a8a387a18792a69081a971a871a8b0a180813090879174807381707130)) = box19929_10_gram6_run0 := by decide +kernel

private def box19929_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram6_run0.bind (run row19929Orientation.signs 2 0x312032b9))).map Grid.toRows)
private def box19929_10_gram6_run32 : Option (Grid 12) := box19929_10_gram6_run32Rows.map Grid.ofRows
private theorem box19929_10_gram6_run32_eq : (box19929_10_gram6_run0.bind (run row19929Orientation.signs 2 0x312032b9)) = box19929_10_gram6_run32 := by decide +kernel

private theorem box19929_10_gram6_run : box19929_10_gram4_right.bind (run row19929Orientation.signs 34 0x312032b9b3a892a621a6a29661a493b261b2a971a87164b092b032b0b180a1806180b940a230b0a8a387a18792a69081a971a871a8b0a180813090879174807381707130) = box19929_10_gram6_run32 :=
  run_from_eq row19929Orientation.signs 32 2 0x312032b9b3a892a621a6a29661a493b261b2a971a87164b092b032b0b180a1806180b940a230b0a8a387a18792a69081a971a871a8b0a180813090879174807381707130 box19929_10_gram6_run0_eq (box19929_10_gram6_run32_eq)

def box19929_10_gram6 : Tree 12 := .close 34 0x312032b9b3a892a621a6a29661a493b261b2a971a87164b092b032b0b180a1806180b940a230b0a8a387a18792a69081a971a871a8b0a180813090879174807381707130
private theorem box19929_10_gram6_checked : box19929_10_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box19929_10_gram6_run (by decide +kernel)

def box19929_10_gram4 : Tree 12 := .split 4 0xa051b4a0a180a230 0 7 (171100467493187) box19929_10_gram5 box19929_10_gram6
private theorem box19929_10_gram4_checked : box19929_10_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box19929_10_gram4_run box19929_10_gram4_left_eq box19929_10_gram4_right_eq box19929_10_gram5_checked box19929_10_gram6_checked

private theorem box19929_10_gram7_run : box19929_10_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_10_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_10_gram3_right

private def box19929_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram3_right 0 0 0 7 (171100467493187) false).map Grid.toRows)
private def box19929_10_gram7_left : Option (Grid 12) := box19929_10_gram7_leftRows.map Grid.ofRows
private theorem box19929_10_gram7_left_eq : splitChild? row19929Orientation.signs box19929_10_gram3_right 0 0 0 7 (171100467493187) false = box19929_10_gram7_left := by decide +kernel

private def box19929_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram3_right 0 0 0 7 (171100467493187) true).map Grid.toRows)
private def box19929_10_gram7_right : Option (Grid 12) := box19929_10_gram7_rightRows.map Grid.ofRows
private theorem box19929_10_gram7_right_eq : splitChild? row19929Orientation.signs box19929_10_gram3_right 0 0 0 7 (171100467493187) true = box19929_10_gram7_right := by decide +kernel

private def box19929_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram7_left.bind (run row19929Orientation.signs 12 0x60b2b0a3a3879071a8b0a870817090879174b08380737130))).map Grid.toRows)
private def box19929_10_gram8_run0 : Option (Grid 12) := box19929_10_gram8_run0Rows.map Grid.ofRows
private theorem box19929_10_gram8_run0_eq : (box19929_10_gram7_left.bind (run row19929Orientation.signs 12 0x60b2b0a3a3879071a8b0a870817090879174b08380737130)) = box19929_10_gram8_run0 := by decide +kernel

private theorem box19929_10_gram8_run : box19929_10_gram7_left.bind (run row19929Orientation.signs 12 0x60b2b0a3a3879071a8b0a870817090879174b08380737130) = box19929_10_gram8_run0 :=
  box19929_10_gram8_run0_eq

private def box19929_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram8_run0 0 0 0 10 (-102387637290526) false).map Grid.toRows)
private def box19929_10_gram8_left : Option (Grid 12) := box19929_10_gram8_leftRows.map Grid.ofRows
private theorem box19929_10_gram8_left_eq : splitChild? row19929Orientation.signs box19929_10_gram8_run0 0 0 0 10 (-102387637290526) false = box19929_10_gram8_left := by decide +kernel

private def box19929_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram8_run0 0 0 0 10 (-102387637290526) true).map Grid.toRows)
private def box19929_10_gram8_right : Option (Grid 12) := box19929_10_gram8_rightRows.map Grid.ofRows
private theorem box19929_10_gram8_right_eq : splitChild? row19929Orientation.signs box19929_10_gram8_run0 0 0 0 10 (-102387637290526) true = box19929_10_gram8_right := by decide +kernel

private def box19929_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram8_left.bind (run row19929Orientation.signs 8 0x813081a780a7a08781a3a8b0a180a870))).map Grid.toRows)
private def box19929_10_gram9_run0 : Option (Grid 12) := box19929_10_gram9_run0Rows.map Grid.ofRows
private theorem box19929_10_gram9_run0_eq : (box19929_10_gram8_left.bind (run row19929Orientation.signs 8 0x813081a780a7a08781a3a8b0a180a870)) = box19929_10_gram9_run0 := by decide +kernel

private theorem box19929_10_gram9_run : box19929_10_gram8_left.bind (run row19929Orientation.signs 8 0x813081a780a7a08781a3a8b0a180a870) = box19929_10_gram9_run0 :=
  box19929_10_gram9_run0_eq

def box19929_10_gram9 : Tree 12 := .close 8 0x813081a780a7a08781a3a8b0a180a870
private theorem box19929_10_gram9_checked : box19929_10_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram9_run (by decide +kernel)

private def box19929_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram8_right.bind (run row19929Orientation.signs 28 0x80618690618081608610816360b2b0629062927172a0a2606320631060a4647160716180617061a461a363a06480a130a38776a084a0a870))).map Grid.toRows)
private def box19929_10_gram10_run0 : Option (Grid 12) := box19929_10_gram10_run0Rows.map Grid.ofRows
private theorem box19929_10_gram10_run0_eq : (box19929_10_gram8_right.bind (run row19929Orientation.signs 28 0x80618690618081608610816360b2b0629062927172a0a2606320631060a4647160716180617061a461a363a06480a130a38776a084a0a870)) = box19929_10_gram10_run0 := by decide +kernel

private theorem box19929_10_gram10_run : box19929_10_gram8_right.bind (run row19929Orientation.signs 28 0x80618690618081608610816360b2b0629062927172a0a2606320631060a4647160716180617061a461a363a06480a130a38776a084a0a870) = box19929_10_gram10_run0 :=
  box19929_10_gram10_run0_eq

def box19929_10_gram10 : Tree 12 := .close 28 0x80618690618081608610816360b2b0629062927172a0a2606320631060a4647160716180617061a461a363a06480a130a38776a084a0a870
private theorem box19929_10_gram10_checked : box19929_10_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box19929_10_gram10_run (by decide +kernel)

def box19929_10_gram8 : Tree 12 := .split 12 0x60b2b0a3a3879071a8b0a870817090879174b08380737130 0 10 (-102387637290526) box19929_10_gram9 box19929_10_gram10
private theorem box19929_10_gram8_checked : box19929_10_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box19929_10_gram8_run box19929_10_gram8_left_eq box19929_10_gram8_right_eq box19929_10_gram9_checked box19929_10_gram10_checked

private def box19929_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram7_right.bind (run row19929Orientation.signs 8 0x64808471618081309087807381707130))).map Grid.toRows)
private def box19929_10_gram11_run0 : Option (Grid 12) := box19929_10_gram11_run0Rows.map Grid.ofRows
private theorem box19929_10_gram11_run0_eq : (box19929_10_gram7_right.bind (run row19929Orientation.signs 8 0x64808471618081309087807381707130)) = box19929_10_gram11_run0 := by decide +kernel

private theorem box19929_10_gram11_run : box19929_10_gram7_right.bind (run row19929Orientation.signs 8 0x64808471618081309087807381707130) = box19929_10_gram11_run0 :=
  box19929_10_gram11_run0_eq

private def box19929_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram11_run0 0 0 0 10 (-102387637290526) false).map Grid.toRows)
private def box19929_10_gram11_left : Option (Grid 12) := box19929_10_gram11_leftRows.map Grid.ofRows
private theorem box19929_10_gram11_left_eq : splitChild? row19929Orientation.signs box19929_10_gram11_run0 0 0 0 10 (-102387637290526) false = box19929_10_gram11_left := by decide +kernel

private def box19929_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram11_run0 0 0 0 10 (-102387637290526) true).map Grid.toRows)
private def box19929_10_gram11_right : Option (Grid 12) := box19929_10_gram11_rightRows.map Grid.ofRows
private theorem box19929_10_gram11_right_eq : splitChild? row19929Orientation.signs box19929_10_gram11_run0 0 0 0 10 (-102387637290526) true = box19929_10_gram11_right := by decide +kernel

private theorem box19929_10_gram12_run : box19929_10_gram11_left.bind (run row19929Orientation.signs 0 0x0) = box19929_10_gram11_left :=
  run_from_zero row19929Orientation.signs 0 box19929_10_gram11_left

private def box19929_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram11_left 0 0 0 7 (189660790757447) false).map Grid.toRows)
private def box19929_10_gram12_left : Option (Grid 12) := box19929_10_gram12_leftRows.map Grid.ofRows
private theorem box19929_10_gram12_left_eq : splitChild? row19929Orientation.signs box19929_10_gram11_left 0 0 0 7 (189660790757447) false = box19929_10_gram12_left := by decide +kernel

private def box19929_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram11_left 0 0 0 7 (189660790757447) true).map Grid.toRows)
private def box19929_10_gram12_right : Option (Grid 12) := box19929_10_gram12_rightRows.map Grid.ofRows
private theorem box19929_10_gram12_right_eq : splitChild? row19929Orientation.signs box19929_10_gram11_left 0 0 0 7 (189660790757447) true = box19929_10_gram12_right := by decide +kernel

private def box19929_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram12_left.bind (run row19929Orientation.signs 32 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a98386916081a871b4806480a1806180a940a230b0a8a387a18761a460b2938190814081a8718471a8b0b4a06480a180a87081309174a8b3b0a3b0838073a3707130))).map Grid.toRows)
private def box19929_10_gram13_run0 : Option (Grid 12) := box19929_10_gram13_run0Rows.map Grid.ofRows
private theorem box19929_10_gram13_run0_eq : (box19929_10_gram12_left.bind (run row19929Orientation.signs 32 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a98386916081a871b4806480a1806180a940a230b0a8a387a18761a460b2938190814081a8718471a8b0b4a06480a180a87081309174a8b3b0a3b0838073a3707130)) = box19929_10_gram13_run0 := by decide +kernel

private def box19929_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram13_run0.bind (run row19929Orientation.signs 32 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a983))).map Grid.toRows)
private def box19929_10_gram13_run32 : Option (Grid 12) := box19929_10_gram13_run32Rows.map Grid.ofRows
private theorem box19929_10_gram13_run32_eq : (box19929_10_gram13_run0.bind (run row19929Orientation.signs 32 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a983)) = box19929_10_gram13_run32 := by decide +kernel

private def box19929_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram13_run32.bind (run row19929Orientation.signs 3 0x214021304210))).map Grid.toRows)
private def box19929_10_gram13_run64 : Option (Grid 12) := box19929_10_gram13_run64Rows.map Grid.ofRows
private theorem box19929_10_gram13_run64_eq : (box19929_10_gram13_run32.bind (run row19929Orientation.signs 3 0x214021304210)) = box19929_10_gram13_run64 := by decide +kernel

private theorem box19929_10_gram13_run : box19929_10_gram12_left.bind (run row19929Orientation.signs 67 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a98386916081a871b4806480a1806180a940a230b0a8a387a18761a460b2938190814081a8718471a8b0b4a06480a180a87081309174a8b3b0a3b0838073a3707130) = box19929_10_gram13_run64 :=
  run_from_eq row19929Orientation.signs 32 35 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a98386916081a871b4806480a1806180a940a230b0a8a387a18761a460b2938190814081a8718471a8b0b4a06480a180a87081309174a8b3b0a3b0838073a3707130 box19929_10_gram13_run0_eq (run_from_eq row19929Orientation.signs 32 3 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a983 box19929_10_gram13_run32_eq (box19929_10_gram13_run64_eq))

def box19929_10_gram13 : Tree 12 := .close 67 0x214021304210321042a621a6a296409690868691908160814081a971423192b086908490b980a18091806180a23021308610321043baa38742a621a690a661a4a2b3b0a3a98386916081a871b4806480a1806180a940a230b0a8a387a18761a460b2938190814081a8718471a8b0b4a06480a180a87081309174a8b3b0a3b0838073a3707130
private theorem box19929_10_gram13_checked : box19929_10_gram13.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram13_run (by decide +kernel)

private def box19929_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram12_right.bind (run row19929Orientation.signs 24 0xa87186b94031a180b94064816081a8714371b4a09381438190818471a130813061949174b0a38073a253a37072307130))).map Grid.toRows)
private def box19929_10_gram14_run0 : Option (Grid 12) := box19929_10_gram14_run0Rows.map Grid.ofRows
private theorem box19929_10_gram14_run0_eq : (box19929_10_gram12_right.bind (run row19929Orientation.signs 24 0xa87186b94031a180b94064816081a8714371b4a09381438190818471a130813061949174b0a38073a253a37072307130)) = box19929_10_gram14_run0 := by decide +kernel

private theorem box19929_10_gram14_run : box19929_10_gram12_right.bind (run row19929Orientation.signs 24 0xa87186b94031a180b94064816081a8714371b4a09381438190818471a130813061949174b0a38073a253a37072307130) = box19929_10_gram14_run0 :=
  box19929_10_gram14_run0_eq

private def box19929_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram14_run0 0 0 0 10 (-120026550079056) false).map Grid.toRows)
private def box19929_10_gram14_left : Option (Grid 12) := box19929_10_gram14_leftRows.map Grid.ofRows
private theorem box19929_10_gram14_left_eq : splitChild? row19929Orientation.signs box19929_10_gram14_run0 0 0 0 10 (-120026550079056) false = box19929_10_gram14_left := by decide +kernel

private def box19929_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram14_run0 0 0 0 10 (-120026550079056) true).map Grid.toRows)
private def box19929_10_gram14_right : Option (Grid 12) := box19929_10_gram14_rightRows.map Grid.ofRows
private theorem box19929_10_gram14_right_eq : splitChild? row19929Orientation.signs box19929_10_gram14_run0 0 0 0 10 (-120026550079056) true = box19929_10_gram14_right := by decide +kernel

private def box19929_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram14_left.bind (run row19929Orientation.signs 32 0x916464729172617272617241423176a072402130321021a6a296429661a4609490b26172603276a16481a97192b063a072a0b980a180a230b0a8a38792a690a661a4a983a2536172a871a8b076a072a0a180a870a370a270a940))).map Grid.toRows)
private def box19929_10_gram15_run0 : Option (Grid 12) := box19929_10_gram15_run0Rows.map Grid.ofRows
private theorem box19929_10_gram15_run0_eq : (box19929_10_gram14_left.bind (run row19929Orientation.signs 32 0x916464729172617272617241423176a072402130321021a6a296429661a4609490b26172603276a16481a97192b063a072a0b980a180a230b0a8a38792a690a661a4a983a2536172a871a8b076a072a0a180a870a370a270a940)) = box19929_10_gram15_run0 := by decide +kernel

private def box19929_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram15_run0.bind (run row19929Orientation.signs 13 0x916464729172617272617241423176a072402130321021a6a296))).map Grid.toRows)
private def box19929_10_gram15_run32 : Option (Grid 12) := box19929_10_gram15_run32Rows.map Grid.ofRows
private theorem box19929_10_gram15_run32_eq : (box19929_10_gram15_run0.bind (run row19929Orientation.signs 13 0x916464729172617272617241423176a072402130321021a6a296)) = box19929_10_gram15_run32 := by decide +kernel

private theorem box19929_10_gram15_run : box19929_10_gram14_left.bind (run row19929Orientation.signs 45 0x916464729172617272617241423176a072402130321021a6a296429661a4609490b26172603276a16481a97192b063a072a0b980a180a230b0a8a38792a690a661a4a983a2536172a871a8b076a072a0a180a870a370a270a940) = box19929_10_gram15_run32 :=
  run_from_eq row19929Orientation.signs 32 13 0x916464729172617272617241423176a072402130321021a6a296429661a4609490b26172603276a16481a97192b063a072a0b980a180a230b0a8a38792a690a661a4a983a2536172a871a8b076a072a0a180a870a370a270a940 box19929_10_gram15_run0_eq (box19929_10_gram15_run32_eq)

def box19929_10_gram15 : Tree 12 := .close 45 0x916464729172617272617241423176a072402130321021a6a296429661a4609490b26172603276a16481a97192b063a072a0b980a180a230b0a8a38792a690a661a4a983a2536172a871a8b076a072a0a180a870a370a270a940
private theorem box19929_10_gram15_checked : box19929_10_gram15.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram15_run (by decide +kernel)

private def box19929_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram14_right.bind (run row19929Orientation.signs 32 0x704343727462743270327261423140317621432176a072402130321042a621a661a4a2b3b25360b2647261726081423186a076a072a032a0a180a260a2302130762086b942a6b253215361726481608186a076a072a032a0b9806180a26086b961a460b2b0626081a871b980b940a230a13061a4b0a3b4a0a180a370a130))).map Grid.toRows)
private def box19929_10_gram16_run0 : Option (Grid 12) := box19929_10_gram16_run0Rows.map Grid.ofRows
private theorem box19929_10_gram16_run0_eq : (box19929_10_gram14_right.bind (run row19929Orientation.signs 32 0x704343727462743270327261423140317621432176a072402130321042a621a661a4a2b3b25360b2647261726081423186a076a072a032a0a180a260a2302130762086b942a6b253215361726481608186a076a072a032a0b9806180a26086b961a460b2b0626081a871b980b940a230a13061a4b0a3b4a0a180a370a130)) = box19929_10_gram16_run0 := by decide +kernel

private def box19929_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram16_run0.bind (run row19929Orientation.signs 31 0x704343727462743270327261423140317621432176a072402130321042a621a661a4a2b3b25360b2647261726081423186a076a072a032a0a180a260a230))).map Grid.toRows)
private def box19929_10_gram16_run32 : Option (Grid 12) := box19929_10_gram16_run32Rows.map Grid.ofRows
private theorem box19929_10_gram16_run32_eq : (box19929_10_gram16_run0.bind (run row19929Orientation.signs 31 0x704343727462743270327261423140317621432176a072402130321042a621a661a4a2b3b25360b2647261726081423186a076a072a032a0a180a260a230)) = box19929_10_gram16_run32 := by decide +kernel

private theorem box19929_10_gram16_run : box19929_10_gram14_right.bind (run row19929Orientation.signs 63 0x704343727462743270327261423140317621432176a072402130321042a621a661a4a2b3b25360b2647261726081423186a076a072a032a0a180a260a2302130762086b942a6b253215361726481608186a076a072a032a0b9806180a26086b961a460b2b0626081a871b980b940a230a13061a4b0a3b4a0a180a370a130) = box19929_10_gram16_run32 :=
  run_from_eq row19929Orientation.signs 32 31 0x704343727462743270327261423140317621432176a072402130321042a621a661a4a2b3b25360b2647261726081423186a076a072a032a0a180a260a2302130762086b942a6b253215361726481608186a076a072a032a0b9806180a26086b961a460b2b0626081a871b980b940a230a13061a4b0a3b4a0a180a370a130 box19929_10_gram16_run0_eq (box19929_10_gram16_run32_eq)

def box19929_10_gram16 : Tree 12 := .close 63 0x704343727462743270327261423140317621432176a072402130321042a621a661a4a2b3b25360b2647261726081423186a076a072a032a0a180a260a2302130762086b942a6b253215361726481608186a076a072a032a0b9806180a26086b961a460b2b0626081a871b980b940a230a13061a4b0a3b4a0a180a370a130
private theorem box19929_10_gram16_checked : box19929_10_gram16.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box19929_10_gram16_run (by decide +kernel)

def box19929_10_gram14 : Tree 12 := .split 24 0xa87186b94031a180b94064816081a8714371b4a09381438190818471a130813061949174b0a38073a253a37072307130 0 10 (-120026550079056) box19929_10_gram15 box19929_10_gram16
private theorem box19929_10_gram14_checked : box19929_10_gram14.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram14_run box19929_10_gram14_left_eq box19929_10_gram14_right_eq box19929_10_gram15_checked box19929_10_gram16_checked

def box19929_10_gram12 : Tree 12 := .split 0 0x0 0 7 (189660790757447) box19929_10_gram13 box19929_10_gram14
private theorem box19929_10_gram12_checked : box19929_10_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box19929_10_gram12_run box19929_10_gram12_left_eq box19929_10_gram12_right_eq box19929_10_gram13_checked box19929_10_gram14_checked

private def box19929_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram11_right.bind (run row19929Orientation.signs 8 0x61a4648060b2b062608161a4b0a3a130))).map Grid.toRows)
private def box19929_10_gram17_run0 : Option (Grid 12) := box19929_10_gram17_run0Rows.map Grid.ofRows
private theorem box19929_10_gram17_run0_eq : (box19929_10_gram11_right.bind (run row19929Orientation.signs 8 0x61a4648060b2b062608161a4b0a3a130)) = box19929_10_gram17_run0 := by decide +kernel

private theorem box19929_10_gram17_run : box19929_10_gram11_right.bind (run row19929Orientation.signs 8 0x61a4648060b2b062608161a4b0a3a130) = box19929_10_gram17_run0 :=
  box19929_10_gram17_run0_eq

private def box19929_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram17_run0 0 0 0 7 (189660790757447) false).map Grid.toRows)
private def box19929_10_gram17_left : Option (Grid 12) := box19929_10_gram17_leftRows.map Grid.ofRows
private theorem box19929_10_gram17_left_eq : splitChild? row19929Orientation.signs box19929_10_gram17_run0 0 0 0 7 (189660790757447) false = box19929_10_gram17_left := by decide +kernel

private def box19929_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram17_run0 0 0 0 7 (189660790757447) true).map Grid.toRows)
private def box19929_10_gram17_right : Option (Grid 12) := box19929_10_gram17_rightRows.map Grid.ofRows
private theorem box19929_10_gram17_right_eq : splitChild? row19929Orientation.signs box19929_10_gram17_run0 0 0 0 7 (189660790757447) true = box19929_10_gram17_right := by decide +kernel

private def box19929_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram17_left.bind (run row19929Orientation.signs 32 0x30414031432143b0b4a02130321042a621a640a6a2b3b253b062608164a032a06180a260861061a460b2b062869164816081408184716180a13081309174b08380734371a3707130))).map Grid.toRows)
private def box19929_10_gram18_run0 : Option (Grid 12) := box19929_10_gram18_run0Rows.map Grid.ofRows
private theorem box19929_10_gram18_run0_eq : (box19929_10_gram17_left.bind (run row19929Orientation.signs 32 0x30414031432143b0b4a02130321042a621a640a6a2b3b253b062608164a032a06180a260861061a460b2b062869164816081408184716180a13081309174b08380734371a3707130)) = box19929_10_gram18_run0 := by decide +kernel

private def box19929_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram18_run0.bind (run row19929Orientation.signs 4 0x30414031432143b0))).map Grid.toRows)
private def box19929_10_gram18_run32 : Option (Grid 12) := box19929_10_gram18_run32Rows.map Grid.ofRows
private theorem box19929_10_gram18_run32_eq : (box19929_10_gram18_run0.bind (run row19929Orientation.signs 4 0x30414031432143b0)) = box19929_10_gram18_run32 := by decide +kernel

private theorem box19929_10_gram18_run : box19929_10_gram17_left.bind (run row19929Orientation.signs 36 0x30414031432143b0b4a02130321042a621a640a6a2b3b253b062608164a032a06180a260861061a460b2b062869164816081408184716180a13081309174b08380734371a3707130) = box19929_10_gram18_run32 :=
  run_from_eq row19929Orientation.signs 32 4 0x30414031432143b0b4a02130321042a621a640a6a2b3b253b062608164a032a06180a260861061a460b2b062869164816081408184716180a13081309174b08380734371a3707130 box19929_10_gram18_run0_eq (box19929_10_gram18_run32_eq)

def box19929_10_gram18 : Tree 12 := .close 36 0x30414031432143b0b4a02130321042a621a640a6a2b3b253b062608164a032a06180a260861061a460b2b062869164816081408184716180a13081309174b08380734371a3707130
private theorem box19929_10_gram18_checked : box19929_10_gram18.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram18_run (by decide +kernel)

private def box19929_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram17_right.bind (run row19929Orientation.signs 32 0x30414031432121304310321042a640a660a42174a2b360b2403132a072402130a38742a6a2b3b0a3a873b2534371423164a032a0a260a38742a660a460b26481438140818471a8308130a2b3b0a38073a37072307130))).map Grid.toRows)
private def box19929_10_gram19_run0 : Option (Grid 12) := box19929_10_gram19_run0Rows.map Grid.ofRows
private theorem box19929_10_gram19_run0_eq : (box19929_10_gram17_right.bind (run row19929Orientation.signs 32 0x30414031432121304310321042a640a660a42174a2b360b2403132a072402130a38742a6a2b3b0a3a873b2534371423164a032a0a260a38742a660a460b26481438140818471a8308130a2b3b0a38073a37072307130)) = box19929_10_gram19_run0 := by decide +kernel

private def box19929_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram19_run0.bind (run row19929Orientation.signs 11 0x30414031432121304310321042a640a660a42174a2b3))).map Grid.toRows)
private def box19929_10_gram19_run32 : Option (Grid 12) := box19929_10_gram19_run32Rows.map Grid.ofRows
private theorem box19929_10_gram19_run32_eq : (box19929_10_gram19_run0.bind (run row19929Orientation.signs 11 0x30414031432121304310321042a640a660a42174a2b3)) = box19929_10_gram19_run32 := by decide +kernel

private theorem box19929_10_gram19_run : box19929_10_gram17_right.bind (run row19929Orientation.signs 43 0x30414031432121304310321042a640a660a42174a2b360b2403132a072402130a38742a6a2b3b0a3a873b2534371423164a032a0a260a38742a660a460b26481438140818471a8308130a2b3b0a38073a37072307130) = box19929_10_gram19_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0x30414031432121304310321042a640a660a42174a2b360b2403132a072402130a38742a6a2b3b0a3a873b2534371423164a032a0a260a38742a660a460b26481438140818471a8308130a2b3b0a38073a37072307130 box19929_10_gram19_run0_eq (box19929_10_gram19_run32_eq)

def box19929_10_gram19 : Tree 12 := .close 43 0x30414031432121304310321042a640a660a42174a2b360b2403132a072402130a38742a6a2b3b0a3a873b2534371423164a032a0a260a38742a660a460b26481438140818471a8308130a2b3b0a38073a37072307130
private theorem box19929_10_gram19_checked : box19929_10_gram19.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box19929_10_gram19_run (by decide +kernel)

def box19929_10_gram17 : Tree 12 := .split 8 0x61a4648060b2b062608161a4b0a3a130 0 7 (189660790757447) box19929_10_gram18 box19929_10_gram19
private theorem box19929_10_gram17_checked : box19929_10_gram17.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram17_run box19929_10_gram17_left_eq box19929_10_gram17_right_eq box19929_10_gram18_checked box19929_10_gram19_checked

def box19929_10_gram11 : Tree 12 := .split 8 0x64808471618081309087807381707130 0 10 (-102387637290526) box19929_10_gram12 box19929_10_gram17
private theorem box19929_10_gram11_checked : box19929_10_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram11_run box19929_10_gram11_left_eq box19929_10_gram11_right_eq box19929_10_gram12_checked box19929_10_gram17_checked

def box19929_10_gram7 : Tree 12 := .split 0 0x0 0 7 (171100467493187) box19929_10_gram8 box19929_10_gram11
private theorem box19929_10_gram7_checked : box19929_10_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram7_run box19929_10_gram7_left_eq box19929_10_gram7_right_eq box19929_10_gram8_checked box19929_10_gram11_checked

def box19929_10_gram3 : Tree 12 := .split 8 0x60b2a5b3a387b0a3a873a387a8b3a873 0 10 (-137665462867586) box19929_10_gram4 box19929_10_gram7
private theorem box19929_10_gram3_checked : box19929_10_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram3_run box19929_10_gram3_left_eq box19929_10_gram3_right_eq box19929_10_gram4_checked box19929_10_gram7_checked

def box19929_10_gram1 : Tree 12 := .split 53 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215361526032502121303210a387a8b3a873215365b263b221303210 0 7 (133979820964668) box19929_10_gram2 box19929_10_gram3
private theorem box19929_10_gram1_checked : box19929_10_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_10_gram1_run box19929_10_gram1_left_eq box19929_10_gram1_right_eq box19929_10_gram2_checked box19929_10_gram3_checked

private def box19929_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b370a3a8736032a387a8b3a87363b2b13250213210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210))).map Grid.toRows)
private def box19929_10_gram20_run0 : Option (Grid 12) := box19929_10_gram20_run0Rows.map Grid.ofRows
private theorem box19929_10_gram20_run0_eq : (box19929_10_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b370a3a8736032a387a8b3a87363b2b13250213210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210)) = box19929_10_gram20_run0 := by decide +kernel

private def box19929_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram20_run0.bind (run row19929Orientation.signs 11 0xa387a8b370a3a8736032a387a8b3a87363b2b1325021))).map Grid.toRows)
private def box19929_10_gram20_run32 : Option (Grid 12) := box19929_10_gram20_run32Rows.map Grid.ofRows
private theorem box19929_10_gram20_run32_eq : (box19929_10_gram20_run0.bind (run row19929Orientation.signs 11 0xa387a8b370a3a8736032a387a8b3a87363b2b1325021)) = box19929_10_gram20_run32 := by decide +kernel

private theorem box19929_10_gram20_run : box19929_10_gram0_right.bind (run row19929Orientation.signs 43 0xa387a8b370a3a8736032a387a8b3a87363b2b13250213210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210) = box19929_10_gram20_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0xa387a8b370a3a8736032a387a8b3a87363b2b13250213210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210 box19929_10_gram20_run0_eq (box19929_10_gram20_run32_eq)

private def box19929_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram20_run32 0 0 0 7 (109925150088966) false).map Grid.toRows)
private def box19929_10_gram20_left : Option (Grid 12) := box19929_10_gram20_leftRows.map Grid.ofRows
private theorem box19929_10_gram20_left_eq : splitChild? row19929Orientation.signs box19929_10_gram20_run32 0 0 0 7 (109925150088966) false = box19929_10_gram20_left := by decide +kernel

private def box19929_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram20_run32 0 0 0 7 (109925150088966) true).map Grid.toRows)
private def box19929_10_gram20_right : Option (Grid 12) := box19929_10_gram20_rightRows.map Grid.ofRows
private theorem box19929_10_gram20_right_eq : splitChild? row19929Orientation.signs box19929_10_gram20_run32 0 0 0 7 (109925150088966) true = box19929_10_gram20_right := by decide +kernel

private def box19929_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram20_left.bind (run row19929Orientation.signs 31 0xb187b08742a6b740b05164b0b480b187b08760b2b051b740b187b087b051a051b740b187a153b732b051a230b487b187a08772a6a5b3a2b3847081707230))).map Grid.toRows)
private def box19929_10_gram21_run0 : Option (Grid 12) := box19929_10_gram21_run0Rows.map Grid.ofRows
private theorem box19929_10_gram21_run0_eq : (box19929_10_gram20_left.bind (run row19929Orientation.signs 31 0xb187b08742a6b740b05164b0b480b187b08760b2b051b740b187b087b051a051b740b187a153b732b051a230b487b187a08772a6a5b3a2b3847081707230)) = box19929_10_gram21_run0 := by decide +kernel

private theorem box19929_10_gram21_run : box19929_10_gram20_left.bind (run row19929Orientation.signs 31 0xb187b08742a6b740b05164b0b480b187b08760b2b051b740b187b087b051a051b740b187a153b732b051a230b487b187a08772a6a5b3a2b3847081707230) = box19929_10_gram21_run0 :=
  box19929_10_gram21_run0_eq

private def box19929_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram21_run0 0 0 0 10 (17041397569436) false).map Grid.toRows)
private def box19929_10_gram21_left : Option (Grid 12) := box19929_10_gram21_leftRows.map Grid.ofRows
private theorem box19929_10_gram21_left_eq : splitChild? row19929Orientation.signs box19929_10_gram21_run0 0 0 0 10 (17041397569436) false = box19929_10_gram21_left := by decide +kernel

private def box19929_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram21_run0 0 0 0 10 (17041397569436) true).map Grid.toRows)
private def box19929_10_gram21_right : Option (Grid 12) := box19929_10_gram21_rightRows.map Grid.ofRows
private theorem box19929_10_gram21_right_eq : splitChild? row19929Orientation.signs box19929_10_gram21_run0 0 0 0 10 (17041397569436) true = box19929_10_gram21_right := by decide +kernel

private def box19929_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram21_left.bind (run row19929Orientation.signs 12 0x7430431070bab7a840a660a443b260b2b051b4a064a0a870))).map Grid.toRows)
private def box19929_10_gram22_run0 : Option (Grid 12) := box19929_10_gram22_run0Rows.map Grid.ofRows
private theorem box19929_10_gram22_run0_eq : (box19929_10_gram21_left.bind (run row19929Orientation.signs 12 0x7430431070bab7a840a660a443b260b2b051b4a064a0a870)) = box19929_10_gram22_run0 := by decide +kernel

private theorem box19929_10_gram22_run : box19929_10_gram21_left.bind (run row19929Orientation.signs 12 0x7430431070bab7a840a660a443b260b2b051b4a064a0a870) = box19929_10_gram22_run0 :=
  box19929_10_gram22_run0_eq

def box19929_10_gram22 : Tree 12 := .close 12 0x7430431070bab7a840a660a443b260b2b051b4a064a0a870
private theorem box19929_10_gram22_checked : box19929_10_gram22.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram22_run (by decide +kernel)

private def box19929_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram21_right.bind (run row19929Orientation.signs 13 0xb25454b342b3b25343b2b43254a1b4a054a043a032a0a130a320))).map Grid.toRows)
private def box19929_10_gram23_run0 : Option (Grid 12) := box19929_10_gram23_run0Rows.map Grid.ofRows
private theorem box19929_10_gram23_run0_eq : (box19929_10_gram21_right.bind (run row19929Orientation.signs 13 0xb25454b342b3b25343b2b43254a1b4a054a043a032a0a130a320)) = box19929_10_gram23_run0 := by decide +kernel

private theorem box19929_10_gram23_run : box19929_10_gram21_right.bind (run row19929Orientation.signs 13 0xb25454b342b3b25343b2b43254a1b4a054a043a032a0a130a320) = box19929_10_gram23_run0 :=
  box19929_10_gram23_run0_eq

def box19929_10_gram23 : Tree 12 := .close 13 0xb25454b342b3b25343b2b43254a1b4a054a043a032a0a130a320
private theorem box19929_10_gram23_checked : box19929_10_gram23.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box19929_10_gram23_run (by decide +kernel)

def box19929_10_gram21 : Tree 12 := .split 31 0xb187b08742a6b740b05164b0b480b187b08760b2b051b740b187b087b051a051b740b187a153b732b051a230b487b187a08772a6a5b3a2b3847081707230 0 10 (17041397569436) box19929_10_gram22 box19929_10_gram23
private theorem box19929_10_gram21_checked : box19929_10_gram21.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box19929_10_gram21_run box19929_10_gram21_left_eq box19929_10_gram21_right_eq box19929_10_gram22_checked box19929_10_gram23_checked

private def box19929_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram20_right.bind (run row19929Orientation.signs 14 0xa5b370a3a2536480b7a8a387a87384a0a387a8b3a5b3a873a0738073))).map Grid.toRows)
private def box19929_10_gram24_run0 : Option (Grid 12) := box19929_10_gram24_run0Rows.map Grid.ofRows
private theorem box19929_10_gram24_run0_eq : (box19929_10_gram20_right.bind (run row19929Orientation.signs 14 0xa5b370a3a2536480b7a8a387a87384a0a387a8b3a5b3a873a0738073)) = box19929_10_gram24_run0 := by decide +kernel

private theorem box19929_10_gram24_run : box19929_10_gram20_right.bind (run row19929Orientation.signs 14 0xa5b370a3a2536480b7a8a387a87384a0a387a8b3a5b3a873a0738073) = box19929_10_gram24_run0 :=
  box19929_10_gram24_run0_eq

private def box19929_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram24_run0 0 0 0 10 (-10195172162408) false).map Grid.toRows)
private def box19929_10_gram24_left : Option (Grid 12) := box19929_10_gram24_leftRows.map Grid.ofRows
private theorem box19929_10_gram24_left_eq : splitChild? row19929Orientation.signs box19929_10_gram24_run0 0 0 0 10 (-10195172162408) false = box19929_10_gram24_left := by decide +kernel

private def box19929_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram24_run0 0 0 0 10 (-10195172162408) true).map Grid.toRows)
private def box19929_10_gram24_right : Option (Grid 12) := box19929_10_gram24_rightRows.map Grid.ofRows
private theorem box19929_10_gram24_right_eq : splitChild? row19929Orientation.signs box19929_10_gram24_run0 0 0 0 10 (-10195172162408) true = box19929_10_gram24_right := by decide +kernel

private theorem box19929_10_gram25_run : box19929_10_gram24_left.bind (run row19929Orientation.signs 0 0x0) = box19929_10_gram24_left :=
  run_from_zero row19929Orientation.signs 0 box19929_10_gram24_left

private def box19929_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram24_left 0 0 0 7 (150075679578617) false).map Grid.toRows)
private def box19929_10_gram25_left : Option (Grid 12) := box19929_10_gram25_leftRows.map Grid.ofRows
private theorem box19929_10_gram25_left_eq : splitChild? row19929Orientation.signs box19929_10_gram24_left 0 0 0 7 (150075679578617) false = box19929_10_gram25_left := by decide +kernel

private def box19929_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram24_left 0 0 0 7 (150075679578617) true).map Grid.toRows)
private def box19929_10_gram25_right : Option (Grid 12) := box19929_10_gram25_rightRows.map Grid.ofRows
private theorem box19929_10_gram25_right_eq : splitChild? row19929Orientation.signs box19929_10_gram24_left 0 0 0 7 (150075679578617) true = box19929_10_gram25_right := by decide +kernel

private def box19929_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram25_left.bind (run row19929Orientation.signs 15 0x40a660a4a06460b2b06264a0648060a460b2b0516480b187b08380737130))).map Grid.toRows)
private def box19929_10_gram26_run0 : Option (Grid 12) := box19929_10_gram26_run0Rows.map Grid.ofRows
private theorem box19929_10_gram26_run0_eq : (box19929_10_gram25_left.bind (run row19929Orientation.signs 15 0x40a660a4a06460b2b06264a0648060a460b2b0516480b187b08380737130)) = box19929_10_gram26_run0 := by decide +kernel

private theorem box19929_10_gram26_run : box19929_10_gram25_left.bind (run row19929Orientation.signs 15 0x40a660a4a06460b2b06264a0648060a460b2b0516480b187b08380737130) = box19929_10_gram26_run0 :=
  box19929_10_gram26_run0_eq

def box19929_10_gram26 : Tree 12 := .close 15 0x40a660a4a06460b2b06264a0648060a460b2b0516480b187b08380737130
private theorem box19929_10_gram26_checked : box19929_10_gram26.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram26_run (by decide +kernel)

private def box19929_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram25_right.bind (run row19929Orientation.signs 4 0x648084a0a0738073))).map Grid.toRows)
private def box19929_10_gram27_run0 : Option (Grid 12) := box19929_10_gram27_run0Rows.map Grid.ofRows
private theorem box19929_10_gram27_run0_eq : (box19929_10_gram25_right.bind (run row19929Orientation.signs 4 0x648084a0a0738073)) = box19929_10_gram27_run0 := by decide +kernel

private theorem box19929_10_gram27_run : box19929_10_gram25_right.bind (run row19929Orientation.signs 4 0x648084a0a0738073) = box19929_10_gram27_run0 :=
  box19929_10_gram27_run0_eq

private def box19929_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram27_run0 0 0 0 10 (-40029068044443) false).map Grid.toRows)
private def box19929_10_gram27_left : Option (Grid 12) := box19929_10_gram27_leftRows.map Grid.ofRows
private theorem box19929_10_gram27_left_eq : splitChild? row19929Orientation.signs box19929_10_gram27_run0 0 0 0 10 (-40029068044443) false = box19929_10_gram27_left := by decide +kernel

private def box19929_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_10_gram27_run0 0 0 0 10 (-40029068044443) true).map Grid.toRows)
private def box19929_10_gram27_right : Option (Grid 12) := box19929_10_gram27_rightRows.map Grid.ofRows
private theorem box19929_10_gram27_right_eq : splitChild? row19929Orientation.signs box19929_10_gram27_run0 0 0 0 10 (-40029068044443) true = box19929_10_gram27_right := by decide +kernel

private def box19929_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram27_left.bind (run row19929Orientation.signs 13 0xa341a140431040a660a464a0648060b2b051b1a5b0a343a0a130))).map Grid.toRows)
private def box19929_10_gram28_run0 : Option (Grid 12) := box19929_10_gram28_run0Rows.map Grid.ofRows
private theorem box19929_10_gram28_run0_eq : (box19929_10_gram27_left.bind (run row19929Orientation.signs 13 0xa341a140431040a660a464a0648060b2b051b1a5b0a343a0a130)) = box19929_10_gram28_run0 := by decide +kernel

private theorem box19929_10_gram28_run : box19929_10_gram27_left.bind (run row19929Orientation.signs 13 0xa341a140431040a660a464a0648060b2b051b1a5b0a343a0a130) = box19929_10_gram28_run0 :=
  box19929_10_gram28_run0_eq

def box19929_10_gram28 : Tree 12 := .close 13 0xa341a140431040a660a464a0648060b2b051b1a5b0a343a0a130
private theorem box19929_10_gram28_checked : box19929_10_gram28.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box19929_10_gram28_run (by decide +kernel)

private def box19929_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram27_right.bind (run row19929Orientation.signs 5 0xa06260a4a2b3b25353a0))).map Grid.toRows)
private def box19929_10_gram29_run0 : Option (Grid 12) := box19929_10_gram29_run0Rows.map Grid.ofRows
private theorem box19929_10_gram29_run0_eq : (box19929_10_gram27_right.bind (run row19929Orientation.signs 5 0xa06260a4a2b3b25353a0)) = box19929_10_gram29_run0 := by decide +kernel

private theorem box19929_10_gram29_run : box19929_10_gram27_right.bind (run row19929Orientation.signs 5 0xa06260a4a2b3b25353a0) = box19929_10_gram29_run0 :=
  box19929_10_gram29_run0_eq

def box19929_10_gram29 : Tree 12 := .close 5 0xa06260a4a2b3b25353a0
private theorem box19929_10_gram29_checked : box19929_10_gram29.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box19929_10_gram29_run (by decide +kernel)

def box19929_10_gram27 : Tree 12 := .split 4 0x648084a0a0738073 0 10 (-40029068044443) box19929_10_gram28 box19929_10_gram29
private theorem box19929_10_gram27_checked : box19929_10_gram27.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram27_run box19929_10_gram27_left_eq box19929_10_gram27_right_eq box19929_10_gram28_checked box19929_10_gram29_checked

def box19929_10_gram25 : Tree 12 := .split 0 0x0 0 7 (150075679578617) box19929_10_gram26 box19929_10_gram27
private theorem box19929_10_gram25_checked : box19929_10_gram25.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box19929_10_gram25_run box19929_10_gram25_left_eq box19929_10_gram25_right_eq box19929_10_gram26_checked box19929_10_gram27_checked

private def box19929_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_10_gram24_right.bind (run row19929Orientation.signs 28 0x437243626342643242717251425132517541432154a063a072a032a071302130321042a660a4a2b370a350a3b2532153543143a032a0a230))).map Grid.toRows)
private def box19929_10_gram30_run0 : Option (Grid 12) := box19929_10_gram30_run0Rows.map Grid.ofRows
private theorem box19929_10_gram30_run0_eq : (box19929_10_gram24_right.bind (run row19929Orientation.signs 28 0x437243626342643242717251425132517541432154a063a072a032a071302130321042a660a4a2b370a350a3b2532153543143a032a0a230)) = box19929_10_gram30_run0 := by decide +kernel

private theorem box19929_10_gram30_run : box19929_10_gram24_right.bind (run row19929Orientation.signs 28 0x437243626342643242717251425132517541432154a063a072a032a071302130321042a660a4a2b370a350a3b2532153543143a032a0a230) = box19929_10_gram30_run0 :=
  box19929_10_gram30_run0_eq

def box19929_10_gram30 : Tree 12 := .close 28 0x437243626342643242717251425132517541432154a063a072a032a071302130321042a660a4a2b370a350a3b2532153543143a032a0a230
private theorem box19929_10_gram30_checked : box19929_10_gram30.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box19929_10_gram30_run (by decide +kernel)

def box19929_10_gram24 : Tree 12 := .split 14 0xa5b370a3a2536480b7a8a387a87384a0a387a8b3a5b3a873a0738073 0 10 (-10195172162408) box19929_10_gram25 box19929_10_gram30
private theorem box19929_10_gram24_checked : box19929_10_gram24.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram24_run box19929_10_gram24_left_eq box19929_10_gram24_right_eq box19929_10_gram25_checked box19929_10_gram30_checked

def box19929_10_gram20 : Tree 12 := .split 43 0xa387a8b370a3a8736032a387a8b3a87363b2b13250213210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210 0 7 (109925150088966) box19929_10_gram21 box19929_10_gram24
private theorem box19929_10_gram20_checked : box19929_10_gram20.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_10_gram20_run box19929_10_gram20_left_eq box19929_10_gram20_right_eq box19929_10_gram21_checked box19929_10_gram24_checked

def box19929_10_gram0 : Tree 12 := .split 30 0xa5322130321086b9a387b986a8b3a2b3a873b2532153321086b9a387b986a8b321532130321086b963b8a387b265a8b3b08321533251753121303210 0 10 (-67109811713465) box19929_10_gram1 box19929_10_gram20
private theorem box19929_10_gram0_checked : box19929_10_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_10_start = true :=
  Tree.checkToFrom_split_eq box19929_10_gram0_run box19929_10_gram0_left_eq box19929_10_gram0_right_eq box19929_10_gram1_checked box19929_10_gram20_checked

def box19929_10 : CoherenceTree 12 := .box box19929_10_gram0

theorem box19929_10_checked : box19929_10.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box19929_10_gram0)
    box19929_10_start_eq box19929_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
