module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9445 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9445_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9445Pattern row9445Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box9445_3_start : Option (Grid 12) := box9445_3_startRows.map Grid.ofRows
private theorem box9445_3_start_eq : (some (angleStart row9445Pattern row9445Cuts (207482242207841, 208221114021707))) = box9445_3_start := by decide +kernel

private def box9445_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_start.bind (run row9445Orientation.signs 7 0x4031431040313260967443616031))).map Grid.toRows)
private def box9445_3_gram0_run0 : Option (Grid 12) := box9445_3_gram0_run0Rows.map Grid.ofRows
private theorem box9445_3_gram0_run0_eq : (box9445_3_start.bind (run row9445Orientation.signs 7 0x4031431040313260967443616031)) = box9445_3_gram0_run0 := by decide +kernel

private theorem box9445_3_gram0_run : box9445_3_start.bind (run row9445Orientation.signs 7 0x4031431040313260967443616031) = box9445_3_gram0_run0 :=
  box9445_3_gram0_run0_eq

private def box9445_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_3_gram0_run0 0 0 6 9 (-119258162221133) false).map Grid.toRows)
private def box9445_3_gram0_left : Option (Grid 12) := box9445_3_gram0_leftRows.map Grid.ofRows
private theorem box9445_3_gram0_left_eq : splitChild? row9445Orientation.signs box9445_3_gram0_run0 0 0 6 9 (-119258162221133) false = box9445_3_gram0_left := by decide +kernel

private def box9445_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_3_gram0_run0 0 0 6 9 (-119258162221133) true).map Grid.toRows)
private def box9445_3_gram0_right : Option (Grid 12) := box9445_3_gram0_rightRows.map Grid.ofRows
private theorem box9445_3_gram0_right_eq : splitChild? row9445Orientation.signs box9445_3_gram0_run0 0 0 6 9 (-119258162221133) true = box9445_3_gram0_right := by decide +kernel

private def box9445_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram0_left.bind (run row9445Orientation.signs 7 0x97b676b996b776b9963232404310))).map Grid.toRows)
private def box9445_3_gram1_run0 : Option (Grid 12) := box9445_3_gram1_run0Rows.map Grid.ofRows
private theorem box9445_3_gram1_run0_eq : (box9445_3_gram0_left.bind (run row9445Orientation.signs 7 0x97b676b996b776b9963232404310)) = box9445_3_gram1_run0 := by decide +kernel

private theorem box9445_3_gram1_run : box9445_3_gram0_left.bind (run row9445Orientation.signs 7 0x97b676b996b776b9963232404310) = box9445_3_gram1_run0 :=
  box9445_3_gram1_run0_eq

def box9445_3_gram1 : Tree 12 := .close 7 0x97b676b996b776b9963232404310
private theorem box9445_3_gram1_checked : box9445_3_gram1.checkToFrom row9445Orientation.signs (fun _ => false) box9445_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box9445_3_gram1_run (by decide +kernel)

private def box9445_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram0_right.bind (run row9445Orientation.signs 9 0x324043104031214043104031431040314310))).map Grid.toRows)
private def box9445_3_gram2_run0 : Option (Grid 12) := box9445_3_gram2_run0Rows.map Grid.ofRows
private theorem box9445_3_gram2_run0_eq : (box9445_3_gram0_right.bind (run row9445Orientation.signs 9 0x324043104031214043104031431040314310)) = box9445_3_gram2_run0 := by decide +kernel

private theorem box9445_3_gram2_run : box9445_3_gram0_right.bind (run row9445Orientation.signs 9 0x324043104031214043104031431040314310) = box9445_3_gram2_run0 :=
  box9445_3_gram2_run0_eq

private def box9445_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_3_gram2_run0 0 0 6 9 (-85512893274144) false).map Grid.toRows)
private def box9445_3_gram2_left : Option (Grid 12) := box9445_3_gram2_leftRows.map Grid.ofRows
private theorem box9445_3_gram2_left_eq : splitChild? row9445Orientation.signs box9445_3_gram2_run0 0 0 6 9 (-85512893274144) false = box9445_3_gram2_left := by decide +kernel

private def box9445_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_3_gram2_run0 0 0 6 9 (-85512893274144) true).map Grid.toRows)
private def box9445_3_gram2_right : Option (Grid 12) := box9445_3_gram2_rightRows.map Grid.ofRows
private theorem box9445_3_gram2_right_eq : splitChild? row9445Orientation.signs box9445_3_gram2_run0 0 0 6 9 (-85512893274144) true = box9445_3_gram2_right := by decide +kernel

private def box9445_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram2_left.bind (run row9445Orientation.signs 32 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163216361324031213043103210b398639893b7b3764376617471632163403121303210b398639893b7b376437621767263716376b974b9a9b8b3986398b4969864))).map Grid.toRows)
private def box9445_3_gram3_run0 : Option (Grid 12) := box9445_3_gram3_run0Rows.map Grid.ofRows
private theorem box9445_3_gram3_run0_eq : (box9445_3_gram2_left.bind (run row9445Orientation.signs 32 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163216361324031213043103210b398639893b7b3764376617471632163403121303210b398639893b7b376437621767263716376b974b9a9b8b3986398b4969864)) = box9445_3_gram3_run0 := by decide +kernel

private def box9445_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram3_run0.bind (run row9445Orientation.signs 32 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163))).map Grid.toRows)
private def box9445_3_gram3_run32 : Option (Grid 12) := box9445_3_gram3_run32Rows.map Grid.ofRows
private theorem box9445_3_gram3_run32_eq : (box9445_3_gram3_run0.bind (run row9445Orientation.signs 32 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163)) = box9445_3_gram3_run32 := by decide +kernel

private def box9445_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram3_run32.bind (run row9445Orientation.signs 14 0x219772b69286b2a592a5a2958295a274986491647164829392634263))).map Grid.toRows)
private def box9445_3_gram3_run64 : Option (Grid 12) := box9445_3_gram3_run64Rows.map Grid.ofRows
private theorem box9445_3_gram3_run64_eq : (box9445_3_gram3_run32.bind (run row9445Orientation.signs 14 0x219772b69286b2a592a5a2958295a274986491647164829392634263)) = box9445_3_gram3_run64 := by decide +kernel

private theorem box9445_3_gram3_run : box9445_3_gram2_left.bind (run row9445Orientation.signs 78 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163216361324031213043103210b398639893b7b3764376617471632163403121303210b398639893b7b376437621767263716376b974b9a9b8b3986398b4969864) = box9445_3_gram3_run64 :=
  run_from_eq row9445Orientation.signs 32 46 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163216361324031213043103210b398639893b7b3764376617471632163403121303210b398639893b7b376437621767263716376b974b9a9b8b3986398b4969864 box9445_3_gram3_run0_eq (run_from_eq row9445Orientation.signs 32 14 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163 box9445_3_gram3_run32_eq (box9445_3_gram3_run64_eq))

def box9445_3_gram3 : Tree 12 := .close 78 0x219772b69286b2a592a5a2958295a274986491647164829392634263916371639632613272613261632143212130321085bab59892a5a295a27461747463926372634263716321636132726121304310321085ba639893b761747163216361324031213043103210b398639893b7b3764376617471632163403121303210b398639893b7b376437621767263716376b974b9a9b8b3986398b4969864
private theorem box9445_3_gram3_checked : box9445_3_gram3.checkToFrom row9445Orientation.signs (fun _ => false) box9445_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box9445_3_gram3_run (by decide +kernel)

private def box9445_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram2_right.bind (run row9445Orientation.signs 32 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b8968796b3764376967498647263716321634031324021304310321074b9b398639893b7b496b3764376967421634031324074b9b3986398b4969376437676949864))).map Grid.toRows)
private def box9445_3_gram4_run0 : Option (Grid 12) := box9445_3_gram4_run0Rows.map Grid.ofRows
private theorem box9445_3_gram4_run0_eq : (box9445_3_gram2_right.bind (run row9445Orientation.signs 32 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b8968796b3764376967498647263716321634031324021304310321074b9b398639893b7b496b3764376967421634031324074b9b3986398b4969376437676949864)) = box9445_3_gram4_run0 := by decide +kernel

private def box9445_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram4_run0.bind (run row9445Orientation.signs 32 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b896))).map Grid.toRows)
private def box9445_3_gram4_run32 : Option (Grid 12) := box9445_3_gram4_run32Rows.map Grid.ofRows
private theorem box9445_3_gram4_run32_eq : (box9445_3_gram4_run0.bind (run row9445Orientation.signs 32 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b896)) = box9445_3_gram4_run32 := by decide +kernel

private def box9445_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_3_gram4_run32.bind (run row9445Orientation.signs 17 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130))).map Grid.toRows)
private def box9445_3_gram4_run64 : Option (Grid 12) := box9445_3_gram4_run64Rows.map Grid.ofRows
private theorem box9445_3_gram4_run64_eq : (box9445_3_gram4_run32.bind (run row9445Orientation.signs 17 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130)) = box9445_3_gram4_run64 := by decide +kernel

private theorem box9445_3_gram4_run : box9445_3_gram2_right.bind (run row9445Orientation.signs 81 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b8968796b3764376967498647263716321634031324021304310321074b9b398639893b7b496b3764376967421634031324074b9b3986398b4969376437676949864) = box9445_3_gram4_run64 :=
  run_from_eq row9445Orientation.signs 32 49 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b8968796b3764376967498647263716321634031324021304310321074b9b398639893b7b496b3764376967421634031324074b9b3986398b4969376437676949864 box9445_3_gram4_run0_eq (run_from_eq row9445Orientation.signs 32 17 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b896 box9445_3_gram4_run32_eq (box9445_3_gram4_run64_eq))

def box9445_3_gram4 : Tree 12 := .close 81 0xa174a483a183718381434382a3724372a17271428732813242717261428082402130321087b972a8a38742b68296b276b2a592a5a295a274a17461749864926372634263716321638143613272614031824021304310321087b9a9b8639893b7b8968796b3764376967498647263716321634031324021304310321074b9b398639893b7b496b3764376967421634031324074b9b3986398b4969376437676949864
private theorem box9445_3_gram4_checked : box9445_3_gram4.checkToFrom row9445Orientation.signs (fun _ => false) box9445_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box9445_3_gram4_run (by decide +kernel)

def box9445_3_gram2 : Tree 12 := .split 9 0x324043104031214043104031431040314310 6 9 (-85512893274144) box9445_3_gram3 box9445_3_gram4
private theorem box9445_3_gram2_checked : box9445_3_gram2.checkToFrom row9445Orientation.signs (fun _ => false) box9445_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box9445_3_gram2_run box9445_3_gram2_left_eq box9445_3_gram2_right_eq box9445_3_gram3_checked box9445_3_gram4_checked

def box9445_3_gram0 : Tree 12 := .split 7 0x4031431040313260967443616031 6 9 (-119258162221133) box9445_3_gram1 box9445_3_gram2
private theorem box9445_3_gram0_checked : box9445_3_gram0.checkToFrom row9445Orientation.signs (fun _ => false) box9445_3_start = true :=
  Tree.checkToFrom_split_eq box9445_3_gram0_run box9445_3_gram0_left_eq box9445_3_gram0_right_eq box9445_3_gram1_checked box9445_3_gram2_checked

def box9445_3 : CoherenceTree 12 := .box box9445_3_gram0

theorem box9445_3_checked : box9445_3.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9445Pattern) (s := row9445Orientation.signs) (cuts := row9445Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box9445_3_gram0)
    box9445_3_start_eq box9445_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
