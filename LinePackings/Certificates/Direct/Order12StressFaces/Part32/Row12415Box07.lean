module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12415_7_start : Option (Grid 12) := box12415_7_startRows.map Grid.ofRows
private theorem box12415_7_start_eq : (some (angleStart row12415Pattern row12415Cuts (206373934487043, 206743370393976))) = box12415_7_start := by decide +kernel

private def box12415_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_start.bind (run row12415Orientation.signs 32 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba64b4a9ba94ba647032708140313270b4a9ba94ba64814343817081b4a9ba6481434381b4a9a27661a481436372))).map Grid.toRows)
private def box12415_7_gram0_run0 : Option (Grid 12) := box12415_7_gram0_run0Rows.map Grid.ofRows
private theorem box12415_7_gram0_run0_eq : (box12415_7_start.bind (run row12415Orientation.signs 32 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba64b4a9ba94ba647032708140313270b4a9ba94ba64814343817081b4a9ba6481434381b4a9a27661a481436372)) = box12415_7_gram0_run0 := by decide +kernel

private def box12415_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram0_run0.bind (run row12415Orientation.signs 8 0x96bab4a9ba94ba64b4a9ba94ba64b4a9))).map Grid.toRows)
private def box12415_7_gram0_run32 : Option (Grid 12) := box12415_7_gram0_run32Rows.map Grid.ofRows
private theorem box12415_7_gram0_run32_eq : (box12415_7_gram0_run0.bind (run row12415Orientation.signs 8 0x96bab4a9ba94ba64b4a9ba94ba64b4a9)) = box12415_7_gram0_run32 := by decide +kernel

private theorem box12415_7_gram0_run : box12415_7_start.bind (run row12415Orientation.signs 40 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba64b4a9ba94ba647032708140313270b4a9ba94ba64814343817081b4a9ba6481434381b4a9a27661a481436372) = box12415_7_gram0_run32 :=
  run_from_eq row12415Orientation.signs 32 8 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba64b4a9ba94ba647032708140313270b4a9ba94ba64814343817081b4a9ba6481434381b4a9a27661a481436372 box12415_7_gram0_run0_eq (box12415_7_gram0_run32_eq)

private def box12415_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram0_run32 0 0 3 5 (-113944985933378) false).map Grid.toRows)
private def box12415_7_gram0_left : Option (Grid 12) := box12415_7_gram0_leftRows.map Grid.ofRows
private theorem box12415_7_gram0_left_eq : splitChild? row12415Orientation.signs box12415_7_gram0_run32 0 0 3 5 (-113944985933378) false = box12415_7_gram0_left := by decide +kernel

private def box12415_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram0_run32 0 0 3 5 (-113944985933378) true).map Grid.toRows)
private def box12415_7_gram0_right : Option (Grid 12) := box12415_7_gram0_rightRows.map Grid.ofRows
private theorem box12415_7_gram0_right_eq : splitChild? row12415Orientation.signs box12415_7_gram0_run32 0 0 3 5 (-113944985933378) true = box12415_7_gram0_right := by decide +kernel

private def box12415_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram0_left.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a3214021213043208710b4a953a7ba94ba64a543814376a251327032a24132414031a321213043203210b4a9ba94ba64a2414031213043203210b4a998b421a4ba94ba6463544253))).map Grid.toRows)
private def box12415_7_gram1_run0 : Option (Grid 12) := box12415_7_gram1_run0Rows.map Grid.ofRows
private theorem box12415_7_gram1_run0_eq : (box12415_7_gram0_left.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a3214021213043208710b4a953a7ba94ba64a543814376a251327032a24132414031a321213043203210b4a9ba94ba64a2414031213043203210b4a998b421a4ba94ba6463544253)) = box12415_7_gram1_run0 := by decide +kernel

private def box12415_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram1_run0.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a321402121304320))).map Grid.toRows)
private def box12415_7_gram1_run32 : Option (Grid 12) := box12415_7_gram1_run32Rows.map Grid.ofRows
private theorem box12415_7_gram1_run32_eq : (box12415_7_gram1_run0.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a321402121304320)) = box12415_7_gram1_run32 := by decide +kernel

private def box12415_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram1_run32.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031))).map Grid.toRows)
private def box12415_7_gram1_run64 : Option (Grid 12) := box12415_7_gram1_run64Rows.map Grid.ofRows
private theorem box12415_7_gram1_run64_eq : (box12415_7_gram1_run32.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031)) = box12415_7_gram1_run64 := by decide +kernel

private def box12415_7_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram1_run64.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a54381437032))).map Grid.toRows)
private def box12415_7_gram1_run96 : Option (Grid 12) := box12415_7_gram1_run96Rows.map Grid.ofRows
private theorem box12415_7_gram1_run96_eq : (box12415_7_gram1_run64.bind (run row12415Orientation.signs 32 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a54381437032)) = box12415_7_gram1_run96 := by decide +kernel

private def box12415_7_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram1_run96.bind (run row12415Orientation.signs 29 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a1))).map Grid.toRows)
private def box12415_7_gram1_run128 : Option (Grid 12) := box12415_7_gram1_run128Rows.map Grid.ofRows
private theorem box12415_7_gram1_run128_eq : (box12415_7_gram1_run96.bind (run row12415Orientation.signs 29 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a1)) = box12415_7_gram1_run128 := by decide +kernel

private theorem box12415_7_gram1_run : box12415_7_gram0_left.bind (run row12415Orientation.signs 157 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a3214021213043208710b4a953a7ba94ba64a543814376a251327032a24132414031a321213043203210b4a9ba94ba64a2414031213043203210b4a998b421a4ba94ba6463544253) = box12415_7_gram1_run128 :=
  run_from_eq row12415Orientation.signs 32 125 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a3214021213043208710b4a953a7ba94ba64a543814376a251327032a24132414031a321213043203210b4a9ba94ba64a2414031213043203210b4a998b421a4ba94ba6463544253 box12415_7_gram1_run0_eq (run_from_eq row12415Orientation.signs 32 93 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a321402121304320 box12415_7_gram1_run32_eq (run_from_eq row12415Orientation.signs 32 61 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031 box12415_7_gram1_run64_eq (run_from_eq row12415Orientation.signs 32 29 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a54381437032 box12415_7_gram1_run96_eq (box12415_7_gram1_run128_eq))))

def box12415_7_gram1 : Tree 12 := .close 157 0xa875a8b487a4ba94a5738753a543a321214021303210a8b984b9b4a953a774869875a37598b486b495a4ba94ba84a57387532153a54387a176a17681a871a8618761a2414031a32140218170214021304320612084b9b4a961a853a7a8759875a37586b495a451a4ba946084ba64748387532153a5438143703276a17081a571a24132414031a3214021817021402130432061208710b4a953a786b451a4ba94ba6487532153a54381436043513270327081a571a24132414031a32140218170214021304320a8b986b9b4a953a7987563b495a451a4ba94b384ba648753a54381436072513270327081a571a24132414031a3214021213043208710b4a953a7ba94ba64a543814376a251327032a24132414031a321213043203210b4a9ba94ba64a2414031213043203210b4a998b421a4ba94ba6463544253
private theorem box12415_7_gram1_checked : box12415_7_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_7_gram1_run (by decide +kernel)

private def box12415_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram0_right.bind (run row12415Orientation.signs 13 0xb4a9ba94ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753))).map Grid.toRows)
private def box12415_7_gram2_run0 : Option (Grid 12) := box12415_7_gram2_run0Rows.map Grid.ofRows
private theorem box12415_7_gram2_run0_eq : (box12415_7_gram0_right.bind (run row12415Orientation.signs 13 0xb4a9ba94ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753)) = box12415_7_gram2_run0 := by decide +kernel

private theorem box12415_7_gram2_run : box12415_7_gram0_right.bind (run row12415Orientation.signs 13 0xb4a9ba94ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753) = box12415_7_gram2_run0 :=
  box12415_7_gram2_run0_eq

private def box12415_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram2_run0 0 0 1 5 (115383091528045) false).map Grid.toRows)
private def box12415_7_gram2_left : Option (Grid 12) := box12415_7_gram2_leftRows.map Grid.ofRows
private theorem box12415_7_gram2_left_eq : splitChild? row12415Orientation.signs box12415_7_gram2_run0 0 0 1 5 (115383091528045) false = box12415_7_gram2_left := by decide +kernel

private def box12415_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram2_run0 0 0 1 5 (115383091528045) true).map Grid.toRows)
private def box12415_7_gram2_right : Option (Grid 12) := box12415_7_gram2_rightRows.map Grid.ofRows
private theorem box12415_7_gram2_right_eq : splitChild? row12415Orientation.signs box12415_7_gram2_run0 0 0 1 5 (115383091528045) true = box12415_7_gram2_right := by decide +kernel

private def box12415_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram2_left.bind (run row12415Orientation.signs 7 0x86b4ba946084b4a986b4ba94ba64))).map Grid.toRows)
private def box12415_7_gram3_run0 : Option (Grid 12) := box12415_7_gram3_run0Rows.map Grid.ofRows
private theorem box12415_7_gram3_run0_eq : (box12415_7_gram2_left.bind (run row12415Orientation.signs 7 0x86b4ba946084b4a986b4ba94ba64)) = box12415_7_gram3_run0 := by decide +kernel

private theorem box12415_7_gram3_run : box12415_7_gram2_left.bind (run row12415Orientation.signs 7 0x86b4ba946084b4a986b4ba94ba64) = box12415_7_gram3_run0 :=
  box12415_7_gram3_run0_eq

private def box12415_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram3_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box12415_7_gram3_left : Option (Grid 12) := box12415_7_gram3_leftRows.map Grid.ofRows
private theorem box12415_7_gram3_left_eq : splitChild? row12415Orientation.signs box12415_7_gram3_run0 0 0 3 5 (-67545793703079) false = box12415_7_gram3_left := by decide +kernel

private def box12415_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram3_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box12415_7_gram3_right : Option (Grid 12) := box12415_7_gram3_rightRows.map Grid.ofRows
private theorem box12415_7_gram3_right_eq : splitChild? row12415Orientation.signs box12415_7_gram3_run0 0 0 3 5 (-67545793703079) true = box12415_7_gram3_right := by decide +kernel

private def box12415_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram3_left.bind (run row12415Orientation.signs 1 0x4253))).map Grid.toRows)
private def box12415_7_gram4_run0 : Option (Grid 12) := box12415_7_gram4_run0Rows.map Grid.ofRows
private theorem box12415_7_gram4_run0_eq : (box12415_7_gram3_left.bind (run row12415Orientation.signs 1 0x4253)) = box12415_7_gram4_run0 := by decide +kernel

private theorem box12415_7_gram4_run : box12415_7_gram3_left.bind (run row12415Orientation.signs 1 0x4253) = box12415_7_gram4_run0 :=
  box12415_7_gram4_run0_eq

private def box12415_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram4_run0 0 0 1 5 (70459653446028) false).map Grid.toRows)
private def box12415_7_gram4_left : Option (Grid 12) := box12415_7_gram4_leftRows.map Grid.ofRows
private theorem box12415_7_gram4_left_eq : splitChild? row12415Orientation.signs box12415_7_gram4_run0 0 0 1 5 (70459653446028) false = box12415_7_gram4_left := by decide +kernel

private def box12415_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram4_run0 0 0 1 5 (70459653446028) true).map Grid.toRows)
private def box12415_7_gram4_right : Option (Grid 12) := box12415_7_gram4_rightRows.map Grid.ofRows
private theorem box12415_7_gram4_right_eq : splitChild? row12415Orientation.signs box12415_7_gram4_run0 0 0 1 5 (70459653446028) true = box12415_7_gram4_right := by decide +kernel

private def box12415_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram4_left.bind (run row12415Orientation.signs 14 0xa1757183a541879581959875817595a491a451a4a1549154a571a541))).map Grid.toRows)
private def box12415_7_gram5_run0 : Option (Grid 12) := box12415_7_gram5_run0Rows.map Grid.ofRows
private theorem box12415_7_gram5_run0_eq : (box12415_7_gram4_left.bind (run row12415Orientation.signs 14 0xa1757183a541879581959875817595a491a451a4a1549154a571a541)) = box12415_7_gram5_run0 := by decide +kernel

private theorem box12415_7_gram5_run : box12415_7_gram4_left.bind (run row12415Orientation.signs 14 0xa1757183a541879581959875817595a491a451a4a1549154a571a541) = box12415_7_gram5_run0 :=
  box12415_7_gram5_run0_eq

def box12415_7_gram5 : Tree 12 := .close 14 0xa1757183a541879581959875817595a491a451a4a1549154a571a541
private theorem box12415_7_gram5_checked : box12415_7_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12415_7_gram5_run (by decide +kernel)

private theorem box12415_7_gram6_run : box12415_7_gram4_right.bind (run row12415Orientation.signs 0 0x0) = box12415_7_gram4_right :=
  run_from_zero row12415Orientation.signs 0 box12415_7_gram4_right

private def box12415_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram4_right 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box12415_7_gram6_left : Option (Grid 12) := box12415_7_gram6_leftRows.map Grid.ofRows
private theorem box12415_7_gram6_left_eq : splitChild? row12415Orientation.signs box12415_7_gram4_right 0 0 3 5 (-90745389818229) false = box12415_7_gram6_left := by decide +kernel

private def box12415_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram4_right 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box12415_7_gram6_right : Option (Grid 12) := box12415_7_gram6_rightRows.map Grid.ofRows
private theorem box12415_7_gram6_right_eq : splitChild? row12415Orientation.signs box12415_7_gram4_right 0 0 3 5 (-90745389818229) true = box12415_7_gram6_right := by decide +kernel

private def box12415_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram6_left.bind (run row12415Orientation.signs 32 0x61a26172a16276a1a271a2612130612032106187718676857285826586b48253814376a165214321213061203210b4a9ba846584a8718271a861425121306120321084b9a875987587532153a543))).map Grid.toRows)
private def box12415_7_gram7_run0 : Option (Grid 12) := box12415_7_gram7_run0Rows.map Grid.ofRows
private theorem box12415_7_gram7_run0_eq : (box12415_7_gram6_left.bind (run row12415Orientation.signs 32 0x61a26172a16276a1a271a2612130612032106187718676857285826586b48253814376a165214321213061203210b4a9ba846584a8718271a861425121306120321084b9a875987587532153a543)) = box12415_7_gram7_run0 := by decide +kernel

private def box12415_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram7_run0.bind (run row12415Orientation.signs 7 0x61a26172a16276a1a271a2612130))).map Grid.toRows)
private def box12415_7_gram7_run32 : Option (Grid 12) := box12415_7_gram7_run32Rows.map Grid.ofRows
private theorem box12415_7_gram7_run32_eq : (box12415_7_gram7_run0.bind (run row12415Orientation.signs 7 0x61a26172a16276a1a271a2612130)) = box12415_7_gram7_run32 := by decide +kernel

private theorem box12415_7_gram7_run : box12415_7_gram6_left.bind (run row12415Orientation.signs 39 0x61a26172a16276a1a271a2612130612032106187718676857285826586b48253814376a165214321213061203210b4a9ba846584a8718271a861425121306120321084b9a875987587532153a543) = box12415_7_gram7_run32 :=
  run_from_eq row12415Orientation.signs 32 7 0x61a26172a16276a1a271a2612130612032106187718676857285826586b48253814376a165214321213061203210b4a9ba846584a8718271a861425121306120321084b9a875987587532153a543 box12415_7_gram7_run0_eq (box12415_7_gram7_run32_eq)

def box12415_7_gram7 : Tree 12 := .close 39 0x61a26172a16276a1a271a2612130612032106187718676857285826586b48253814376a165214321213061203210b4a9ba846584a8718271a861425121306120321084b9a875987587532153a543
private theorem box12415_7_gram7_checked : box12415_7_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_7_gram7_run (by decide +kernel)

private def box12415_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram6_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_7_gram8_run0 : Option (Grid 12) := box12415_7_gram8_run0Rows.map Grid.ofRows
private theorem box12415_7_gram8_run0_eq : (box12415_7_gram6_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_7_gram8_run0 := by decide +kernel

private theorem box12415_7_gram8_run : box12415_7_gram6_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_7_gram8_run0 :=
  box12415_7_gram8_run0_eq

private def box12415_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram8_run0 0 0 1 5 (92921372487036) false).map Grid.toRows)
private def box12415_7_gram8_left : Option (Grid 12) := box12415_7_gram8_leftRows.map Grid.ofRows
private theorem box12415_7_gram8_left_eq : splitChild? row12415Orientation.signs box12415_7_gram8_run0 0 0 1 5 (92921372487036) false = box12415_7_gram8_left := by decide +kernel

private def box12415_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram8_run0 0 0 1 5 (92921372487036) true).map Grid.toRows)
private def box12415_7_gram8_right : Option (Grid 12) := box12415_7_gram8_rightRows.map Grid.ofRows
private theorem box12415_7_gram8_right_eq : splitChild? row12415Orientation.signs box12415_7_gram8_run0 0 0 1 5 (92921372487036) true = box12415_7_gram8_right := by decide +kernel

private def box12415_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram8_left.bind (run row12415Orientation.signs 32 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9b4a9a875987598b495a4ba84a541403132404310a8b984b9a875987598b495a491a4a1548143a5714251a541403121304310a15491547153a571325140515031))).map Grid.toRows)
private def box12415_7_gram9_run0 : Option (Grid 12) := box12415_7_gram9_run0Rows.map Grid.ofRows
private theorem box12415_7_gram9_run0_eq : (box12415_7_gram8_left.bind (run row12415Orientation.signs 32 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9b4a9a875987598b495a4ba84a541403132404310a8b984b9a875987598b495a491a4a1548143a5714251a541403121304310a15491547153a571325140515031)) = box12415_7_gram9_run0 := by decide +kernel

private def box12415_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram9_run0.bind (run row12415Orientation.signs 32 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9))).map Grid.toRows)
private def box12415_7_gram9_run32 : Option (Grid 12) := box12415_7_gram9_run32Rows.map Grid.ofRows
private theorem box12415_7_gram9_run32_eq : (box12415_7_gram9_run0.bind (run row12415Orientation.signs 32 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9)) = box12415_7_gram9_run32 := by decide +kernel

private def box12415_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram9_run32.bind (run row12415Orientation.signs 10 0xb32121a0b340321021bab4a9b1a840a8a2b6b286))).map Grid.toRows)
private def box12415_7_gram9_run64 : Option (Grid 12) := box12415_7_gram9_run64Rows.map Grid.ofRows
private theorem box12415_7_gram9_run64_eq : (box12415_7_gram9_run32.bind (run row12415Orientation.signs 10 0xb32121a0b340321021bab4a9b1a840a8a2b6b286)) = box12415_7_gram9_run64 := by decide +kernel

private theorem box12415_7_gram9_run : box12415_7_gram8_left.bind (run row12415Orientation.signs 74 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9b4a9a875987598b495a4ba84a541403132404310a8b984b9a875987598b495a491a4a1548143a5714251a541403121304310a15491547153a571325140515031) = box12415_7_gram9_run64 :=
  run_from_eq row12415Orientation.signs 32 42 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9b4a9a875987598b495a4ba84a541403132404310a8b984b9a875987598b495a491a4a1548143a5714251a541403121304310a15491547153a571325140515031 box12415_7_gram9_run0_eq (run_from_eq row12415Orientation.signs 32 10 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9 box12415_7_gram9_run32_eq (box12415_7_gram9_run64_eq))

def box12415_7_gram9 : Tree 12 := .close 74 0xb32121a0b340321021bab4a9b1a840a8a2b6b286a086a8b486b4ba94b194ba84b384b184a08481438043b062435140314310a8b9b4a964a8b286a0864086a8b498b486b4ba94ba848271403121304310a8b984b9b4a9a875987598b495a4ba84a541403132404310a8b984b9a875987598b495a491a4a1548143a5714251a541403121304310a15491547153a571325140515031
private theorem box12415_7_gram9_checked : box12415_7_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_7_gram9_run (by decide +kernel)

private def box12415_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram8_right.bind (run row12415Orientation.signs 24 0x615261424251654165212130612032102154654342b6b2434251432121303210b3846384425143212130321021534251))).map Grid.toRows)
private def box12415_7_gram10_run0 : Option (Grid 12) := box12415_7_gram10_run0Rows.map Grid.ofRows
private theorem box12415_7_gram10_run0_eq : (box12415_7_gram8_right.bind (run row12415Orientation.signs 24 0x615261424251654165212130612032102154654342b6b2434251432121303210b3846384425143212130321021534251)) = box12415_7_gram10_run0 := by decide +kernel

private theorem box12415_7_gram10_run : box12415_7_gram8_right.bind (run row12415Orientation.signs 24 0x615261424251654165212130612032102154654342b6b2434251432121303210b3846384425143212130321021534251) = box12415_7_gram10_run0 :=
  box12415_7_gram10_run0_eq

def box12415_7_gram10 : Tree 12 := .close 24 0x615261424251654165212130612032102154654342b6b2434251432121303210b3846384425143212130321021534251
private theorem box12415_7_gram10_checked : box12415_7_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12415_7_gram10_run (by decide +kernel)

def box12415_7_gram8 : Tree 12 := .split 1 0x8753 1 5 (92921372487036) box12415_7_gram9 box12415_7_gram10
private theorem box12415_7_gram8_checked : box12415_7_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_7_gram8_run box12415_7_gram8_left_eq box12415_7_gram8_right_eq box12415_7_gram9_checked box12415_7_gram10_checked

def box12415_7_gram6 : Tree 12 := .split 0 0x0 3 5 (-90745389818229) box12415_7_gram7 box12415_7_gram8
private theorem box12415_7_gram6_checked : box12415_7_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_7_gram6_run box12415_7_gram6_left_eq box12415_7_gram6_right_eq box12415_7_gram7_checked box12415_7_gram8_checked

def box12415_7_gram4 : Tree 12 := .split 1 0x4253 1 5 (70459653446028) box12415_7_gram5 box12415_7_gram6
private theorem box12415_7_gram4_checked : box12415_7_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_7_gram4_run box12415_7_gram4_left_eq box12415_7_gram4_right_eq box12415_7_gram5_checked box12415_7_gram6_checked

private def box12415_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram3_right.bind (run row12415Orientation.signs 7 0x5387875353878753538793858753))).map Grid.toRows)
private def box12415_7_gram11_run0 : Option (Grid 12) := box12415_7_gram11_run0Rows.map Grid.ofRows
private theorem box12415_7_gram11_run0_eq : (box12415_7_gram3_right.bind (run row12415Orientation.signs 7 0x5387875353878753538793858753)) = box12415_7_gram11_run0 := by decide +kernel

private theorem box12415_7_gram11_run : box12415_7_gram3_right.bind (run row12415Orientation.signs 7 0x5387875353878753538793858753) = box12415_7_gram11_run0 :=
  box12415_7_gram11_run0_eq

private def box12415_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram11_run0 0 0 1 5 (71448823271718) false).map Grid.toRows)
private def box12415_7_gram11_left : Option (Grid 12) := box12415_7_gram11_leftRows.map Grid.ofRows
private theorem box12415_7_gram11_left_eq : splitChild? row12415Orientation.signs box12415_7_gram11_run0 0 0 1 5 (71448823271718) false = box12415_7_gram11_left := by decide +kernel

private def box12415_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram11_run0 0 0 1 5 (71448823271718) true).map Grid.toRows)
private def box12415_7_gram11_right : Option (Grid 12) := box12415_7_gram11_rightRows.map Grid.ofRows
private theorem box12415_7_gram11_right_eq : splitChild? row12415Orientation.signs box12415_7_gram11_run0 0 0 1 5 (71448823271718) true = box12415_7_gram11_right := by decide +kernel

private def box12415_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram11_left.bind (run row12415Orientation.signs 7 0x953193a5a37595a49154a571a541))).map Grid.toRows)
private def box12415_7_gram12_run0 : Option (Grid 12) := box12415_7_gram12_run0Rows.map Grid.ofRows
private theorem box12415_7_gram12_run0_eq : (box12415_7_gram11_left.bind (run row12415Orientation.signs 7 0x953193a5a37595a49154a571a541)) = box12415_7_gram12_run0 := by decide +kernel

private theorem box12415_7_gram12_run : box12415_7_gram11_left.bind (run row12415Orientation.signs 7 0x953193a5a37595a49154a571a541) = box12415_7_gram12_run0 :=
  box12415_7_gram12_run0_eq

def box12415_7_gram12 : Tree 12 := .close 7 0x953193a5a37595a49154a571a541
private theorem box12415_7_gram12_checked : box12415_7_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12415_7_gram12_run (by decide +kernel)

private def box12415_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram11_right.bind (run row12415Orientation.signs 20 0x213053876084a15487534031327053878753715370534381a5715031538781758753715353878753))).map Grid.toRows)
private def box12415_7_gram13_run0 : Option (Grid 12) := box12415_7_gram13_run0Rows.map Grid.ofRows
private theorem box12415_7_gram13_run0_eq : (box12415_7_gram11_right.bind (run row12415Orientation.signs 20 0x213053876084a15487534031327053878753715370534381a5715031538781758753715353878753)) = box12415_7_gram13_run0 := by decide +kernel

private theorem box12415_7_gram13_run : box12415_7_gram11_right.bind (run row12415Orientation.signs 20 0x213053876084a15487534031327053878753715370534381a5715031538781758753715353878753) = box12415_7_gram13_run0 :=
  box12415_7_gram13_run0_eq

private def box12415_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram13_run0 0 0 1 5 (93415957399881) false).map Grid.toRows)
private def box12415_7_gram13_left : Option (Grid 12) := box12415_7_gram13_leftRows.map Grid.ofRows
private theorem box12415_7_gram13_left_eq : splitChild? row12415Orientation.signs box12415_7_gram13_run0 0 0 1 5 (93415957399881) false = box12415_7_gram13_left := by decide +kernel

private def box12415_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram13_run0 0 0 1 5 (93415957399881) true).map Grid.toRows)
private def box12415_7_gram13_right : Option (Grid 12) := box12415_7_gram13_rightRows.map Grid.ofRows
private theorem box12415_7_gram13_right_eq : splitChild? row12415Orientation.signs box12415_7_gram13_run0 0 0 1 5 (93415957399881) true = box12415_7_gram13_right := by decide +kernel

private def box12415_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram13_left.bind (run row12415Orientation.signs 18 0xa162615265a1a571a271a26161502150652061a8a875a154718381536052a571a5415031))).map Grid.toRows)
private def box12415_7_gram14_run0 : Option (Grid 12) := box12415_7_gram14_run0Rows.map Grid.ofRows
private theorem box12415_7_gram14_run0_eq : (box12415_7_gram13_left.bind (run row12415Orientation.signs 18 0xa162615265a1a571a271a26161502150652061a8a875a154718381536052a571a5415031)) = box12415_7_gram14_run0 := by decide +kernel

private theorem box12415_7_gram14_run : box12415_7_gram13_left.bind (run row12415Orientation.signs 18 0xa162615265a1a571a271a26161502150652061a8a875a154718381536052a571a5415031) = box12415_7_gram14_run0 :=
  box12415_7_gram14_run0_eq

def box12415_7_gram14 : Tree 12 := .close 18 0xa162615265a1a571a271a26161502150652061a8a875a154718381536052a571a5415031
private theorem box12415_7_gram14_checked : box12415_7_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12415_7_gram14_run (by decide +kernel)

private def box12415_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram13_right.bind (run row12415Orientation.signs 32 0x312021a7a2b6b2a632a6728563b4ba84b384b284a354845382534253b243637276a1a871a571a2718271435142514321213061203210b39893757183815321534251))).map Grid.toRows)
private def box12415_7_gram15_run0 : Option (Grid 12) := box12415_7_gram15_run0Rows.map Grid.ofRows
private theorem box12415_7_gram15_run0_eq : (box12415_7_gram13_right.bind (run row12415Orientation.signs 32 0x312021a7a2b6b2a632a6728563b4ba84b384b284a354845382534253b243637276a1a871a571a2718271435142514321213061203210b39893757183815321534251)) = box12415_7_gram15_run0 := by decide +kernel

private def box12415_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram15_run0.bind (run row12415Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12415_7_gram15_run32 : Option (Grid 12) := box12415_7_gram15_run32Rows.map Grid.ofRows
private theorem box12415_7_gram15_run32_eq : (box12415_7_gram15_run0.bind (run row12415Orientation.signs 1 0x3120)) = box12415_7_gram15_run32 := by decide +kernel

private theorem box12415_7_gram15_run : box12415_7_gram13_right.bind (run row12415Orientation.signs 33 0x312021a7a2b6b2a632a6728563b4ba84b384b284a354845382534253b243637276a1a871a571a2718271435142514321213061203210b39893757183815321534251) = box12415_7_gram15_run32 :=
  run_from_eq row12415Orientation.signs 32 1 0x312021a7a2b6b2a632a6728563b4ba84b384b284a354845382534253b243637276a1a871a571a2718271435142514321213061203210b39893757183815321534251 box12415_7_gram15_run0_eq (box12415_7_gram15_run32_eq)

def box12415_7_gram15 : Tree 12 := .close 33 0x312021a7a2b6b2a632a6728563b4ba84b384b284a354845382534253b243637276a1a871a571a2718271435142514321213061203210b39893757183815321534251
private theorem box12415_7_gram15_checked : box12415_7_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box12415_7_gram15_run (by decide +kernel)

def box12415_7_gram13 : Tree 12 := .split 20 0x213053876084a15487534031327053878753715370534381a5715031538781758753715353878753 1 5 (93415957399881) box12415_7_gram14 box12415_7_gram15
private theorem box12415_7_gram13_checked : box12415_7_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box12415_7_gram13_run box12415_7_gram13_left_eq box12415_7_gram13_right_eq box12415_7_gram14_checked box12415_7_gram15_checked

def box12415_7_gram11 : Tree 12 := .split 7 0x5387875353878753538793858753 1 5 (71448823271718) box12415_7_gram12 box12415_7_gram13
private theorem box12415_7_gram11_checked : box12415_7_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12415_7_gram11_run box12415_7_gram11_left_eq box12415_7_gram11_right_eq box12415_7_gram12_checked box12415_7_gram13_checked

def box12415_7_gram3 : Tree 12 := .split 7 0x86b4ba946084b4a986b4ba94ba64 3 5 (-67545793703079) box12415_7_gram4 box12415_7_gram11
private theorem box12415_7_gram3_checked : box12415_7_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_7_gram3_run box12415_7_gram3_left_eq box12415_7_gram3_right_eq box12415_7_gram4_checked box12415_7_gram11_checked

private def box12415_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram2_right.bind (run row12415Orientation.signs 10 0x213032102130321086b421303210b4a92175ba94))).map Grid.toRows)
private def box12415_7_gram16_run0 : Option (Grid 12) := box12415_7_gram16_run0Rows.map Grid.ofRows
private theorem box12415_7_gram16_run0_eq : (box12415_7_gram2_right.bind (run row12415Orientation.signs 10 0x213032102130321086b421303210b4a92175ba94)) = box12415_7_gram16_run0 := by decide +kernel

private theorem box12415_7_gram16_run : box12415_7_gram2_right.bind (run row12415Orientation.signs 10 0x213032102130321086b421303210b4a92175ba94) = box12415_7_gram16_run0 :=
  box12415_7_gram16_run0_eq

private def box12415_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram16_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box12415_7_gram16_left : Option (Grid 12) := box12415_7_gram16_leftRows.map Grid.ofRows
private theorem box12415_7_gram16_left_eq : splitChild? row12415Orientation.signs box12415_7_gram16_run0 0 0 3 5 (-67545793703079) false = box12415_7_gram16_left := by decide +kernel

private def box12415_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_7_gram16_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box12415_7_gram16_right : Option (Grid 12) := box12415_7_gram16_rightRows.map Grid.ofRows
private theorem box12415_7_gram16_right_eq : splitChild? row12415Orientation.signs box12415_7_gram16_run0 0 0 3 5 (-67545793703079) true = box12415_7_gram16_right := by decide +kernel

private def box12415_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram16_left.bind (run row12415Orientation.signs 9 0x614242614251213061203210608421535132))).map Grid.toRows)
private def box12415_7_gram17_run0 : Option (Grid 12) := box12415_7_gram17_run0Rows.map Grid.ofRows
private theorem box12415_7_gram17_run0_eq : (box12415_7_gram16_left.bind (run row12415Orientation.signs 9 0x614242614251213061203210608421535132)) = box12415_7_gram17_run0 := by decide +kernel

private theorem box12415_7_gram17_run : box12415_7_gram16_left.bind (run row12415Orientation.signs 9 0x614242614251213061203210608421535132) = box12415_7_gram17_run0 :=
  box12415_7_gram17_run0_eq

def box12415_7_gram17 : Tree 12 := .close 9 0x614242614251213061203210608421535132
private theorem box12415_7_gram17_checked : box12415_7_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box12415_7_gram17_run (by decide +kernel)

private def box12415_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram16_right.bind (run row12415Orientation.signs 32 0x643242616351425165414321213063203210538742b6b28461846084875382538153215361525132b2a1408165718271a2614251654176212130612032105387b18461848753815321535132538760848753))).map Grid.toRows)
private def box12415_7_gram18_run0 : Option (Grid 12) := box12415_7_gram18_run0Rows.map Grid.ofRows
private theorem box12415_7_gram18_run0_eq : (box12415_7_gram16_right.bind (run row12415Orientation.signs 32 0x643242616351425165414321213063203210538742b6b28461846084875382538153215361525132b2a1408165718271a2614251654176212130612032105387b18461848753815321535132538760848753)) = box12415_7_gram18_run0 := by decide +kernel

private def box12415_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_7_gram18_run0.bind (run row12415Orientation.signs 9 0x643242616351425165414321213063203210))).map Grid.toRows)
private def box12415_7_gram18_run32 : Option (Grid 12) := box12415_7_gram18_run32Rows.map Grid.ofRows
private theorem box12415_7_gram18_run32_eq : (box12415_7_gram18_run0.bind (run row12415Orientation.signs 9 0x643242616351425165414321213063203210)) = box12415_7_gram18_run32 := by decide +kernel

private theorem box12415_7_gram18_run : box12415_7_gram16_right.bind (run row12415Orientation.signs 41 0x643242616351425165414321213063203210538742b6b28461846084875382538153215361525132b2a1408165718271a2614251654176212130612032105387b18461848753815321535132538760848753) = box12415_7_gram18_run32 :=
  run_from_eq row12415Orientation.signs 32 9 0x643242616351425165414321213063203210538742b6b28461846084875382538153215361525132b2a1408165718271a2614251654176212130612032105387b18461848753815321535132538760848753 box12415_7_gram18_run0_eq (box12415_7_gram18_run32_eq)

def box12415_7_gram18 : Tree 12 := .close 41 0x643242616351425165414321213063203210538742b6b28461846084875382538153215361525132b2a1408165718271a2614251654176212130612032105387b18461848753815321535132538760848753
private theorem box12415_7_gram18_checked : box12415_7_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box12415_7_gram18_run (by decide +kernel)

def box12415_7_gram16 : Tree 12 := .split 10 0x213032102130321086b421303210b4a92175ba94 3 5 (-67545793703079) box12415_7_gram17 box12415_7_gram18
private theorem box12415_7_gram16_checked : box12415_7_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_7_gram16_run box12415_7_gram16_left_eq box12415_7_gram16_right_eq box12415_7_gram17_checked box12415_7_gram18_checked

def box12415_7_gram2 : Tree 12 := .split 13 0xb4a9ba94ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753 1 5 (115383091528045) box12415_7_gram3 box12415_7_gram16
private theorem box12415_7_gram2_checked : box12415_7_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_7_gram2_run box12415_7_gram2_left_eq box12415_7_gram2_right_eq box12415_7_gram3_checked box12415_7_gram16_checked

def box12415_7_gram0 : Tree 12 := .split 40 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba64b4a9ba94ba647032708140313270b4a9ba94ba64814343817081b4a9ba6481434381b4a9a27661a481436372 3 5 (-113944985933378) box12415_7_gram1 box12415_7_gram2
private theorem box12415_7_gram0_checked : box12415_7_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_7_start = true :=
  Tree.checkToFrom_split_eq box12415_7_gram0_run box12415_7_gram0_left_eq box12415_7_gram0_right_eq box12415_7_gram1_checked box12415_7_gram2_checked

def box12415_7 : CoherenceTree 12 := .box box12415_7_gram0

theorem box12415_7_checked : box12415_7.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12415_7_gram0)
    box12415_7_start_eq box12415_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
