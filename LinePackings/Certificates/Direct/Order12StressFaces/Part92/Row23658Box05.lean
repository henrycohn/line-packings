module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23658_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23658Pattern row23658Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23658_5_start : Option (Grid 12) := box23658_5_startRows.map Grid.ofRows
private theorem box23658_5_start_eq : (some (angleStart row23658Pattern row23658Cuts (207112806300908, 207482242207841))) = box23658_5_start := by decide +kernel

private def box23658_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_start.bind (run row23658Orientation.signs 22 0x605250312160213032106052537150315021213032107385537121303210a587738553717351216021303210))).map Grid.toRows)
private def box23658_5_gram0_run0 : Option (Grid 12) := box23658_5_gram0_run0Rows.map Grid.ofRows
private theorem box23658_5_gram0_run0_eq : (box23658_5_start.bind (run row23658Orientation.signs 22 0x605250312160213032106052537150315021213032107385537121303210a587738553717351216021303210)) = box23658_5_gram0_run0 := by decide +kernel

private theorem box23658_5_gram0_run : box23658_5_start.bind (run row23658Orientation.signs 22 0x605250312160213032106052537150315021213032107385537121303210a587738553717351216021303210) = box23658_5_gram0_run0 :=
  box23658_5_gram0_run0_eq

private def box23658_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_5_gram0_run0 0 0 1 11 (131148141507317) false).map Grid.toRows)
private def box23658_5_gram0_left : Option (Grid 12) := box23658_5_gram0_leftRows.map Grid.ofRows
private theorem box23658_5_gram0_left_eq : splitChild? row23658Orientation.signs box23658_5_gram0_run0 0 0 1 11 (131148141507317) false = box23658_5_gram0_left := by decide +kernel

private def box23658_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_5_gram0_run0 0 0 1 11 (131148141507317) true).map Grid.toRows)
private def box23658_5_gram0_right : Option (Grid 12) := box23658_5_gram0_rightRows.map Grid.ofRows
private theorem box23658_5_gram0_right_eq : splitChild? row23658Orientation.signs box23658_5_gram0_run0 0 0 1 11 (131148141507317) true = box23658_5_gram0_right := by decide +kernel

private def box23658_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram0_left.bind (run row23658Orientation.signs 10 0x53966352539663523210539663522130321021b5))).map Grid.toRows)
private def box23658_5_gram1_run0 : Option (Grid 12) := box23658_5_gram1_run0Rows.map Grid.ofRows
private theorem box23658_5_gram1_run0_eq : (box23658_5_gram0_left.bind (run row23658Orientation.signs 10 0x53966352539663523210539663522130321021b5)) = box23658_5_gram1_run0 := by decide +kernel

private theorem box23658_5_gram1_run : box23658_5_gram0_left.bind (run row23658Orientation.signs 10 0x53966352539663523210539663522130321021b5) = box23658_5_gram1_run0 :=
  box23658_5_gram1_run0_eq

def box23658_5_gram1 : Tree 12 := .close 10 0x53966352539663523210539663522130321021b5
private theorem box23658_5_gram1_checked : box23658_5_gram1.checkToFrom row23658Orientation.signs (fun _ => false) box23658_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box23658_5_gram1_run (by decide +kernel)

private def box23658_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram0_right.bind (run row23658Orientation.signs 3 0x6352b7813210))).map Grid.toRows)
private def box23658_5_gram2_run0 : Option (Grid 12) := box23658_5_gram2_run0Rows.map Grid.ofRows
private theorem box23658_5_gram2_run0_eq : (box23658_5_gram0_right.bind (run row23658Orientation.signs 3 0x6352b7813210)) = box23658_5_gram2_run0 := by decide +kernel

private theorem box23658_5_gram2_run : box23658_5_gram0_right.bind (run row23658Orientation.signs 3 0x6352b7813210) = box23658_5_gram2_run0 :=
  box23658_5_gram2_run0_eq

private def box23658_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_5_gram2_run0 0 0 3 11 (-65391879984089) false).map Grid.toRows)
private def box23658_5_gram2_left : Option (Grid 12) := box23658_5_gram2_leftRows.map Grid.ofRows
private theorem box23658_5_gram2_left_eq : splitChild? row23658Orientation.signs box23658_5_gram2_run0 0 0 3 11 (-65391879984089) false = box23658_5_gram2_left := by decide +kernel

private def box23658_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_5_gram2_run0 0 0 3 11 (-65391879984089) true).map Grid.toRows)
private def box23658_5_gram2_right : Option (Grid 12) := box23658_5_gram2_rightRows.map Grid.ofRows
private theorem box23658_5_gram2_right_eq : splitChild? row23658Orientation.signs box23658_5_gram2_run0 0 0 3 11 (-65391879984089) true = box23658_5_gram2_right := by decide +kernel

private def box23658_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram2_left.bind (run row23658Orientation.signs 32 0x63a9a375a5b3a59363527532a671b3517351762121303210a3b8a3965396957661b571b497a4ba74a174a6939563b653b1532153a3726352b7327532a6715371b751b35173517621946021303210a3b8a287539664b561b5738571b421b4a174b6535432b13254b143b153718271b32121306310321061b571b421b4b653b132))).map Grid.toRows)
private def box23658_5_gram3_run0 : Option (Grid 12) := box23658_5_gram3_run0Rows.map Grid.ofRows
private theorem box23658_5_gram3_run0_eq : (box23658_5_gram2_left.bind (run row23658Orientation.signs 32 0x63a9a375a5b3a59363527532a671b3517351762121303210a3b8a3965396957661b571b497a4ba74a174a6939563b653b1532153a3726352b7327532a6715371b751b35173517621946021303210a3b8a287539664b561b5738571b421b4a174b6535432b13254b143b153718271b32121306310321061b571b421b4b653b132)) = box23658_5_gram3_run0 := by decide +kernel

private def box23658_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram3_run0.bind (run row23658Orientation.signs 32 0x63a9a375a5b3a59363527532a671b3517351762121303210a3b8a3965396957661b571b497a4ba74a174a6939563b653b1532153a3726352b7327532a6715371))).map Grid.toRows)
private def box23658_5_gram3_run32 : Option (Grid 12) := box23658_5_gram3_run32Rows.map Grid.ofRows
private theorem box23658_5_gram3_run32_eq : (box23658_5_gram3_run0.bind (run row23658Orientation.signs 32 0x63a9a375a5b3a59363527532a671b3517351762121303210a3b8a3965396957661b571b497a4ba74a174a6939563b653b1532153a3726352b7327532a6715371)) = box23658_5_gram3_run32 := by decide +kernel

private theorem box23658_5_gram3_run : box23658_5_gram2_left.bind (run row23658Orientation.signs 64 0x63a9a375a5b3a59363527532a671b3517351762121303210a3b8a3965396957661b571b497a4ba74a174a6939563b653b1532153a3726352b7327532a6715371b751b35173517621946021303210a3b8a287539664b561b5738571b421b4a174b6535432b13254b143b153718271b32121306310321061b571b421b4b653b132) = box23658_5_gram3_run32 :=
  run_from_eq row23658Orientation.signs 32 32 0x63a9a375a5b3a59363527532a671b3517351762121303210a3b8a3965396957661b571b497a4ba74a174a6939563b653b1532153a3726352b7327532a6715371b751b35173517621946021303210a3b8a287539664b561b5738571b421b4a174b6535432b13254b143b153718271b32121306310321061b571b421b4b653b132 box23658_5_gram3_run0_eq (box23658_5_gram3_run32_eq)

def box23658_5_gram3 : Tree 12 := .close 64 0x63a9a375a5b3a59363527532a671b3517351762121303210a3b8a3965396957661b571b497a4ba74a174a6939563b653b1532153a3726352b7327532a6715371b751b35173517621946021303210a3b8a287539664b561b5738571b421b4a174b6535432b13254b143b153718271b32121306310321061b571b421b4b653b132
private theorem box23658_5_gram3_checked : box23658_5_gram3.checkToFrom row23658Orientation.signs (fun _ => false) box23658_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23658_5_gram3_run (by decide +kernel)

private def box23658_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram2_right.bind (run row23658Orientation.signs 2 0xa3b843b2))).map Grid.toRows)
private def box23658_5_gram4_run0 : Option (Grid 12) := box23658_5_gram4_run0Rows.map Grid.ofRows
private theorem box23658_5_gram4_run0_eq : (box23658_5_gram2_right.bind (run row23658Orientation.signs 2 0xa3b843b2)) = box23658_5_gram4_run0 := by decide +kernel

private theorem box23658_5_gram4_run : box23658_5_gram2_right.bind (run row23658Orientation.signs 2 0xa3b843b2) = box23658_5_gram4_run0 :=
  box23658_5_gram4_run0_eq

private def box23658_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_5_gram4_run0 0 0 1 11 (169315191857579) false).map Grid.toRows)
private def box23658_5_gram4_left : Option (Grid 12) := box23658_5_gram4_leftRows.map Grid.ofRows
private theorem box23658_5_gram4_left_eq : splitChild? row23658Orientation.signs box23658_5_gram4_run0 0 0 1 11 (169315191857579) false = box23658_5_gram4_left := by decide +kernel

private def box23658_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_5_gram4_run0 0 0 1 11 (169315191857579) true).map Grid.toRows)
private def box23658_5_gram4_right : Option (Grid 12) := box23658_5_gram4_rightRows.map Grid.ofRows
private theorem box23658_5_gram4_right_eq : splitChild? row23658Orientation.signs box23658_5_gram4_run0 0 0 1 11 (169315191857579) true = box23658_5_gram4_right := by decide +kernel

private def box23658_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram4_left.bind (run row23658Orientation.signs 32 0x926595b392b3b953b253b9a032105396957621b497a4ba749563b253a0726352b732753253717061b7517351b05150317621946021303210539664b561b57385b96571b4a2b36472b73254325371b6217621432121306310321061b571b421b454b1b621))).map Grid.toRows)
private def box23658_5_gram5_run0 : Option (Grid 12) := box23658_5_gram5_run0Rows.map Grid.ofRows
private theorem box23658_5_gram5_run0_eq : (box23658_5_gram4_left.bind (run row23658Orientation.signs 32 0x926595b392b3b953b253b9a032105396957621b497a4ba749563b253a0726352b732753253717061b7517351b05150317621946021303210539664b561b57385b96571b4a2b36472b73254325371b6217621432121306310321061b571b421b454b1b621)) = box23658_5_gram5_run0 := by decide +kernel

private def box23658_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram5_run0.bind (run row23658Orientation.signs 18 0x926595b392b3b953b253b9a032105396957621b497a4ba749563b253a0726352b7327532))).map Grid.toRows)
private def box23658_5_gram5_run32 : Option (Grid 12) := box23658_5_gram5_run32Rows.map Grid.ofRows
private theorem box23658_5_gram5_run32_eq : (box23658_5_gram5_run0.bind (run row23658Orientation.signs 18 0x926595b392b3b953b253b9a032105396957621b497a4ba749563b253a0726352b7327532)) = box23658_5_gram5_run32 := by decide +kernel

private theorem box23658_5_gram5_run : box23658_5_gram4_left.bind (run row23658Orientation.signs 50 0x926595b392b3b953b253b9a032105396957621b497a4ba749563b253a0726352b732753253717061b7517351b05150317621946021303210539664b561b57385b96571b4a2b36472b73254325371b6217621432121306310321061b571b421b454b1b621) = box23658_5_gram5_run32 :=
  run_from_eq row23658Orientation.signs 32 18 0x926595b392b3b953b253b9a032105396957621b497a4ba749563b253a0726352b732753253717061b7517351b05150317621946021303210539664b561b57385b96571b4a2b36472b73254325371b6217621432121306310321061b571b421b454b1b621 box23658_5_gram5_run0_eq (box23658_5_gram5_run32_eq)

def box23658_5_gram5 : Tree 12 := .close 50 0x926595b392b3b953b253b9a032105396957621b497a4ba749563b253a0726352b732753253717061b7517351b05150317621946021303210539664b561b57385b96571b4a2b36472b73254325371b6217621432121306310321061b571b421b454b1b621
private theorem box23658_5_gram5_checked : box23658_5_gram5.checkToFrom row23658Orientation.signs (fun _ => false) box23658_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box23658_5_gram5_run (by decide +kernel)

private def box23658_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_5_gram4_right.bind (run row23658Orientation.signs 9 0x21b521b4b142b2412130321021b4b253b351))).map Grid.toRows)
private def box23658_5_gram6_run0 : Option (Grid 12) := box23658_5_gram6_run0Rows.map Grid.ofRows
private theorem box23658_5_gram6_run0_eq : (box23658_5_gram4_right.bind (run row23658Orientation.signs 9 0x21b521b4b142b2412130321021b4b253b351)) = box23658_5_gram6_run0 := by decide +kernel

private theorem box23658_5_gram6_run : box23658_5_gram4_right.bind (run row23658Orientation.signs 9 0x21b521b4b142b2412130321021b4b253b351) = box23658_5_gram6_run0 :=
  box23658_5_gram6_run0_eq

def box23658_5_gram6 : Tree 12 := .close 9 0x21b521b4b142b2412130321021b4b253b351
private theorem box23658_5_gram6_checked : box23658_5_gram6.checkToFrom row23658Orientation.signs (fun _ => false) box23658_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box23658_5_gram6_run (by decide +kernel)

def box23658_5_gram4 : Tree 12 := .split 2 0xa3b843b2 1 11 (169315191857579) box23658_5_gram5 box23658_5_gram6
private theorem box23658_5_gram4_checked : box23658_5_gram4.checkToFrom row23658Orientation.signs (fun _ => false) box23658_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box23658_5_gram4_run box23658_5_gram4_left_eq box23658_5_gram4_right_eq box23658_5_gram5_checked box23658_5_gram6_checked

def box23658_5_gram2 : Tree 12 := .split 3 0x6352b7813210 3 11 (-65391879984089) box23658_5_gram3 box23658_5_gram4
private theorem box23658_5_gram2_checked : box23658_5_gram2.checkToFrom row23658Orientation.signs (fun _ => false) box23658_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23658_5_gram2_run box23658_5_gram2_left_eq box23658_5_gram2_right_eq box23658_5_gram3_checked box23658_5_gram4_checked

def box23658_5_gram0 : Tree 12 := .split 22 0x605250312160213032106052537150315021213032107385537121303210a587738553717351216021303210 1 11 (131148141507317) box23658_5_gram1 box23658_5_gram2
private theorem box23658_5_gram0_checked : box23658_5_gram0.checkToFrom row23658Orientation.signs (fun _ => false) box23658_5_start = true :=
  Tree.checkToFrom_split_eq box23658_5_gram0_run box23658_5_gram0_left_eq box23658_5_gram0_right_eq box23658_5_gram1_checked box23658_5_gram2_checked

def box23658_5 : CoherenceTree 12 := .box box23658_5_gram0

theorem box23658_5_checked : box23658_5.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23658Pattern) (s := row23658Orientation.signs) (cuts := row23658Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23658_5_gram0)
    box23658_5_start_eq box23658_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
