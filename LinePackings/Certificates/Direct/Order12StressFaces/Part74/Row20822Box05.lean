module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box20822_5_start : Option (Grid 12) := box20822_5_startRows.map Grid.ofRows
private theorem box20822_5_start_eq : (some (angleStart row20822Pattern row20822Cuts (206743370393976, 207112806300908))) = box20822_5_start := by decide +kernel

private def box20822_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_5_start.bind (run row20822Orientation.signs 16 0x215340812130321021533210b39821303210b397765321533260723021303210))).map Grid.toRows)
private def box20822_5_gram0_run0 : Option (Grid 12) := box20822_5_gram0_run0Rows.map Grid.ofRows
private theorem box20822_5_gram0_run0_eq : (box20822_5_start.bind (run row20822Orientation.signs 16 0x215340812130321021533210b39821303210b397765321533260723021303210)) = box20822_5_gram0_run0 := by decide +kernel

private theorem box20822_5_gram0_run : box20822_5_start.bind (run row20822Orientation.signs 16 0x215340812130321021533210b39821303210b397765321533260723021303210) = box20822_5_gram0_run0 :=
  box20822_5_gram0_run0_eq

private def box20822_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_5_gram0_run0 0 0 1 9 (167990105648358) false).map Grid.toRows)
private def box20822_5_gram0_left : Option (Grid 12) := box20822_5_gram0_leftRows.map Grid.ofRows
private theorem box20822_5_gram0_left_eq : splitChild? row20822Orientation.signs box20822_5_gram0_run0 0 0 1 9 (167990105648358) false = box20822_5_gram0_left := by decide +kernel

private def box20822_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_5_gram0_run0 0 0 1 9 (167990105648358) true).map Grid.toRows)
private def box20822_5_gram0_right : Option (Grid 12) := box20822_5_gram0_rightRows.map Grid.ofRows
private theorem box20822_5_gram0_right_eq : splitChild? row20822Orientation.signs box20822_5_gram0_run0 0 0 1 9 (167990105648358) true = box20822_5_gram0_right := by decide +kernel

private def box20822_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_5_gram0_left.bind (run row20822Orientation.signs 32 0x632121303210619421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210))).map Grid.toRows)
private def box20822_5_gram1_run0 : Option (Grid 12) := box20822_5_gram1_run0Rows.map Grid.ofRows
private theorem box20822_5_gram1_run0_eq : (box20822_5_gram0_left.bind (run row20822Orientation.signs 32 0x632121303210619421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210)) = box20822_5_gram1_run0 := by decide +kernel

private theorem box20822_5_gram1_run : box20822_5_gram0_left.bind (run row20822Orientation.signs 32 0x632121303210619421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210) = box20822_5_gram1_run0 :=
  box20822_5_gram1_run0_eq

def box20822_5_gram1 : Tree 12 := .close 32 0x632121303210619421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210
private theorem box20822_5_gram1_checked : box20822_5_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_5_gram1_run (by decide +kernel)

private def box20822_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_5_gram0_right.bind (run row20822Orientation.signs 30 0x72536152653221303210b983b398b98321535021849021303210b398b98321536032438140818031849021303210b3988193b9832153903121303210))).map Grid.toRows)
private def box20822_5_gram2_run0 : Option (Grid 12) := box20822_5_gram2_run0Rows.map Grid.ofRows
private theorem box20822_5_gram2_run0_eq : (box20822_5_gram0_right.bind (run row20822Orientation.signs 30 0x72536152653221303210b983b398b98321535021849021303210b398b98321536032438140818031849021303210b3988193b9832153903121303210)) = box20822_5_gram2_run0 := by decide +kernel

private theorem box20822_5_gram2_run : box20822_5_gram0_right.bind (run row20822Orientation.signs 30 0x72536152653221303210b983b398b98321535021849021303210b398b98321536032438140818031849021303210b3988193b9832153903121303210) = box20822_5_gram2_run0 :=
  box20822_5_gram2_run0_eq

private def box20822_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_5_gram2_run0 0 0 1 7 (48130245967133) false).map Grid.toRows)
private def box20822_5_gram2_left : Option (Grid 12) := box20822_5_gram2_leftRows.map Grid.ofRows
private theorem box20822_5_gram2_left_eq : splitChild? row20822Orientation.signs box20822_5_gram2_run0 0 0 1 7 (48130245967133) false = box20822_5_gram2_left := by decide +kernel

private def box20822_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_5_gram2_run0 0 0 1 7 (48130245967133) true).map Grid.toRows)
private def box20822_5_gram2_right : Option (Grid 12) := box20822_5_gram2_rightRows.map Grid.ofRows
private theorem box20822_5_gram2_right_eq : splitChild? row20822Orientation.signs box20822_5_gram2_run0 0 0 1 7 (48130245967133) true = box20822_5_gram2_right := by decide +kernel

private def box20822_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_5_gram2_left.bind (run row20822Orientation.signs 32 0x87b587939762753276a192717261854154314321429092402130321061974296927621767263617276a164819271619792a6a184726376a1a971a871a27161a4a184a871a8b7a184ba71a8718490421075b8a8b7b197a1744081ba71b980864074308510b197b09797838073748187317031))).map Grid.toRows)
private def box20822_5_gram3_run0 : Option (Grid 12) := box20822_5_gram3_run0Rows.map Grid.ofRows
private theorem box20822_5_gram3_run0_eq : (box20822_5_gram2_left.bind (run row20822Orientation.signs 32 0x87b587939762753276a192717261854154314321429092402130321061974296927621767263617276a164819271619792a6a184726376a1a971a871a27161a4a184a871a8b7a184ba71a8718490421075b8a8b7b197a1744081ba71b980864074308510b197b09797838073748187317031)) = box20822_5_gram3_run0 := by decide +kernel

private def box20822_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_5_gram3_run0.bind (run row20822Orientation.signs 25 0x87b587939762753276a192717261854154314321429092402130321061974296927621767263617276a164819271619792a6))).map Grid.toRows)
private def box20822_5_gram3_run32 : Option (Grid 12) := box20822_5_gram3_run32Rows.map Grid.ofRows
private theorem box20822_5_gram3_run32_eq : (box20822_5_gram3_run0.bind (run row20822Orientation.signs 25 0x87b587939762753276a192717261854154314321429092402130321061974296927621767263617276a164819271619792a6)) = box20822_5_gram3_run32 := by decide +kernel

private theorem box20822_5_gram3_run : box20822_5_gram2_left.bind (run row20822Orientation.signs 57 0x87b587939762753276a192717261854154314321429092402130321061974296927621767263617276a164819271619792a6a184726376a1a971a871a27161a4a184a871a8b7a184ba71a8718490421075b8a8b7b197a1744081ba71b980864074308510b197b09797838073748187317031) = box20822_5_gram3_run32 :=
  run_from_eq row20822Orientation.signs 32 25 0x87b587939762753276a192717261854154314321429092402130321061974296927621767263617276a164819271619792a6a184726376a1a971a871a27161a4a184a871a8b7a184ba71a8718490421075b8a8b7b197a1744081ba71b980864074308510b197b09797838073748187317031 box20822_5_gram3_run0_eq (box20822_5_gram3_run32_eq)

def box20822_5_gram3 : Tree 12 := .close 57 0x87b587939762753276a192717261854154314321429092402130321061974296927621767263617276a164819271619792a6a184726376a1a971a871a27161a4a184a871a8b7a184ba71a8718490421075b8a8b7b197a1744081ba71b980864074308510b197b09797838073748187317031
private theorem box20822_5_gram3_checked : box20822_5_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box20822_5_gram3_run (by decide +kernel)

private def box20822_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_5_gram2_right.bind (run row20822Orientation.signs 32 0x9241423142902130321021a6a2964296927661737263617276a1a2719271729061979276a1847263613276a16481a871a8618640619792a6a184617276a1a871a27161a4a184a871a184a971a871a184a871a9b7a8b7ba71a184b193b980b398b097b9807230a8b7b097a174ba7172517031))).map Grid.toRows)
private def box20822_5_gram4_run0 : Option (Grid 12) := box20822_5_gram4_run0Rows.map Grid.ofRows
private theorem box20822_5_gram4_run0_eq : (box20822_5_gram2_right.bind (run row20822Orientation.signs 32 0x9241423142902130321021a6a2964296927661737263617276a1a2719271729061979276a1847263613276a16481a871a8618640619792a6a184617276a1a871a27161a4a184a871a184a971a871a184a871a9b7a8b7ba71a184b193b980b398b097b9807230a8b7b097a174ba7172517031)) = box20822_5_gram4_run0 := by decide +kernel

private def box20822_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_5_gram4_run0.bind (run row20822Orientation.signs 25 0x9241423142902130321021a6a2964296927661737263617276a1a2719271729061979276a1847263613276a16481a871a861))).map Grid.toRows)
private def box20822_5_gram4_run32 : Option (Grid 12) := box20822_5_gram4_run32Rows.map Grid.ofRows
private theorem box20822_5_gram4_run32_eq : (box20822_5_gram4_run0.bind (run row20822Orientation.signs 25 0x9241423142902130321021a6a2964296927661737263617276a1a2719271729061979276a1847263613276a16481a871a861)) = box20822_5_gram4_run32 := by decide +kernel

private theorem box20822_5_gram4_run : box20822_5_gram2_right.bind (run row20822Orientation.signs 57 0x9241423142902130321021a6a2964296927661737263617276a1a2719271729061979276a1847263613276a16481a871a8618640619792a6a184617276a1a871a27161a4a184a871a184a971a871a184a871a9b7a8b7ba71a184b193b980b398b097b9807230a8b7b097a174ba7172517031) = box20822_5_gram4_run32 :=
  run_from_eq row20822Orientation.signs 32 25 0x9241423142902130321021a6a2964296927661737263617276a1a2719271729061979276a1847263613276a16481a871a8618640619792a6a184617276a1a871a27161a4a184a871a184a971a871a184a871a9b7a8b7ba71a184b193b980b398b097b9807230a8b7b097a174ba7172517031 box20822_5_gram4_run0_eq (box20822_5_gram4_run32_eq)

def box20822_5_gram4 : Tree 12 := .close 57 0x9241423142902130321021a6a2964296927661737263617276a1a2719271729061979276a1847263613276a16481a871a8618640619792a6a184617276a1a871a27161a4a184a871a184a971a871a184a871a9b7a8b7ba71a184b193b980b398b097b9807230a8b7b097a174ba7172517031
private theorem box20822_5_gram4_checked : box20822_5_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box20822_5_gram4_run (by decide +kernel)

def box20822_5_gram2 : Tree 12 := .split 30 0x72536152653221303210b983b398b98321535021849021303210b398b98321536032438140818031849021303210b3988193b9832153903121303210 1 7 (48130245967133) box20822_5_gram3 box20822_5_gram4
private theorem box20822_5_gram2_checked : box20822_5_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_5_gram2_run box20822_5_gram2_left_eq box20822_5_gram2_right_eq box20822_5_gram3_checked box20822_5_gram4_checked

def box20822_5_gram0 : Tree 12 := .split 16 0x215340812130321021533210b39821303210b397765321533260723021303210 1 9 (167990105648358) box20822_5_gram1 box20822_5_gram2
private theorem box20822_5_gram0_checked : box20822_5_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_5_start = true :=
  Tree.checkToFrom_split_eq box20822_5_gram0_run box20822_5_gram0_left_eq box20822_5_gram0_right_eq box20822_5_gram1_checked box20822_5_gram2_checked

def box20822_5 : CoherenceTree 12 := .box box20822_5_gram0

theorem box20822_5_checked : box20822_5.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box20822_5_gram0)
    box20822_5_start_eq box20822_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
