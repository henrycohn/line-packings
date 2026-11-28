module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box14457_1_start : Option (Grid 12) := box14457_1_startRows.map Grid.ofRows
private theorem box14457_1_start_eq : (some (angleStart row14457Pattern row14457Cuts (204157319045446, 204526754952379))) = box14457_1_start := by decide +kernel

private def box14457_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_start.bind (run row14457Orientation.signs 32 0x421040818490213081939143804332604310604360324381408184903260819391438043604360324310408184903260a8b76493804360436032b8404310b0974081ba71b0418490b19743814081a07132607230))).map Grid.toRows)
private def box14457_1_gram0_run0 : Option (Grid 12) := box14457_1_gram0_run0Rows.map Grid.ofRows
private theorem box14457_1_gram0_run0_eq : (box14457_1_start.bind (run row14457Orientation.signs 32 0x421040818490213081939143804332604310604360324381408184903260819391438043604360324310408184903260a8b76493804360436032b8404310b0974081ba71b0418490b19743814081a07132607230)) = box14457_1_gram0_run0 := by decide +kernel

private def box14457_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram0_run0.bind (run row14457Orientation.signs 10 0x4210408184902130819391438043326043106043))).map Grid.toRows)
private def box14457_1_gram0_run32 : Option (Grid 12) := box14457_1_gram0_run32Rows.map Grid.ofRows
private theorem box14457_1_gram0_run32_eq : (box14457_1_gram0_run0.bind (run row14457Orientation.signs 10 0x4210408184902130819391438043326043106043)) = box14457_1_gram0_run32 := by decide +kernel

private theorem box14457_1_gram0_run : box14457_1_start.bind (run row14457Orientation.signs 42 0x421040818490213081939143804332604310604360324381408184903260819391438043604360324310408184903260a8b76493804360436032b8404310b0974081ba71b0418490b19743814081a07132607230) = box14457_1_gram0_run32 :=
  run_from_eq row14457Orientation.signs 32 10 0x421040818490213081939143804332604310604360324381408184903260819391438043604360324310408184903260a8b76493804360436032b8404310b0974081ba71b0418490b19743814081a07132607230 box14457_1_gram0_run0_eq (box14457_1_gram0_run32_eq)

private def box14457_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_1_gram0_run32 0 0 4 7 (-120868314373111) false).map Grid.toRows)
private def box14457_1_gram0_left : Option (Grid 12) := box14457_1_gram0_leftRows.map Grid.ofRows
private theorem box14457_1_gram0_left_eq : splitChild? row14457Orientation.signs box14457_1_gram0_run32 0 0 4 7 (-120868314373111) false = box14457_1_gram0_left := by decide +kernel

private def box14457_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_1_gram0_run32 0 0 4 7 (-120868314373111) true).map Grid.toRows)
private def box14457_1_gram0_right : Option (Grid 12) := box14457_1_gram0_rightRows.map Grid.ofRows
private theorem box14457_1_gram0_right_eq : splitChild? row14457Orientation.signs box14457_1_gram0_run32 0 0 4 7 (-120868314373111) true = box14457_1_gram0_right := by decide +kernel

private def box14457_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram0_left.bind (run row14457Orientation.signs 32 0x4290421042b792762176b2858273726376a1b84061303210609861972176a18472638043603286a176a1a871a86132606130213061976094a184603276a14081a871849032606130649776a46194a184649360436032a871864074304310))).map Grid.toRows)
private def box14457_1_gram1_run0 : Option (Grid 12) := box14457_1_gram1_run0Rows.map Grid.ofRows
private theorem box14457_1_gram1_run0_eq : (box14457_1_gram0_left.bind (run row14457Orientation.signs 32 0x4290421042b792762176b2858273726376a1b84061303210609861972176a18472638043603286a176a1a871a86132606130213061976094a184603276a14081a871849032606130649776a46194a184649360436032a871864074304310)) = box14457_1_gram1_run0 := by decide +kernel

private def box14457_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram1_run0.bind (run row14457Orientation.signs 15 0x4290421042b792762176b2858273726376a1b84061303210609861972176))).map Grid.toRows)
private def box14457_1_gram1_run32 : Option (Grid 12) := box14457_1_gram1_run32Rows.map Grid.ofRows
private theorem box14457_1_gram1_run32_eq : (box14457_1_gram1_run0.bind (run row14457Orientation.signs 15 0x4290421042b792762176b2858273726376a1b84061303210609861972176)) = box14457_1_gram1_run32 := by decide +kernel

private theorem box14457_1_gram1_run : box14457_1_gram0_left.bind (run row14457Orientation.signs 47 0x4290421042b792762176b2858273726376a1b84061303210609861972176a18472638043603286a176a1a871a86132606130213061976094a184603276a14081a871849032606130649776a46194a184649360436032a871864074304310) = box14457_1_gram1_run32 :=
  run_from_eq row14457Orientation.signs 32 15 0x4290421042b792762176b2858273726376a1b84061303210609861972176a18472638043603286a176a1a871a86132606130213061976094a184603276a14081a871849032606130649776a46194a184649360436032a871864074304310 box14457_1_gram1_run0_eq (box14457_1_gram1_run32_eq)

def box14457_1_gram1 : Tree 12 := .close 47 0x4290421042b792762176b2858273726376a1b84061303210609861972176a18472638043603286a176a1a871a86132606130213061976094a184603276a14081a871849032606130649776a46194a184649360436032a871864074304310
private theorem box14457_1_gram1_checked : box14457_1_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box14457_1_gram1_run (by decide +kernel)

private def box14457_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram0_right.bind (run row14457Orientation.signs 32 0x4281213082b58193748391433260b840431060324081a8718490804360433260431043814081a18481939143804360436032438143104081a871849032606493819391438043604343814310))).map Grid.toRows)
private def box14457_1_gram2_run0 : Option (Grid 12) := box14457_1_gram2_run0Rows.map Grid.ofRows
private theorem box14457_1_gram2_run0_eq : (box14457_1_gram0_right.bind (run row14457Orientation.signs 32 0x4281213082b58193748391433260b840431060324081a8718490804360433260431043814081a18481939143804360436032438143104081a871849032606493819391438043604343814310)) = box14457_1_gram2_run0 := by decide +kernel

private def box14457_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram2_run0.bind (run row14457Orientation.signs 6 0x4281213082b5819374839143))).map Grid.toRows)
private def box14457_1_gram2_run32 : Option (Grid 12) := box14457_1_gram2_run32Rows.map Grid.ofRows
private theorem box14457_1_gram2_run32_eq : (box14457_1_gram2_run0.bind (run row14457Orientation.signs 6 0x4281213082b5819374839143)) = box14457_1_gram2_run32 := by decide +kernel

private theorem box14457_1_gram2_run : box14457_1_gram0_right.bind (run row14457Orientation.signs 38 0x4281213082b58193748391433260b840431060324081a8718490804360433260431043814081a18481939143804360436032438143104081a871849032606493819391438043604343814310) = box14457_1_gram2_run32 :=
  run_from_eq row14457Orientation.signs 32 6 0x4281213082b58193748391433260b840431060324081a8718490804360433260431043814081a18481939143804360436032438143104081a871849032606493819391438043604343814310 box14457_1_gram2_run0_eq (box14457_1_gram2_run32_eq)

private def box14457_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_1_gram2_run32 0 0 3 4 (75049120226548) false).map Grid.toRows)
private def box14457_1_gram2_left : Option (Grid 12) := box14457_1_gram2_leftRows.map Grid.ofRows
private theorem box14457_1_gram2_left_eq : splitChild? row14457Orientation.signs box14457_1_gram2_run32 0 0 3 4 (75049120226548) false = box14457_1_gram2_left := by decide +kernel

private def box14457_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_1_gram2_run32 0 0 3 4 (75049120226548) true).map Grid.toRows)
private def box14457_1_gram2_right : Option (Grid 12) := box14457_1_gram2_rightRows.map Grid.ofRows
private theorem box14457_1_gram2_right_eq : splitChild? row14457Orientation.signs box14457_1_gram2_run32 0 0 3 4 (75049120226548) true = box14457_1_gram2_right := by decide +kernel

private def box14457_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram2_left.bind (run row14457Orientation.signs 30 0xb29792a6b285b9a4a974726376a182a1a28161802180a26032606098a9b782b5b285a1b4b8a46194a084ba74a874b174649381937483864391438043))).map Grid.toRows)
private def box14457_1_gram3_run0 : Option (Grid 12) := box14457_1_gram3_run0Rows.map Grid.ofRows
private theorem box14457_1_gram3_run0_eq : (box14457_1_gram2_left.bind (run row14457Orientation.signs 30 0xb29792a6b285b9a4a974726376a182a1a28161802180a26032606098a9b782b5b285a1b4b8a46194a084ba74a874b174649381937483864391438043)) = box14457_1_gram3_run0 := by decide +kernel

private theorem box14457_1_gram3_run : box14457_1_gram2_left.bind (run row14457Orientation.signs 30 0xb29792a6b285b9a4a974726376a182a1a28161802180a26032606098a9b782b5b285a1b4b8a46194a084ba74a874b174649381937483864391438043) = box14457_1_gram3_run0 :=
  box14457_1_gram3_run0_eq

def box14457_1_gram3 : Tree 12 := .close 30 0xb29792a6b285b9a4a974726376a182a1a28161802180a26032606098a9b782b5b285a1b4b8a46194a084ba74a874b174649381937483864391438043
private theorem box14457_1_gram3_checked : box14457_1_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box14457_1_gram3_run (by decide +kernel)

private def box14457_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram2_right.bind (run row14457Orientation.signs 32 0xb29772969276b285726376a192717290b940b8408240324061302130321072b96098619721974296927682b5b285a184726386a176a1a871a86142318240324061302130431092a642a676a46194a184a843b043604360324081a971423184903260b84086406430a230a384a0848193a8439143804360436430))).map Grid.toRows)
private def box14457_1_gram4_run0 : Option (Grid 12) := box14457_1_gram4_run0Rows.map Grid.ofRows
private theorem box14457_1_gram4_run0_eq : (box14457_1_gram2_right.bind (run row14457Orientation.signs 32 0xb29772969276b285726376a192717290b940b8408240324061302130321072b96098619721974296927682b5b285a184726386a176a1a871a86142318240324061302130431092a642a676a46194a184a843b043604360324081a971423184903260b84086406430a230a384a0848193a8439143804360436430)) = box14457_1_gram4_run0 := by decide +kernel

private def box14457_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_1_gram4_run0.bind (run row14457Orientation.signs 29 0xb29772969276b285726376a192717290b940b8408240324061302130321072b96098619721974296927682b5b285a184726386a176a1a871a861))).map Grid.toRows)
private def box14457_1_gram4_run32 : Option (Grid 12) := box14457_1_gram4_run32Rows.map Grid.ofRows
private theorem box14457_1_gram4_run32_eq : (box14457_1_gram4_run0.bind (run row14457Orientation.signs 29 0xb29772969276b285726376a192717290b940b8408240324061302130321072b96098619721974296927682b5b285a184726386a176a1a871a861)) = box14457_1_gram4_run32 := by decide +kernel

private theorem box14457_1_gram4_run : box14457_1_gram2_right.bind (run row14457Orientation.signs 61 0xb29772969276b285726376a192717290b940b8408240324061302130321072b96098619721974296927682b5b285a184726386a176a1a871a86142318240324061302130431092a642a676a46194a184a843b043604360324081a971423184903260b84086406430a230a384a0848193a8439143804360436430) = box14457_1_gram4_run32 :=
  run_from_eq row14457Orientation.signs 32 29 0xb29772969276b285726376a192717290b940b8408240324061302130321072b96098619721974296927682b5b285a184726386a176a1a871a86142318240324061302130431092a642a676a46194a184a843b043604360324081a971423184903260b84086406430a230a384a0848193a8439143804360436430 box14457_1_gram4_run0_eq (box14457_1_gram4_run32_eq)

def box14457_1_gram4 : Tree 12 := .close 61 0xb29772969276b285726376a192717290b940b8408240324061302130321072b96098619721974296927682b5b285a184726386a176a1a871a86142318240324061302130431092a642a676a46194a184a843b043604360324081a971423184903260b84086406430a230a384a0848193a8439143804360436430
private theorem box14457_1_gram4_checked : box14457_1_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box14457_1_gram4_run (by decide +kernel)

def box14457_1_gram2 : Tree 12 := .split 38 0x4281213082b58193748391433260b840431060324081a8718490804360433260431043814081a18481939143804360436032438143104081a871849032606493819391438043604343814310 3 4 (75049120226548) box14457_1_gram3 box14457_1_gram4
private theorem box14457_1_gram2_checked : box14457_1_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_1_gram2_run box14457_1_gram2_left_eq box14457_1_gram2_right_eq box14457_1_gram3_checked box14457_1_gram4_checked

def box14457_1_gram0 : Tree 12 := .split 42 0x421040818490213081939143804332604310604360324381408184903260819391438043604360324310408184903260a8b76493804360436032b8404310b0974081ba71b0418490b19743814081a07132607230 4 7 (-120868314373111) box14457_1_gram1 box14457_1_gram2
private theorem box14457_1_gram0_checked : box14457_1_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_1_start = true :=
  Tree.checkToFrom_split_eq box14457_1_gram0_run box14457_1_gram0_left_eq box14457_1_gram0_right_eq box14457_1_gram1_checked box14457_1_gram2_checked

def box14457_1 : CoherenceTree 12 := .box box14457_1_gram0

theorem box14457_1_checked : box14457_1.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box14457_1_gram0)
    box14457_1_start_eq box14457_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
