module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box14457_0_start : Option (Grid 12) := box14457_0_startRows.map Grid.ofRows
private theorem box14457_0_start_eq : (some (angleStart row14457Pattern row14457Cuts (203787883138514, 204157319045446))) = box14457_0_start := by decide +kernel

private def box14457_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_start.bind (run row14457Orientation.signs 32 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a871914380436032849043908640431042104081849032602130a8b76493804360436032408184903260b8404310b097604360324081ba71b04184904310b197a0734381408132607230))).map Grid.toRows)
private def box14457_0_gram0_run0 : Option (Grid 12) := box14457_0_gram0_run0Rows.map Grid.ofRows
private theorem box14457_0_gram0_run0_eq : (box14457_0_start.bind (run row14457Orientation.signs 32 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a871914380436032849043908640431042104081849032602130a8b76493804360436032408184903260b8404310b097604360324081ba71b04184904310b197a0734381408132607230)) = box14457_0_gram0_run0 := by decide +kernel

private def box14457_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram0_run0.bind (run row14457Orientation.signs 32 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a8719143804360328490))).map Grid.toRows)
private def box14457_0_gram0_run32 : Option (Grid 12) := box14457_0_gram0_run32Rows.map Grid.ofRows
private theorem box14457_0_gram0_run32_eq : (box14457_0_gram0_run0.bind (run row14457Orientation.signs 32 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a8719143804360328490)) = box14457_0_gram0_run32 := by decide +kernel

private def box14457_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram0_run32.bind (run row14457Orientation.signs 3 0x6098a1848043))).map Grid.toRows)
private def box14457_0_gram0_run64 : Option (Grid 12) := box14457_0_gram0_run64Rows.map Grid.ofRows
private theorem box14457_0_gram0_run64_eq : (box14457_0_gram0_run32.bind (run row14457Orientation.signs 3 0x6098a1848043)) = box14457_0_gram0_run64 := by decide +kernel

private theorem box14457_0_gram0_run : box14457_0_start.bind (run row14457Orientation.signs 67 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a871914380436032849043908640431042104081849032602130a8b76493804360436032408184903260b8404310b097604360324081ba71b04184904310b197a0734381408132607230) = box14457_0_gram0_run64 :=
  run_from_eq row14457Orientation.signs 32 35 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a871914380436032849043908640431042104081849032602130a8b76493804360436032408184903260b8404310b097604360324081ba71b04184904310b197a0734381408132607230 box14457_0_gram0_run0_eq (run_from_eq row14457Orientation.signs 32 3 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a8719143804360328490 box14457_0_gram0_run32_eq (box14457_0_gram0_run64_eq))

private def box14457_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_0_gram0_run64 0 0 4 7 (-121970691805511) false).map Grid.toRows)
private def box14457_0_gram0_left : Option (Grid 12) := box14457_0_gram0_leftRows.map Grid.ofRows
private theorem box14457_0_gram0_left_eq : splitChild? row14457Orientation.signs box14457_0_gram0_run64 0 0 4 7 (-121970691805511) false = box14457_0_gram0_left := by decide +kernel

private def box14457_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_0_gram0_run64 0 0 4 7 (-121970691805511) true).map Grid.toRows)
private def box14457_0_gram0_right : Option (Grid 12) := box14457_0_gram0_rightRows.map Grid.ofRows
private theorem box14457_0_gram0_right_eq : splitChild? row14457Orientation.signs box14457_0_gram0_run64 0 0 4 7 (-121970691805511) true = box14457_0_gram0_right := by decide +kernel

private def box14457_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram0_left.bind (run row14457Orientation.signs 32 0x7162713276a172617290213061203210619792762176a184726376a1a86132606130619792a66094a184603276a1a2814081a971a87184903260613021306098649782b576a46194a1848193914380436032a87184903260b840864074304310))).map Grid.toRows)
private def box14457_0_gram1_run0 : Option (Grid 12) := box14457_0_gram1_run0Rows.map Grid.ofRows
private theorem box14457_0_gram1_run0_eq : (box14457_0_gram0_left.bind (run row14457Orientation.signs 32 0x7162713276a172617290213061203210619792762176a184726376a1a86132606130619792a66094a184603276a1a2814081a971a87184903260613021306098649782b576a46194a1848193914380436032a87184903260b840864074304310)) = box14457_0_gram1_run0 := by decide +kernel

private def box14457_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram1_run0.bind (run row14457Orientation.signs 16 0x7162713276a172617290213061203210619792762176a184726376a1a8613260))).map Grid.toRows)
private def box14457_0_gram1_run32 : Option (Grid 12) := box14457_0_gram1_run32Rows.map Grid.ofRows
private theorem box14457_0_gram1_run32_eq : (box14457_0_gram1_run0.bind (run row14457Orientation.signs 16 0x7162713276a172617290213061203210619792762176a184726376a1a8613260)) = box14457_0_gram1_run32 := by decide +kernel

private theorem box14457_0_gram1_run : box14457_0_gram0_left.bind (run row14457Orientation.signs 48 0x7162713276a172617290213061203210619792762176a184726376a1a86132606130619792a66094a184603276a1a2814081a971a87184903260613021306098649782b576a46194a1848193914380436032a87184903260b840864074304310) = box14457_0_gram1_run32 :=
  run_from_eq row14457Orientation.signs 32 16 0x7162713276a172617290213061203210619792762176a184726376a1a86132606130619792a66094a184603276a1a2814081a971a87184903260613021306098649782b576a46194a1848193914380436032a87184903260b840864074304310 box14457_0_gram1_run0_eq (box14457_0_gram1_run32_eq)

def box14457_0_gram1 : Tree 12 := .close 48 0x7162713276a172617290213061203210619792762176a184726376a1a86132606130619792a66094a184603276a1a2814081a971a87184903260613021306098649782b576a46194a1848193914380436032a87184903260b840864074304310
private theorem box14457_0_gram1_checked : box14457_0_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box14457_0_gram1_run (by decide +kernel)

private def box14457_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram0_right.bind (run row14457Orientation.signs 7 0x7483a281428182b5a971b8402130))).map Grid.toRows)
private def box14457_0_gram2_run0 : Option (Grid 12) := box14457_0_gram2_run0Rows.map Grid.ofRows
private theorem box14457_0_gram2_run0_eq : (box14457_0_gram0_right.bind (run row14457Orientation.signs 7 0x7483a281428182b5a971b8402130)) = box14457_0_gram2_run0 := by decide +kernel

private theorem box14457_0_gram2_run : box14457_0_gram0_right.bind (run row14457Orientation.signs 7 0x7483a281428182b5a971b8402130) = box14457_0_gram2_run0 :=
  box14457_0_gram2_run0_eq

private def box14457_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_0_gram2_run0 0 0 3 4 (74224864975917) false).map Grid.toRows)
private def box14457_0_gram2_left : Option (Grid 12) := box14457_0_gram2_leftRows.map Grid.ofRows
private theorem box14457_0_gram2_left_eq : splitChild? row14457Orientation.signs box14457_0_gram2_run0 0 0 3 4 (74224864975917) false = box14457_0_gram2_left := by decide +kernel

private def box14457_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_0_gram2_run0 0 0 3 4 (74224864975917) true).map Grid.toRows)
private def box14457_0_gram2_right : Option (Grid 12) := box14457_0_gram2_rightRows.map Grid.ofRows
private theorem box14457_0_gram2_right_eq : splitChild? row14457Orientation.signs box14457_0_gram2_run0 0 0 3 4 (74224864975917) true = box14457_0_gram2_right := by decide +kernel

private def box14457_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram2_left.bind (run row14457Orientation.signs 32 0x719691747163617276a172a1a28172a02180a260824061306098619742a6a29682b5b285a1b4b8a476a46194a084ba74a974a874b174649381937483864391438043))).map Grid.toRows)
private def box14457_0_gram3_run0 : Option (Grid 12) := box14457_0_gram3_run0Rows.map Grid.ofRows
private theorem box14457_0_gram3_run0_eq : (box14457_0_gram2_left.bind (run row14457Orientation.signs 32 0x719691747163617276a172a1a28172a02180a260824061306098619742a6a29682b5b285a1b4b8a476a46194a084ba74a974a874b174649381937483864391438043)) = box14457_0_gram3_run0 := by decide +kernel

private def box14457_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram3_run0.bind (run row14457Orientation.signs 1 0x7196))).map Grid.toRows)
private def box14457_0_gram3_run32 : Option (Grid 12) := box14457_0_gram3_run32Rows.map Grid.ofRows
private theorem box14457_0_gram3_run32_eq : (box14457_0_gram3_run0.bind (run row14457Orientation.signs 1 0x7196)) = box14457_0_gram3_run32 := by decide +kernel

private theorem box14457_0_gram3_run : box14457_0_gram2_left.bind (run row14457Orientation.signs 33 0x719691747163617276a172a1a28172a02180a260824061306098619742a6a29682b5b285a1b4b8a476a46194a084ba74a974a874b174649381937483864391438043) = box14457_0_gram3_run32 :=
  run_from_eq row14457Orientation.signs 32 1 0x719691747163617276a172a1a28172a02180a260824061306098619742a6a29682b5b285a1b4b8a476a46194a084ba74a974a874b174649381937483864391438043 box14457_0_gram3_run0_eq (box14457_0_gram3_run32_eq)

def box14457_0_gram3 : Tree 12 := .close 33 0x719691747163617276a172a1a28172a02180a260824061306098619742a6a29682b5b285a1b4b8a476a46194a084ba74a974a874b174649381937483864391438043
private theorem box14457_0_gram3_checked : box14457_0_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box14457_0_gram3_run (by decide +kernel)

private def box14457_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_0_gram2_right.bind (run row14457Orientation.signs 25 0x31202176726376a132406130619742a66094a18476a14081a86142316430a230613076a461946094a384a084819391436430))).map Grid.toRows)
private def box14457_0_gram4_run0 : Option (Grid 12) := box14457_0_gram4_run0Rows.map Grid.ofRows
private theorem box14457_0_gram4_run0_eq : (box14457_0_gram2_right.bind (run row14457Orientation.signs 25 0x31202176726376a132406130619742a66094a18476a14081a86142316430a230613076a461946094a384a084819391436430)) = box14457_0_gram4_run0 := by decide +kernel

private theorem box14457_0_gram4_run : box14457_0_gram2_right.bind (run row14457Orientation.signs 25 0x31202176726376a132406130619742a66094a18476a14081a86142316430a230613076a461946094a384a084819391436430) = box14457_0_gram4_run0 :=
  box14457_0_gram4_run0_eq

def box14457_0_gram4 : Tree 12 := .close 25 0x31202176726376a132406130619742a66094a18476a14081a86142316430a230613076a461946094a384a084819391436430
private theorem box14457_0_gram4_checked : box14457_0_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box14457_0_gram4_run (by decide +kernel)

def box14457_0_gram2 : Tree 12 := .split 7 0x7483a281428182b5a971b8402130 3 4 (74224864975917) box14457_0_gram3 box14457_0_gram4
private theorem box14457_0_gram2_checked : box14457_0_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_0_gram2_run box14457_0_gram2_left_eq box14457_0_gram2_right_eq box14457_0_gram3_checked box14457_0_gram4_checked

def box14457_0_gram0 : Tree 12 := .split 67 0x6098a184804360324081a871849043903260864043106098a184649381939143804360324081a871849043903260864043106098a184649381934081a871914380436032849043908640431042104081849032602130a8b76493804360436032408184903260b8404310b097604360324081ba71b04184904310b197a0734381408132607230 4 7 (-121970691805511) box14457_0_gram1 box14457_0_gram2
private theorem box14457_0_gram0_checked : box14457_0_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_0_start = true :=
  Tree.checkToFrom_split_eq box14457_0_gram0_run box14457_0_gram0_left_eq box14457_0_gram0_right_eq box14457_0_gram1_checked box14457_0_gram2_checked

def box14457_0 : CoherenceTree 12 := .box box14457_0_gram0

theorem box14457_0_checked : box14457_0.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box14457_0_gram0)
    box14457_0_start_eq box14457_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
