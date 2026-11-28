module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box17459_2_start : Option (Grid 12) := box17459_2_startRows.map Grid.ofRows
private theorem box17459_2_start_eq : (some (angleStart row17459Pattern row17459Cuts (205265626766245, 206004498580110))) = box17459_2_start := by decide +kernel

private def box17459_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_2_start.bind (run row17459Orientation.signs 11 0x213050b940314391b091b69861944253b5439143b082))).map Grid.toRows)
private def box17459_2_gram0_run0 : Option (Grid 12) := box17459_2_gram0_run0Rows.map Grid.ofRows
private theorem box17459_2_gram0_run0_eq : (box17459_2_start.bind (run row17459Orientation.signs 11 0x213050b940314391b091b69861944253b5439143b082)) = box17459_2_gram0_run0 := by decide +kernel

private theorem box17459_2_gram0_run : box17459_2_start.bind (run row17459Orientation.signs 11 0x213050b940314391b091b69861944253b5439143b082) = box17459_2_gram0_run0 :=
  box17459_2_gram0_run0_eq

private def box17459_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_2_gram0_run0 0 0 0 5 (106627706563498) false).map Grid.toRows)
private def box17459_2_gram0_left : Option (Grid 12) := box17459_2_gram0_leftRows.map Grid.ofRows
private theorem box17459_2_gram0_left_eq : splitChild? row17459Orientation.signs box17459_2_gram0_run0 0 0 0 5 (106627706563498) false = box17459_2_gram0_left := by decide +kernel

private def box17459_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_2_gram0_run0 0 0 0 5 (106627706563498) true).map Grid.toRows)
private def box17459_2_gram0_right : Option (Grid 12) := box17459_2_gram0_rightRows.map Grid.ofRows
private theorem box17459_2_gram0_right_eq : splitChild? row17459Orientation.signs box17459_2_gram0_run0 0 0 0 5 (106627706563498) true = box17459_2_gram0_right := by decide +kernel

private def box17459_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_2_gram0_left.bind (run row17459Orientation.signs 32 0xb28780959265905387b2506265902150513021303210b287905387b25062659021505130905350626590905350626590905350626590b287905387625062659076509053506265909053506270526590))).map Grid.toRows)
private def box17459_2_gram1_run0 : Option (Grid 12) := box17459_2_gram1_run0Rows.map Grid.ofRows
private theorem box17459_2_gram1_run0_eq : (box17459_2_gram0_left.bind (run row17459Orientation.signs 32 0xb28780959265905387b2506265902150513021303210b287905387b25062659021505130905350626590905350626590905350626590b287905387625062659076509053506265909053506270526590)) = box17459_2_gram1_run0 := by decide +kernel

private def box17459_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_2_gram1_run0.bind (run row17459Orientation.signs 8 0xb28780959265905387b2506265902150))).map Grid.toRows)
private def box17459_2_gram1_run32 : Option (Grid 12) := box17459_2_gram1_run32Rows.map Grid.ofRows
private theorem box17459_2_gram1_run32_eq : (box17459_2_gram1_run0.bind (run row17459Orientation.signs 8 0xb28780959265905387b2506265902150)) = box17459_2_gram1_run32 := by decide +kernel

private theorem box17459_2_gram1_run : box17459_2_gram0_left.bind (run row17459Orientation.signs 40 0xb28780959265905387b2506265902150513021303210b287905387b25062659021505130905350626590905350626590905350626590b287905387625062659076509053506265909053506270526590) = box17459_2_gram1_run32 :=
  run_from_eq row17459Orientation.signs 32 8 0xb28780959265905387b2506265902150513021303210b287905387b25062659021505130905350626590905350626590905350626590b287905387625062659076509053506265909053506270526590 box17459_2_gram1_run0_eq (box17459_2_gram1_run32_eq)

private def box17459_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_2_gram1_run32 0 0 0 5 (78828635839428) false).map Grid.toRows)
private def box17459_2_gram1_left : Option (Grid 12) := box17459_2_gram1_leftRows.map Grid.ofRows
private theorem box17459_2_gram1_left_eq : splitChild? row17459Orientation.signs box17459_2_gram1_run32 0 0 0 5 (78828635839428) false = box17459_2_gram1_left := by decide +kernel

private def box17459_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_2_gram1_run32 0 0 0 5 (78828635839428) true).map Grid.toRows)
private def box17459_2_gram1_right : Option (Grid 12) := box17459_2_gram1_rightRows.map Grid.ofRows
private theorem box17459_2_gram1_right_eq : splitChild? row17459Orientation.signs box17459_2_gram1_run32 0 0 0 5 (78828635839428) true = box17459_2_gram1_right := by decide +kernel

private def box17459_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_2_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520))).map Grid.toRows)
private def box17459_2_gram2_run0 : Option (Grid 12) := box17459_2_gram2_run0Rows.map Grid.ofRows
private theorem box17459_2_gram2_run0_eq : (box17459_2_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520)) = box17459_2_gram2_run0 := by decide +kernel

private theorem box17459_2_gram2_run : box17459_2_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520) = box17459_2_gram2_run0 :=
  box17459_2_gram2_run0_eq

def box17459_2_gram2 : Tree 12 := .close 5 0x60959053506265906520
private theorem box17459_2_gram2_checked : box17459_2_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_2_gram2_run (by decide +kernel)

private def box17459_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_2_gram1_right.bind (run row17459Orientation.signs 32 0xb086b09486b2b6726052b681b2814031432186906590618081302130b28782959083925342538053405387b26182605243216590425032502150513021303210))).map Grid.toRows)
private def box17459_2_gram3_run0 : Option (Grid 12) := box17459_2_gram3_run0Rows.map Grid.ofRows
private theorem box17459_2_gram3_run0_eq : (box17459_2_gram1_right.bind (run row17459Orientation.signs 32 0xb086b09486b2b6726052b681b2814031432186906590618081302130b28782959083925342538053405387b26182605243216590425032502150513021303210)) = box17459_2_gram3_run0 := by decide +kernel

private theorem box17459_2_gram3_run : box17459_2_gram1_right.bind (run row17459Orientation.signs 32 0xb086b09486b2b6726052b681b2814031432186906590618081302130b28782959083925342538053405387b26182605243216590425032502150513021303210) = box17459_2_gram3_run0 :=
  box17459_2_gram3_run0_eq

def box17459_2_gram3 : Tree 12 := .close 32 0xb086b09486b2b6726052b681b2814031432186906590618081302130b28782959083925342538053405387b26182605243216590425032502150513021303210
private theorem box17459_2_gram3_checked : box17459_2_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_2_gram3_run (by decide +kernel)

def box17459_2_gram1 : Tree 12 := .split 40 0xb28780959265905387b2506265902150513021303210b287905387b25062659021505130905350626590905350626590905350626590b287905387625062659076509053506265909053506270526590 0 5 (78828635839428) box17459_2_gram2 box17459_2_gram3
private theorem box17459_2_gram1_checked : box17459_2_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_2_gram1_run box17459_2_gram1_left_eq box17459_2_gram1_right_eq box17459_2_gram2_checked box17459_2_gram3_checked

private def box17459_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_2_gram0_right.bind (run row17459Orientation.signs 32 0x90b6b096b0949043b672b2814031b69021804310b28782959485b0948193845392539143904387b276a28091b28140319180218032404310b287a2969485a9b48193845342539143ba428091b2819281403132404310421094858193845391434031849032809180218043108053405340314350))).map Grid.toRows)
private def box17459_2_gram4_run0 : Option (Grid 12) := box17459_2_gram4_run0Rows.map Grid.ofRows
private theorem box17459_2_gram4_run0_eq : (box17459_2_gram0_right.bind (run row17459Orientation.signs 32 0x90b6b096b0949043b672b2814031b69021804310b28782959485b0948193845392539143904387b276a28091b28140319180218032404310b287a2969485a9b48193845342539143ba428091b2819281403132404310421094858193845391434031849032809180218043108053405340314350)) = box17459_2_gram4_run0 := by decide +kernel

private def box17459_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_2_gram4_run0.bind (run row17459Orientation.signs 26 0x90b6b096b0949043b672b2814031b69021804310b28782959485b0948193845392539143904387b276a28091b281403191802180))).map Grid.toRows)
private def box17459_2_gram4_run32 : Option (Grid 12) := box17459_2_gram4_run32Rows.map Grid.ofRows
private theorem box17459_2_gram4_run32_eq : (box17459_2_gram4_run0.bind (run row17459Orientation.signs 26 0x90b6b096b0949043b672b2814031b69021804310b28782959485b0948193845392539143904387b276a28091b281403191802180)) = box17459_2_gram4_run32 := by decide +kernel

private theorem box17459_2_gram4_run : box17459_2_gram0_right.bind (run row17459Orientation.signs 58 0x90b6b096b0949043b672b2814031b69021804310b28782959485b0948193845392539143904387b276a28091b28140319180218032404310b287a2969485a9b48193845342539143ba428091b2819281403132404310421094858193845391434031849032809180218043108053405340314350) = box17459_2_gram4_run32 :=
  run_from_eq row17459Orientation.signs 32 26 0x90b6b096b0949043b672b2814031b69021804310b28782959485b0948193845392539143904387b276a28091b28140319180218032404310b287a2969485a9b48193845342539143ba428091b2819281403132404310421094858193845391434031849032809180218043108053405340314350 box17459_2_gram4_run0_eq (box17459_2_gram4_run32_eq)

def box17459_2_gram4 : Tree 12 := .close 58 0x90b6b096b0949043b672b2814031b69021804310b28782959485b0948193845392539143904387b276a28091b28140319180218032404310b287a2969485a9b48193845342539143ba428091b2819281403132404310421094858193845391434031849032809180218043108053405340314350
private theorem box17459_2_gram4_checked : box17459_2_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_2_gram4_run (by decide +kernel)

def box17459_2_gram0 : Tree 12 := .split 11 0x213050b940314391b091b69861944253b5439143b082 0 5 (106627706563498) box17459_2_gram1 box17459_2_gram4
private theorem box17459_2_gram0_checked : box17459_2_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_2_start = true :=
  Tree.checkToFrom_split_eq box17459_2_gram0_run box17459_2_gram0_left_eq box17459_2_gram0_right_eq box17459_2_gram1_checked box17459_2_gram4_checked

def box17459_2 : CoherenceTree 12 := .box box17459_2_gram0

theorem box17459_2_checked : box17459_2.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box17459_2_gram0)
    box17459_2_start_eq box17459_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
