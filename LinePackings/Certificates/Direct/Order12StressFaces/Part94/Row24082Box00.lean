module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24082 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24082_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24082Pattern row24082Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box24082_0_start : Option (Grid 12) := box24082_0_startRows.map Grid.ofRows
private theorem box24082_0_start_eq : (some (angleStart row24082Pattern row24082Cuts (203787883138514, 205265626766245))) = box24082_0_start := by decide +kernel

private def box24082_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24082_0_start.bind (run row24082Orientation.signs 32 0xa395a385a87585b49543854394629532753284325341324192314231432194602130321043a9a3857385a875825321436042753253414231403143213240213043a991a443219460324021303210a38573854385a185a875604284b18451214021303210))).map Grid.toRows)
private def box24082_0_gram0_run0 : Option (Grid 12) := box24082_0_gram0_run0Rows.map Grid.ofRows
private theorem box24082_0_gram0_run0_eq : (box24082_0_start.bind (run row24082Orientation.signs 32 0xa395a385a87585b49543854394629532753284325341324192314231432194602130321043a9a3857385a875825321436042753253414231403143213240213043a991a443219460324021303210a38573854385a185a875604284b18451214021303210)) = box24082_0_gram0_run0 := by decide +kernel

private def box24082_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24082_0_gram0_run0.bind (run row24082Orientation.signs 18 0xa395a385a87585b495438543946295327532843253413241923142314321946021303210))).map Grid.toRows)
private def box24082_0_gram0_run32 : Option (Grid 12) := box24082_0_gram0_run32Rows.map Grid.ofRows
private theorem box24082_0_gram0_run32_eq : (box24082_0_gram0_run0.bind (run row24082Orientation.signs 18 0xa395a385a87585b495438543946295327532843253413241923142314321946021303210)) = box24082_0_gram0_run32 := by decide +kernel

private theorem box24082_0_gram0_run : box24082_0_start.bind (run row24082Orientation.signs 50 0xa395a385a87585b49543854394629532753284325341324192314231432194602130321043a9a3857385a875825321436042753253414231403143213240213043a991a443219460324021303210a38573854385a185a875604284b18451214021303210) = box24082_0_gram0_run32 :=
  run_from_eq row24082Orientation.signs 32 18 0xa395a385a87585b49543854394629532753284325341324192314231432194602130321043a9a3857385a875825321436042753253414231403143213240213043a991a443219460324021303210a38573854385a185a875604284b18451214021303210 box24082_0_gram0_run0_eq (box24082_0_gram0_run32_eq)

def box24082_0_gram0 : Tree 12 := .close 50 0xa395a385a87585b49543854394629532753284325341324192314231432194602130321043a9a3857385a875825321436042753253414231403143213240213043a991a443219460324021303210a38573854385a185a875604284b18451214021303210
private theorem box24082_0_gram0_checked : box24082_0_gram0.checkToFrom row24082Orientation.signs (fun _ => false) box24082_0_start = true :=
  Tree.checkToFrom_close_eq box24082_0_gram0_run (by decide +kernel)

def box24082_0 : CoherenceTree 12 := .box box24082_0_gram0

theorem box24082_0_checked : box24082_0.withAngles row24082Pattern row24082Orientation.signs row24082Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24082Pattern) (s := row24082Orientation.signs) (cuts := row24082Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box24082_0_gram0)
    box24082_0_start_eq box24082_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
