module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18973 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18973_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18973Pattern row18973Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18973_2_start : Option (Grid 12) := box18973_2_startRows.map Grid.ofRows
private theorem box18973_2_start_eq : (some (angleStart row18973Pattern row18973Cuts (207482242207841, 207851678114774))) = box18973_2_start := by decide +kernel

private def box18973_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_2_start.bind (run row18973Orientation.signs 32 0xa162a632613232612130321032a621a6a1656174a263a16363a2a6326532613264712130321076a932a6215363a2a63261327691213032106194215361a261526532a1322130321091b42153b9712130321091b732a676a365a3649321534380326021303210))).map Grid.toRows)
private def box18973_2_gram0_run0 : Option (Grid 12) := box18973_2_gram0_run0Rows.map Grid.ofRows
private theorem box18973_2_gram0_run0_eq : (box18973_2_start.bind (run row18973Orientation.signs 32 0xa162a632613232612130321032a621a6a1656174a263a16363a2a6326532613264712130321076a932a6215363a2a63261327691213032106194215361a261526532a1322130321091b42153b9712130321091b732a676a365a3649321534380326021303210)) = box18973_2_gram0_run0 := by decide +kernel

private def box18973_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_2_gram0_run0.bind (run row18973Orientation.signs 19 0xa162a632613232612130321032a621a6a1656174a263a16363a2a63265326132647121303210))).map Grid.toRows)
private def box18973_2_gram0_run32 : Option (Grid 12) := box18973_2_gram0_run32Rows.map Grid.ofRows
private theorem box18973_2_gram0_run32_eq : (box18973_2_gram0_run0.bind (run row18973Orientation.signs 19 0xa162a632613232612130321032a621a6a1656174a263a16363a2a63265326132647121303210)) = box18973_2_gram0_run32 := by decide +kernel

private theorem box18973_2_gram0_run : box18973_2_start.bind (run row18973Orientation.signs 51 0xa162a632613232612130321032a621a6a1656174a263a16363a2a6326532613264712130321076a932a6215363a2a63261327691213032106194215361a261526532a1322130321091b42153b9712130321091b732a676a365a3649321534380326021303210) = box18973_2_gram0_run32 :=
  run_from_eq row18973Orientation.signs 32 19 0xa162a632613232612130321032a621a6a1656174a263a16363a2a6326532613264712130321076a932a6215363a2a63261327691213032106194215361a261526532a1322130321091b42153b9712130321091b732a676a365a3649321534380326021303210 box18973_2_gram0_run0_eq (box18973_2_gram0_run32_eq)

def box18973_2_gram0 : Tree 12 := .close 51 0xa162a632613232612130321032a621a6a1656174a263a16363a2a6326532613264712130321076a932a6215363a2a63261327691213032106194215361a261526532a1322130321091b42153b9712130321091b732a676a365a3649321534380326021303210
private theorem box18973_2_gram0_checked : box18973_2_gram0.checkToFrom row18973Orientation.signs (fun _ => false) box18973_2_start = true :=
  Tree.checkToFrom_close_eq box18973_2_gram0_run (by decide +kernel)

def box18973_2 : CoherenceTree 12 := .box box18973_2_gram0

theorem box18973_2_checked : box18973_2.withAngles row18973Pattern row18973Orientation.signs row18973Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18973Pattern) (s := row18973Orientation.signs) (cuts := row18973Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18973_2_gram0)
    box18973_2_start_eq box18973_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
