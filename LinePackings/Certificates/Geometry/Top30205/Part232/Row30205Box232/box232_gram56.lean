module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part232.Row30205Box232.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part232.Row30205Box232.Bounds

/-! # Gram and frame checks on coherence interval 232
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box232_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram50_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325486738653b453645381537153954391436582905290b154313190215082303120))).map Grid.toRows)
private def box232_gram56_run0 : Option (Grid 12) := box232_gram56_run0Rows.map Grid.ofRows
private theorem box232_gram56_run0_eq : (box232_gram50_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325486738653b453645381537153954391436582905290b154313190215082303120)) = box232_gram56_run0 := by decide +kernel

private def box232_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram56_run0.bind (run signs 12 0x6052605165b961b9b1659184508381536153954365825431))).map Grid.toRows)
private def box232_gram56_run32 : Option (Grid 12) := box232_gram56_run32Rows.map Grid.ofRows
private theorem box232_gram56_run32_eq : (box232_gram56_run0.bind (run signs 12 0x6052605165b961b9b1659184508381536153954365825431)) = box232_gram56_run32 := by decide +kernel

private theorem box232_gram56_run : box232_gram50_right.bind (run signs 44 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325486738653b453645381537153954391436582905290b154313190215082303120) = box232_gram56_run32 :=
  run_from_eq signs 32 12 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325486738653b453645381537153954391436582905290b154313190215082303120 box232_gram56_run0_eq (box232_gram56_run32_eq)

def box232_gram56 : Tree 12 := .close 44 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325486738653b453645381537153954391436582905290b154313190215082303120
theorem box232_gram56_checked : box232_gram56.checkToFrom signs ((TwelveFrame.finish placements) bounds232) box232_gram50_right = true :=
  Tree.checkToFrom_close_eq box232_gram56_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
