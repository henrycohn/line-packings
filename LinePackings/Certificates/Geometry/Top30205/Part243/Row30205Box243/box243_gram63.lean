module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part243.Row30205Box243.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part243.Row30205Box243.Bounds

/-! # Gram and frame checks on coherence interval 243
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box243_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram61_right.bind (run signs 32 0x946393b1312064b943b8b4962196b175b16561a491843254b4536453715361535431312065b964b943b898b681b631b6b49642962196b16561a4325465b38653b4536453615395435431319064b942b943b853b785b693b665b3b493b453))).map Grid.toRows)
private def box243_gram63_run0 : Option (Grid 12) := box243_gram63_run0Rows.map Grid.ofRows
private theorem box243_gram63_run0_eq : (box243_gram61_right.bind (run signs 32 0x946393b1312064b943b8b4962196b175b16561a491843254b4536453715361535431312065b964b943b898b681b631b6b49642962196b16561a4325465b38653b4536453615395435431319064b942b943b853b785b693b665b3b493b453)) = box243_gram63_run0 := by decide +kernel

private def box243_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram63_run0.bind (run signs 15 0x946393b1312064b943b8b4962196b175b16561a491843254b45364537153))).map Grid.toRows)
private def box243_gram63_run32 : Option (Grid 12) := box243_gram63_run32Rows.map Grid.ofRows
private theorem box243_gram63_run32_eq : (box243_gram63_run0.bind (run signs 15 0x946393b1312064b943b8b4962196b175b16561a491843254b45364537153)) = box243_gram63_run32 := by decide +kernel

private theorem box243_gram63_run : box243_gram61_right.bind (run signs 47 0x946393b1312064b943b8b4962196b175b16561a491843254b4536453715361535431312065b964b943b898b681b631b6b49642962196b16561a4325465b38653b4536453615395435431319064b942b943b853b785b693b665b3b493b453) = box243_gram63_run32 :=
  run_from_eq signs 32 15 0x946393b1312064b943b8b4962196b175b16561a491843254b4536453715361535431312065b964b943b898b681b631b6b49642962196b16561a4325465b38653b4536453615395435431319064b942b943b853b785b693b665b3b493b453 box243_gram63_run0_eq (box243_gram63_run32_eq)

def box243_gram63 : Tree 12 := .close 47 0x946393b1312064b943b8b4962196b175b16561a491843254b4536453715361535431312065b964b943b898b681b631b6b49642962196b16561a4325465b38653b4536453615395435431319064b942b943b853b785b693b665b3b493b453
theorem box243_gram63_checked : box243_gram63.checkToFrom signs ((TwelveFrame.finish placements) bounds243) box243_gram61_right = true :=
  Tree.checkToFrom_close_eq box243_gram63_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
