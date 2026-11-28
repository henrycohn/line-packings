module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

/-! # Gram and frame checks on coherence interval 281
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box281_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box281_gram18_left.bind (run signs 32 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b1759184325461b37083867370637653815371536582905260b154313190b27082303120))).map Grid.toRows)
private def box281_gram19_run0 : Option (Grid 12) := box281_gram19_run0Rows.map Grid.ofRows
private theorem box281_gram19_run0_eq : (box281_gram18_left.bind (run signs 32 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b1759184325461b37083867370637653815371536582905260b154313190b27082303120)) = box281_gram19_run0 := by decide +kernel

private def box281_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box281_gram19_run0.bind (run signs 2 0x70525032))).map Grid.toRows)
private def box281_gram19_run32 : Option (Grid 12) := box281_gram19_run32Rows.map Grid.ofRows
private theorem box281_gram19_run32_eq : (box281_gram19_run0.bind (run signs 2 0x70525032)) = box281_gram19_run32 := by decide +kernel

private theorem box281_gram19_run : box281_gram18_left.bind (run signs 34 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b1759184325461b37083867370637653815371536582905260b154313190b27082303120) = box281_gram19_run32 :=
  run_from_eq signs 32 2 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b1759184325461b37083867370637653815371536582905260b154313190b27082303120 box281_gram19_run0_eq (box281_gram19_run32_eq)

def box281_gram19 : Tree 12 := .close 34 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b1759184325461b37083867370637653815371536582905260b154313190b27082303120
theorem box281_gram19_checked : box281_gram19.checkToFrom signs ((TwelveFrame.finish placements) bounds281) box281_gram18_left = true :=
  Tree.checkToFrom_close_eq box281_gram19_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
