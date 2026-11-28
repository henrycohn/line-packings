module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

/-! # Gram and frame checks on coherence interval 256
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box256_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box256_gram82_right.bind (run signs 32 0x50835062605165b961b985b6b16591845083867386538153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325476b365b39853b45364538153715395436582905290b154313190215082303120))).map Grid.toRows)
private def box256_gram88_run0 : Option (Grid 12) := box256_gram88_run0Rows.map Grid.ofRows
private theorem box256_gram88_run0_eq : (box256_gram82_right.bind (run signs 32 0x50835062605165b961b985b6b16591845083867386538153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325476b365b39853b45364538153715395436582905290b154313190215082303120)) = box256_gram88_run0 := by decide +kernel

private def box256_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box256_gram88_run0.bind (run signs 18 0x50835062605165b961b985b6b16591845083867386538153615395436582543131908230))).map Grid.toRows)
private def box256_gram88_run32 : Option (Grid 12) := box256_gram88_run32Rows.map Grid.ofRows
private theorem box256_gram88_run32_eq : (box256_gram88_run0.bind (run signs 18 0x50835062605165b961b985b6b16591845083867386538153615395436582543131908230)) = box256_gram88_run32 := by decide +kernel

private theorem box256_gram88_run : box256_gram82_right.bind (run signs 50 0x50835062605165b961b985b6b16591845083867386538153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325476b365b39853b45364538153715395436582905290b154313190215082303120) = box256_gram88_run32 :=
  run_from_eq signs 32 18 0x50835062605165b961b985b6b16591845083867386538153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325476b365b39853b45364538153715395436582905290b154313190215082303120 box256_gram88_run0_eq (box256_gram88_run32_eq)

def box256_gram88 : Tree 12 := .close 50 0x50835062605165b961b985b6b16591845083867386538153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325476b365b39853b45364538153715395436582905290b154313190215082303120
theorem box256_gram88_checked : box256_gram88.checkToFrom signs ((TwelveFrame.finish placements) bounds256) box256_gram82_right = true :=
  Tree.checkToFrom_close_eq box256_gram88_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
