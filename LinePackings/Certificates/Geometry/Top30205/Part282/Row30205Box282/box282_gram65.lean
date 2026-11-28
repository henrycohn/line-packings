module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part282.Row30205Box282.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part282.Row30205Box282.Bounds

/-! # Gram and frame checks on coherence interval 282
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box282_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram57_right.bind (run signs 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120))).map Grid.toRows)
private def box282_gram65_run0 : Option (Grid 12) := box282_gram65_run0Rows.map Grid.ofRows
private theorem box282_gram65_run0_eq : (box282_gram57_right.bind (run signs 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120)) = box282_gram65_run0 := by decide +kernel

private theorem box282_gram65_run : box282_gram57_right.bind (run signs 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120) = box282_gram65_run0 :=
  box282_gram65_run0_eq

def box282_gram65 : Tree 12 := .close 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120
theorem box282_gram65_checked : box282_gram65.checkToFrom signs ((TwelveFrame.finish placements) bounds282) box282_gram57_right = true :=
  Tree.checkToFrom_close_eq box282_gram65_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
