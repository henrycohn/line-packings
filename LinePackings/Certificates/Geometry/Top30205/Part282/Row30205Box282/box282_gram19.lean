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

private def box282_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram18_left.bind (run signs 32 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b175918432547083867370637653815371536582905260b154313190b27082303120))).map Grid.toRows)
private def box282_gram19_run0 : Option (Grid 12) := box282_gram19_run0Rows.map Grid.ofRows
private theorem box282_gram19_run0_eq : (box282_gram18_left.bind (run signs 32 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b175918432547083867370637653815371536582905260b154313190b27082303120)) = box282_gram19_run0 := by decide +kernel

private def box282_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram19_run0.bind (run signs 1 0x7052))).map Grid.toRows)
private def box282_gram19_run32 : Option (Grid 12) := box282_gram19_run32Rows.map Grid.ofRows
private theorem box282_gram19_run32_eq : (box282_gram19_run0.bind (run signs 1 0x7052)) = box282_gram19_run32 := by decide +kernel

private theorem box282_gram19_run : box282_gram18_left.bind (run signs 33 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b175918432547083867370637653815371536582905260b154313190b27082303120) = box282_gram19_run32 :=
  run_from_eq signs 32 1 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b175918432547083867370637653815371536582905260b154313190b27082303120 box282_gram19_run0_eq (box282_gram19_run32_eq)

def box282_gram19 : Tree 12 := .close 33 0x705250323251502172b021b0312021b992b632b621b6b296b196b096b28672b5b175918432547083867370637653815371536582905260b154313190b27082303120
theorem box282_gram19_checked : box282_gram19.checkToFrom signs ((TwelveFrame.finish placements) bounds282) box282_gram18_left = true :=
  Tree.checkToFrom_close_eq box282_gram19_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
