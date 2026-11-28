module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part242.Row30205Box242.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part242.Row30205Box242.Bounds

/-! # Gram and frame checks on coherence interval 242
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box242_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram19_left.bind (run signs 32 0xba70ba20b0a8a0b6b296b096ba86a286a894708386737063865360b26582986290628062a051a9b076a0b2a0ba70821060b9a9b698b685b692b682b681b621b690b6b296b096ba86a586b286a2867083867370638653615380436582a072905240526032a051543131208210))).map Grid.toRows)
private def box242_gram20_run0 : Option (Grid 12) := box242_gram20_run0Rows.map Grid.ofRows
private theorem box242_gram20_run0_eq : (box242_gram19_left.bind (run signs 32 0xba70ba20b0a8a0b6b296b096ba86a286a894708386737063865360b26582986290628062a051a9b076a0b2a0ba70821060b9a9b698b685b692b682b681b621b690b6b296b096ba86a586b286a2867083867370638653615380436582a072905240526032a051543131208210)) = box242_gram20_run0 := by decide +kernel

private def box242_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram20_run0.bind (run signs 22 0xba70ba20b0a8a0b6b296b096ba86a286a894708386737063865360b26582986290628062a051a9b076a0b2a0))).map Grid.toRows)
private def box242_gram20_run32 : Option (Grid 12) := box242_gram20_run32Rows.map Grid.ofRows
private theorem box242_gram20_run32_eq : (box242_gram20_run0.bind (run signs 22 0xba70ba20b0a8a0b6b296b096ba86a286a894708386737063865360b26582986290628062a051a9b076a0b2a0)) = box242_gram20_run32 := by decide +kernel

private theorem box242_gram20_run : box242_gram19_left.bind (run signs 54 0xba70ba20b0a8a0b6b296b096ba86a286a894708386737063865360b26582986290628062a051a9b076a0b2a0ba70821060b9a9b698b685b692b682b681b621b690b6b296b096ba86a586b286a2867083867370638653615380436582a072905240526032a051543131208210) = box242_gram20_run32 :=
  run_from_eq signs 32 22 0xba70ba20b0a8a0b6b296b096ba86a286a894708386737063865360b26582986290628062a051a9b076a0b2a0ba70821060b9a9b698b685b692b682b681b621b690b6b296b096ba86a586b286a2867083867370638653615380436582a072905240526032a051543131208210 box242_gram20_run0_eq (box242_gram20_run32_eq)

def box242_gram20 : Tree 12 := .close 54 0xba70ba20b0a8a0b6b296b096ba86a286a894708386737063865360b26582986290628062a051a9b076a0b2a0ba70821060b9a9b698b685b692b682b681b621b690b6b296b096ba86a586b286a2867083867370638653615380436582a072905240526032a051543131208210
theorem box242_gram20_checked : box242_gram20.checkToFrom signs ((TwelveFrame.finish placements) bounds242) box242_gram19_left = true :=
  Tree.checkToFrom_close_eq box242_gram20_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
