module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

/-! # Gram and frame checks on coherence interval 289
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box289_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram29_left.bind (run signs 32 0x715272b021b021507120b296b19672b561a4918470837063506376536453815360b265829862b0628062543121b031908230312064b961b943b898b693b692b682b632b691b681b621b690b6b496b296b096b286b175918486737653b453645381537153615365829052543182303120))).map Grid.toRows)
private def box289_gram30_run0 : Option (Grid 12) := box289_gram30_run0Rows.map Grid.ofRows
private theorem box289_gram30_run0_eq : (box289_gram29_left.bind (run signs 32 0x715272b021b021507120b296b19672b561a4918470837063506376536453815360b265829862b0628062543121b031908230312064b961b943b898b693b692b682b632b691b681b621b690b6b496b296b096b286b175918486737653b453645381537153615365829052543182303120)) = box289_gram30_run0 := by decide +kernel

private def box289_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram30_run0.bind (run signs 24 0x715272b021b021507120b296b19672b561a4918470837063506376536453815360b265829862b0628062543121b03190))).map Grid.toRows)
private def box289_gram30_run32 : Option (Grid 12) := box289_gram30_run32Rows.map Grid.ofRows
private theorem box289_gram30_run32_eq : (box289_gram30_run0.bind (run signs 24 0x715272b021b021507120b296b19672b561a4918470837063506376536453815360b265829862b0628062543121b03190)) = box289_gram30_run32 := by decide +kernel

private theorem box289_gram30_run : box289_gram29_left.bind (run signs 56 0x715272b021b021507120b296b19672b561a4918470837063506376536453815360b265829862b0628062543121b031908230312064b961b943b898b693b692b682b632b691b681b621b690b6b496b296b096b286b175918486737653b453645381537153615365829052543182303120) = box289_gram30_run32 :=
  run_from_eq signs 32 24 0x715272b021b021507120b296b19672b561a4918470837063506376536453815360b265829862b0628062543121b031908230312064b961b943b898b693b692b682b632b691b681b621b690b6b496b296b096b286b175918486737653b453645381537153615365829052543182303120 box289_gram30_run0_eq (box289_gram30_run32_eq)

def box289_gram30 : Tree 12 := .close 56 0x715272b021b021507120b296b19672b561a4918470837063506376536453815360b265829862b0628062543121b031908230312064b961b943b898b693b692b682b632b691b681b621b690b6b496b296b096b286b175918486737653b453645381537153615365829052543182303120
theorem box289_gram30_checked : box289_gram30.checkToFrom signs ((TwelveFrame.finish placements) bounds289) box289_gram29_left = true :=
  Tree.checkToFrom_close_eq box289_gram30_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
