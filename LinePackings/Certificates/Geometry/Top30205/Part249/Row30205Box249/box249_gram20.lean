module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

/-! # Gram and frame checks on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram19_left.bind (run signs 32 0x842042b940b882b6b496b296b096b2868653645360b265829052543131903120821064b943b895b685b693b692b682b632b691b681b621b690b693a6b496b296b096b286b17591848653b453645381537153615365829052a3415431a97082303120))).map Grid.toRows)
private def box249_gram20_run0 : Option (Grid 12) := box249_gram20_run0Rows.map Grid.ofRows
private theorem box249_gram20_run0_eq : (box249_gram19_left.bind (run signs 32 0x842042b940b882b6b496b296b096b2868653645360b265829052543131903120821064b943b895b685b693b692b682b632b691b681b621b690b693a6b496b296b096b286b17591848653b453645381537153615365829052a3415431a97082303120)) = box249_gram20_run0 := by decide +kernel

private def box249_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram20_run0.bind (run signs 17 0x842042b940b882b6b496b296b096b2868653645360b2658290525431319031208210))).map Grid.toRows)
private def box249_gram20_run32 : Option (Grid 12) := box249_gram20_run32Rows.map Grid.ofRows
private theorem box249_gram20_run32_eq : (box249_gram20_run0.bind (run signs 17 0x842042b940b882b6b496b296b096b2868653645360b2658290525431319031208210)) = box249_gram20_run32 := by decide +kernel

private theorem box249_gram20_run : box249_gram19_left.bind (run signs 49 0x842042b940b882b6b496b296b096b2868653645360b265829052543131903120821064b943b895b685b693b692b682b632b691b681b621b690b693a6b496b296b096b286b17591848653b453645381537153615365829052a3415431a97082303120) = box249_gram20_run32 :=
  run_from_eq signs 32 17 0x842042b940b882b6b496b296b096b2868653645360b265829052543131903120821064b943b895b685b693b692b682b632b691b681b621b690b693a6b496b296b096b286b17591848653b453645381537153615365829052a3415431a97082303120 box249_gram20_run0_eq (box249_gram20_run32_eq)

def box249_gram20 : Tree 12 := .close 49 0x842042b940b882b6b496b296b096b2868653645360b265829052543131903120821064b943b895b685b693b692b682b632b691b681b621b690b693a6b496b296b096b286b17591848653b453645381537153615365829052a3415431a97082303120
theorem box249_gram20_checked : box249_gram20.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram19_left = true :=
  Tree.checkToFrom_close_eq box249_gram20_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
