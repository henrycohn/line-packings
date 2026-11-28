module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part309.Row30205Box309.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part309.Row30205Box309.Bounds

/-! # Gram and frame checks on coherence interval 309
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box309_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box309_gram86_right.bind (run signs 32 0x504350624052605140515431312065b954b942b961b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box309_gram94_run0 : Option (Grid 12) := box309_gram94_run0Rows.map Grid.ofRows
private theorem box309_gram94_run0_eq : (box309_gram86_right.bind (run signs 32 0x504350624052605140515431312065b954b942b961b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120)) = box309_gram94_run0 := by decide +kernel

private def box309_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box309_gram94_run0.bind (run signs 3 0x504350624052))).map Grid.toRows)
private def box309_gram94_run32 : Option (Grid 12) := box309_gram94_run32Rows.map Grid.ofRows
private theorem box309_gram94_run32_eq : (box309_gram94_run0.bind (run signs 3 0x504350624052)) = box309_gram94_run32 := by decide +kernel

private theorem box309_gram94_run : box309_gram86_right.bind (run signs 35 0x504350624052605140515431312065b954b942b961b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120) = box309_gram94_run32 :=
  run_from_eq signs 32 3 0x504350624052605140515431312065b954b942b961b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120 box309_gram94_run0_eq (box309_gram94_run32_eq)

def box309_gram94 : Tree 12 := .close 35 0x504350624052605140515431312065b954b942b961b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120
theorem box309_gram94_checked : box309_gram94.checkToFrom signs ((TwelveFrame.finish placements) bounds309) box309_gram86_right = true :=
  Tree.checkToFrom_close_eq box309_gram94_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
