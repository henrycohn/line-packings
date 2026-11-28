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

private def box243_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram48_right.bind (run signs 32 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645381539543658293b15431ba70a97031208210))).map Grid.toRows)
private def box243_gram54_run0 : Option (Grid 12) := box243_gram54_run0Rows.map Grid.ofRows
private theorem box243_gram54_run0_eq : (box243_gram48_right.bind (run signs 32 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645381539543658293b15431ba70a97031208210)) = box243_gram54_run0 := by decide +kernel

private def box243_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram54_run0.bind (run signs 6 0x645265315431312061ba42b9))).map Grid.toRows)
private def box243_gram54_run32 : Option (Grid 12) := box243_gram54_run32Rows.map Grid.ofRows
private theorem box243_gram54_run32_eq : (box243_gram54_run0.bind (run signs 6 0x645265315431312061ba42b9)) = box243_gram54_run32 := by decide +kernel

private theorem box243_gram54_run : box243_gram48_right.bind (run signs 38 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645381539543658293b15431ba70a97031208210) = box243_gram54_run32 :=
  run_from_eq signs 32 6 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645381539543658293b15431ba70a97031208210 box243_gram54_run0_eq (box243_gram54_run32_eq)

def box243_gram54 : Tree 12 := .close 38 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645381539543658293b15431ba70a97031208210
theorem box243_gram54_checked : box243_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds243) box243_gram48_right = true :=
  Tree.checkToFrom_close_eq box243_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
