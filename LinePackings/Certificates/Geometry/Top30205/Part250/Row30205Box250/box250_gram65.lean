module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

/-! # Gram and frame checks on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram61_right.bind (run signs 32 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645395439143658293b15431ba70a97031208210))).map Grid.toRows)
private def box250_gram65_run0 : Option (Grid 12) := box250_gram65_run0Rows.map Grid.ofRows
private theorem box250_gram65_run0_eq : (box250_gram61_right.bind (run signs 32 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645395439143658293b15431ba70a97031208210)) = box250_gram65_run0 := by decide +kernel

private def box250_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram65_run0.bind (run signs 6 0x645265315431312061ba42b9))).map Grid.toRows)
private def box250_gram65_run32 : Option (Grid 12) := box250_gram65_run32Rows.map Grid.ofRows
private theorem box250_gram65_run32_eq : (box250_gram65_run0.bind (run signs 6 0x645265315431312061ba42b9)) = box250_gram65_run32 := by decide +kernel

private theorem box250_gram65_run : box250_gram61_right.bind (run signs 38 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645395439143658293b15431ba70a97031208210) = box250_gram65_run32 :=
  run_from_eq signs 32 6 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645395439143658293b15431ba70a97031208210 box250_gram65_run0_eq (box250_gram65_run32_eq)

def box250_gram65 : Tree 12 := .close 38 0x645265315431312061ba42b921b943b853b732b631b6b296a196ba866485b26592654265b165a894918495b385b365b361b3b4938653b453645395439143658293b15431ba70a97031208210
theorem box250_gram65_checked : box250_gram65.checkToFrom signs ((TwelveFrame.finish placements) bounds250) box250_gram61_right = true :=
  Tree.checkToFrom_close_eq box250_gram65_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
