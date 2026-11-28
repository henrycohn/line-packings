module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

/-! # Motion replay on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram47_right.bind (run (encodedSigns sides) 32 0x907490837062604264318031603197b042978195948592839183908376437062b0916381b07176318431643180316031403197b03280925032507310b18681957394918390837643714370828672b8916381b0714351763164318031503197b0879073507310))).map Grid.toRows)
private def box251_gram51_run0 : Option (Grid 12) := box251_gram51_run0Rows.map Grid.ofRows
private theorem box251_gram51_run0_eq : (box251_gram47_right.bind (run (encodedSigns sides) 32 0x907490837062604264318031603197b042978195948592839183908376437062b0916381b07176318431643180316031403197b03280925032507310b18681957394918390837643714370828672b8916381b0714351763164318031503197b0879073507310)) = box251_gram51_run0 := by decide +kernel

private def box251_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram51_run0.bind (run (encodedSigns sides) 19 0x907490837062604264318031603197b042978195948592839183908376437062b0916381b071))).map Grid.toRows)
private def box251_gram51_run32 : Option (Grid 12) := box251_gram51_run32Rows.map Grid.ofRows
private theorem box251_gram51_run32_eq : (box251_gram51_run0.bind (run (encodedSigns sides) 19 0x907490837062604264318031603197b042978195948592839183908376437062b0916381b071)) = box251_gram51_run32 := by decide +kernel

private theorem box251_gram51_run : box251_gram47_right.bind (run (encodedSigns sides) 51 0x907490837062604264318031603197b042978195948592839183908376437062b0916381b07176318431643180316031403197b03280925032507310b18681957394918390837643714370828672b8916381b0714351763164318031503197b0879073507310) = box251_gram51_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0x907490837062604264318031603197b042978195948592839183908376437062b0916381b07176318431643180316031403197b03280925032507310b18681957394918390837643714370828672b8916381b0714351763164318031503197b0879073507310 box251_gram51_run0_eq (box251_gram51_run32_eq)

def box251_gram51 : Tree 12 := .close 51 0x907490837062604264318031603197b042978195948592839183908376437062b0916381b07176318431643180316031403197b03280925032507310b18681957394918390837643714370828672b8916381b0714351763164318031503197b0879073507310
theorem box251_gram51_checked : box251_gram51.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram47_right = true :=
  Tree.checkToFrom_close_eq box251_gram51_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
