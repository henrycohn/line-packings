module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

/-! # Motion replay on coherence interval 216
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box216_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram1_right.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b89391839853a153a7b1635143515341a1302130))).map Grid.toRows)
private def box216_gram45_run0 : Option (Grid 12) := box216_gram45_run0Rows.map Grid.ofRows
private theorem box216_gram45_run0_eq : (box216_gram1_right.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b89391839853a153a7b1635143515341a1302130)) = box216_gram45_run0 := by decide +kernel

private def box216_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram45_run0.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b8939183))).map Grid.toRows)
private def box216_gram45_run8 : Option (Grid 12) := box216_gram45_run8Rows.map Grid.ofRows
private theorem box216_gram45_run8_eq : (box216_gram45_run0.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b8939183)) = box216_gram45_run8 := by decide +kernel

private def box216_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram45_run8.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310))).map Grid.toRows)
private def box216_gram45_run16 : Option (Grid 12) := box216_gram45_run16Rows.map Grid.ofRows
private theorem box216_gram45_run16_eq : (box216_gram45_run8.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310)) = box216_gram45_run16 := by decide +kernel

private def box216_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram45_run16.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b891))).map Grid.toRows)
private def box216_gram45_run24 : Option (Grid 12) := box216_gram45_run24Rows.map Grid.ofRows
private theorem box216_gram45_run24_eq : (box216_gram45_run16.bind (run (encodedSigns sides) 8 0x71b991b8b19881a69785918571a4759391839853738287b1b891)) = box216_gram45_run24 := by decide +kernel

private def box216_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram45_run24.bind (run (encodedSigns sides) 5 0x71b991b8b19881a69785))).map Grid.toRows)
private def box216_gram45_run32 : Option (Grid 12) := box216_gram45_run32Rows.map Grid.ofRows
private theorem box216_gram45_run32_eq : (box216_gram45_run24.bind (run (encodedSigns sides) 5 0x71b991b8b19881a69785)) = box216_gram45_run32 := by decide +kernel

private theorem box216_gram45_run : box216_gram1_right.bind (run (encodedSigns sides) 37 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b89391839853a153a7b1635143515341a1302130) = box216_gram45_run32 :=
  run_from_eq (encodedSigns sides) 8 29 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b89391839853a153a7b1635143515341a1302130 box216_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 21 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b8939183 box216_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 13 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310 box216_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 5 0x71b991b8b19881a69785918571a4759391839853738287b1b891 box216_gram45_run24_eq (box216_gram45_run32_eq))))

def box216_gram45 : Tree 12 := .close 37 0x71b991b8b19881a69785918571a4759391839853738287b1b8919781a681b8715341a731753187217310b1a843a681a6918571a43154b89391839853a153a7b1635143515341a1302130
theorem box216_gram45_checked : box216_gram45.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram1_right = true :=
  Tree.checkToFrom_close_eq box216_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
