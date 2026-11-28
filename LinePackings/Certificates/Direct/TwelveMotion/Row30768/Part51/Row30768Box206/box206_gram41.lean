module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.Bounds

/-! # Motion replay on coherence interval 206
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box206_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram1_right.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box206_gram41_run0 : Option (Grid 12) := box206_gram41_run0Rows.map Grid.ofRows
private theorem box206_gram41_run0_eq : (box206_gram1_right.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130)) = box206_gram41_run0 := by decide +kernel

private def box206_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram41_run0.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853))).map Grid.toRows)
private def box206_gram41_run8 : Option (Grid 12) := box206_gram41_run8Rows.map Grid.ofRows
private theorem box206_gram41_run8_eq : (box206_gram41_run0.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853)) = box206_gram41_run8 := by decide +kernel

private def box206_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram41_run8.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a8))).map Grid.toRows)
private def box206_gram41_run16 : Option (Grid 12) := box206_gram41_run16Rows.map Grid.ofRows
private theorem box206_gram41_run16_eq : (box206_gram41_run8.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a8)) = box206_gram41_run16 := by decide +kernel

private def box206_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram41_run16.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a981806150617651))).map Grid.toRows)
private def box206_gram41_run24 : Option (Grid 12) := box206_gram41_run24Rows.map Grid.ofRows
private theorem box206_gram41_run24_eq : (box206_gram41_run16.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a981806150617651)) = box206_gram41_run24 := by decide +kernel

private def box206_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram41_run24.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953))).map Grid.toRows)
private def box206_gram41_run32 : Option (Grid 12) := box206_gram41_run32Rows.map Grid.ofRows
private theorem box206_gram41_run32_eq : (box206_gram41_run24.bind (run (encodedSigns sides) 8 0x97b19751753191707310b1a871a43154a893a79391839083a953)) = box206_gram41_run32 := by decide +kernel

private def box206_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram41_run32.bind (run (encodedSigns sides) 5 0x97b19751753191707310))).map Grid.toRows)
private def box206_gram41_run40 : Option (Grid 12) := box206_gram41_run40Rows.map Grid.ofRows
private theorem box206_gram41_run40_eq : (box206_gram41_run32.bind (run (encodedSigns sides) 5 0x97b19751753191707310)) = box206_gram41_run40 := by decide +kernel

private theorem box206_gram41_run : box206_gram1_right.bind (run (encodedSigns sides) 45 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130) = box206_gram41_run40 :=
  run_from_eq (encodedSigns sides) 8 37 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130 box206_gram41_run0_eq (run_from_eq (encodedSigns sides) 8 29 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853 box206_gram41_run8_eq (run_from_eq (encodedSigns sides) 8 21 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a8 box206_gram41_run16_eq (run_from_eq (encodedSigns sides) 8 13 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a981806150617651 box206_gram41_run24_eq (run_from_eq (encodedSigns sides) 8 5 0x97b19751753191707310b1a871a43154a893a79391839083a953 box206_gram41_run32_eq (box206_gram41_run40_eq)))))

def box206_gram41 : Tree 12 := .close 45 0x97b19751753191707310b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130
theorem box206_gram41_checked : box206_gram41.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram1_right = true :=
  Tree.checkToFrom_close_eq box206_gram41_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
