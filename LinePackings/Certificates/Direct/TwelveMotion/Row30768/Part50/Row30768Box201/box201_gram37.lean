module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.Bounds

/-! # Motion replay on coherence interval 201
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box201_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram1_right.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box201_gram37_run0 : Option (Grid 12) := box201_gram37_run0Rows.map Grid.ofRows
private theorem box201_gram37_run0_eq : (box201_gram1_right.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130)) = box201_gram37_run0 := by decide +kernel

private def box201_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram37_run0.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853))).map Grid.toRows)
private def box201_gram37_run8 : Option (Grid 12) := box201_gram37_run8Rows.map Grid.ofRows
private theorem box201_gram37_run8_eq : (box201_gram37_run0.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853)) = box201_gram37_run8 := by decide +kernel

private def box201_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram37_run8.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a8))).map Grid.toRows)
private def box201_gram37_run16 : Option (Grid 12) := box201_gram37_run16Rows.map Grid.ofRows
private theorem box201_gram37_run16_eq : (box201_gram37_run8.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a8)) = box201_gram37_run16 := by decide +kernel

private def box201_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram37_run16.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a981806150617651))).map Grid.toRows)
private def box201_gram37_run24 : Option (Grid 12) := box201_gram37_run24Rows.map Grid.ofRows
private theorem box201_gram37_run24_eq : (box201_gram37_run16.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a981806150617651)) = box201_gram37_run24 := by decide +kernel

private def box201_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram37_run24.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953))).map Grid.toRows)
private def box201_gram37_run32 : Option (Grid 12) := box201_gram37_run32Rows.map Grid.ofRows
private theorem box201_gram37_run32_eq : (box201_gram37_run24.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953)) = box201_gram37_run32 := by decide +kernel

private def box201_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram37_run32.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8))).map Grid.toRows)
private def box201_gram37_run40 : Option (Grid 12) := box201_gram37_run40Rows.map Grid.ofRows
private theorem box201_gram37_run40_eq : (box201_gram37_run32.bind (run (encodedSigns sides) 8 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8)) = box201_gram37_run40 := by decide +kernel

private def box201_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram37_run40.bind (run (encodedSigns sides) 7 0x805380b2b891b0915371b271b071))).map Grid.toRows)
private def box201_gram37_run48 : Option (Grid 12) := box201_gram37_run48Rows.map Grid.ofRows
private theorem box201_gram37_run48_eq : (box201_gram37_run40.bind (run (encodedSigns sides) 7 0x805380b2b891b0915371b271b071)) = box201_gram37_run48 := by decide +kernel

private theorem box201_gram37_run : box201_gram1_right.bind (run (encodedSigns sides) 55 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130) = box201_gram37_run48 :=
  run_from_eq (encodedSigns sides) 8 47 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130 box201_gram37_run0_eq (run_from_eq (encodedSigns sides) 8 39 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853 box201_gram37_run8_eq (run_from_eq (encodedSigns sides) 8 31 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a8 box201_gram37_run16_eq (run_from_eq (encodedSigns sides) 8 23 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a981806150617651 box201_gram37_run24_eq (run_from_eq (encodedSigns sides) 8 15 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953 box201_gram37_run32_eq (run_from_eq (encodedSigns sides) 8 7 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8 box201_gram37_run40_eq (box201_gram37_run48_eq))))))

def box201_gram37 : Tree 12 := .close 55 0x805380b2b891b0915371b271b071b26150616531759091707310631065a8b1a871a43154a893a79391839083a953985380537062b891a9818061506176514351a54153417531653173106310b1a843a681a6918571a43154b89391839853a153a7b16381435153416021a1302130
theorem box201_gram37_checked : box201_gram37.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram1_right = true :=
  Tree.checkToFrom_close_eq box201_gram37_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
