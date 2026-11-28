module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.Bounds

/-! # Motion replay on coherence interval 202
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box202_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram1_right.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box202_gram37_run0 : Option (Grid 12) := box202_gram37_run0Rows.map Grid.ofRows
private theorem box202_gram37_run0_eq : (box202_gram1_right.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130)) = box202_gram37_run0 := by decide +kernel

private def box202_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram37_run0.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853))).map Grid.toRows)
private def box202_gram37_run8 : Option (Grid 12) := box202_gram37_run8Rows.map Grid.ofRows
private theorem box202_gram37_run8_eq : (box202_gram37_run0.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853)) = box202_gram37_run8 := by decide +kernel

private def box202_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram37_run8.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310))).map Grid.toRows)
private def box202_gram37_run16 : Option (Grid 12) := box202_gram37_run16Rows.map Grid.ofRows
private theorem box202_gram37_run16_eq : (box202_gram37_run8.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310)) = box202_gram37_run16 := by decide +kernel

private def box202_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram37_run16.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a681806150617651))).map Grid.toRows)
private def box202_gram37_run24 : Option (Grid 12) := box202_gram37_run24Rows.map Grid.ofRows
private theorem box202_gram37_run24_eq : (box202_gram37_run16.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a681806150617651)) = box202_gram37_run24 := by decide +kernel

private def box202_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram37_run24.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a9539853))).map Grid.toRows)
private def box202_gram37_run32 : Option (Grid 12) := box202_gram37_run32Rows.map Grid.ofRows
private theorem box202_gram37_run32_eq : (box202_gram37_run24.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a9539853)) = box202_gram37_run32 := by decide +kernel

private def box202_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram37_run32.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a8))).map Grid.toRows)
private def box202_gram37_run40 : Option (Grid 12) := box202_gram37_run40Rows.map Grid.ofRows
private theorem box202_gram37_run40_eq : (box202_gram37_run32.bind (run (encodedSigns sides) 8 0x974397b19451735143517590917031507310b1a8)) = box202_gram37_run40 := by decide +kernel

private def box202_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram37_run40.bind (run (encodedSigns sides) 2 0x974397b1))).map Grid.toRows)
private def box202_gram37_run48 : Option (Grid 12) := box202_gram37_run48Rows.map Grid.ofRows
private theorem box202_gram37_run48_eq : (box202_gram37_run40.bind (run (encodedSigns sides) 2 0x974397b1)) = box202_gram37_run48 := by decide +kernel

private theorem box202_gram37_run : box202_gram1_right.bind (run (encodedSigns sides) 50 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130) = box202_gram37_run48 :=
  run_from_eq (encodedSigns sides) 8 42 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130 box202_gram37_run0_eq (run_from_eq (encodedSigns sides) 8 34 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853 box202_gram37_run8_eq (run_from_eq (encodedSigns sides) 8 26 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310 box202_gram37_run16_eq (run_from_eq (encodedSigns sides) 8 18 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a681806150617651 box202_gram37_run24_eq (run_from_eq (encodedSigns sides) 8 10 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a9539853 box202_gram37_run32_eq (run_from_eq (encodedSigns sides) 8 2 0x974397b19451735143517590917031507310b1a8 box202_gram37_run40_eq (box202_gram37_run48_eq))))))

def box202_gram37 : Tree 12 := .close 50 0x974397b19451735143517590917031507310b1a843a671a4a893a79391839083a953985380537062b891a981a6818061506176516451a541534175316531917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130
theorem box202_gram37_checked : box202_gram37.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram1_right = true :=
  Tree.checkToFrom_close_eq box202_gram37_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
