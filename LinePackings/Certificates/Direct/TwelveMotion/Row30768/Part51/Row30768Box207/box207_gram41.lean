module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.Bounds

/-! # Motion replay on coherence interval 207
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box207_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram1_right.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box207_gram41_run0 : Option (Grid 12) := box207_gram41_run0Rows.map Grid.ofRows
private theorem box207_gram41_run0_eq : (box207_gram1_right.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154a153a7b16381435153416021a1302130)) = box207_gram41_run0 := by decide +kernel

private def box207_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram41_run0.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154))).map Grid.toRows)
private def box207_gram41_run8 : Option (Grid 12) := box207_gram41_run8Rows.map Grid.ofRows
private theorem box207_gram41_run8_eq : (box207_gram41_run0.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154)) = box207_gram41_run8 := by decide +kernel

private def box207_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram41_run8.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a7627062a261806150617651435153417531))).map Grid.toRows)
private def box207_gram41_run16 : Option (Grid 12) := box207_gram41_run16Rows.map Grid.ofRows
private theorem box207_gram41_run16_eq : (box207_gram41_run8.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a7627062a261806150617651435153417531)) = box207_gram41_run16 := by decide +kernel

private def box207_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram41_run16.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a762))).map Grid.toRows)
private def box207_gram41_run24 : Option (Grid 12) := box207_gram41_run24Rows.map Grid.ofRows
private theorem box207_gram41_run24_eq : (box207_gram41_run16.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053a762)) = box207_gram41_run24 := by decide +kernel

private def box207_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram41_run24.bind (run (encodedSigns sides) 1 0x7351))).map Grid.toRows)
private def box207_gram41_run32 : Option (Grid 12) := box207_gram41_run32Rows.map Grid.ofRows
private theorem box207_gram41_run32_eq : (box207_gram41_run24.bind (run (encodedSigns sides) 1 0x7351)) = box207_gram41_run32 := by decide +kernel

private theorem box207_gram41_run : box207_gram1_right.bind (run (encodedSigns sides) 33 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154a153a7b16381435153416021a1302130) = box207_gram41_run32 :=
  run_from_eq (encodedSigns sides) 8 25 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154a153a7b16381435153416021a1302130 box207_gram41_run0_eq (run_from_eq (encodedSigns sides) 8 17 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154 box207_gram41_run8_eq (run_from_eq (encodedSigns sides) 8 9 0x73517590731071a43154908398538053a7627062a261806150617651435153417531 box207_gram41_run16_eq (run_from_eq (encodedSigns sides) 8 1 0x73517590731071a43154908398538053a762 box207_gram41_run24_eq (box207_gram41_run32_eq))))

def box207_gram41 : Tree 12 := .close 33 0x73517590731071a43154908398538053a7627062a2618061506176514351534175316531a2307310631043a681a671a43154a153a7b16381435153416021a1302130
theorem box207_gram41_checked : box207_gram41.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram1_right = true :=
  Tree.checkToFrom_close_eq box207_gram41_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
