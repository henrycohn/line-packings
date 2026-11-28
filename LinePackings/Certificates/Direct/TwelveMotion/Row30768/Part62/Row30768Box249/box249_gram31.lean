module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

/-! # Motion replay on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram30_left.bind (run (encodedSigns sides) 32 0xa6b8b186a186a2b5b3a5b0a5a5742154a893a953a782a082b8908790b5907590b250a250a730a130a6b852a842b7a2b5b0a57394a574a0827082b052b3817381b871b451653197b0b8908790b5907590a73052a8b186a2b5b0a5a574b05297b0b890b590759052a8a2b5a082b05252a8a2b552a8))).map Grid.toRows)
private def box249_gram31_run0 : Option (Grid 12) := box249_gram31_run0Rows.map Grid.ofRows
private theorem box249_gram31_run0_eq : (box249_gram30_left.bind (run (encodedSigns sides) 32 0xa6b8b186a186a2b5b3a5b0a5a5742154a893a953a782a082b8908790b5907590b250a250a730a130a6b852a842b7a2b5b0a57394a574a0827082b052b3817381b871b451653197b0b8908790b5907590a73052a8b186a2b5b0a5a574b05297b0b890b590759052a8a2b5a082b05252a8a2b552a8)) = box249_gram31_run0 := by decide +kernel

private def box249_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram31_run0.bind (run (encodedSigns sides) 26 0xa6b8b186a186a2b5b3a5b0a5a5742154a893a953a782a082b8908790b5907590b250a250a730a130a6b852a842b7a2b5b0a57394))).map Grid.toRows)
private def box249_gram31_run32 : Option (Grid 12) := box249_gram31_run32Rows.map Grid.ofRows
private theorem box249_gram31_run32_eq : (box249_gram31_run0.bind (run (encodedSigns sides) 26 0xa6b8b186a186a2b5b3a5b0a5a5742154a893a953a782a082b8908790b5907590b250a250a730a130a6b852a842b7a2b5b0a57394)) = box249_gram31_run32 := by decide +kernel

private theorem box249_gram31_run : box249_gram30_left.bind (run (encodedSigns sides) 58 0xa6b8b186a186a2b5b3a5b0a5a5742154a893a953a782a082b8908790b5907590b250a250a730a130a6b852a842b7a2b5b0a57394a574a0827082b052b3817381b871b451653197b0b8908790b5907590a73052a8b186a2b5b0a5a574b05297b0b890b590759052a8a2b5a082b05252a8a2b552a8) = box249_gram31_run32 :=
  run_from_eq (encodedSigns sides) 32 26 0xa6b8b186a186a2b5b3a5b0a5a5742154a893a953a782a082b8908790b5907590b250a250a730a130a6b852a842b7a2b5b0a57394a574a0827082b052b3817381b871b451653197b0b8908790b5907590a73052a8b186a2b5b0a5a574b05297b0b890b590759052a8a2b5a082b05252a8a2b552a8 box249_gram31_run0_eq (box249_gram31_run32_eq)

def box249_gram31 : Tree 12 := .close 58 0xa6b8b186a186a2b5b3a5b0a5a5742154a893a953a782a082b8908790b5907590b250a250a730a130a6b852a842b7a2b5b0a57394a574a0827082b052b3817381b871b451653197b0b8908790b5907590a73052a8b186a2b5b0a5a574b05297b0b890b590759052a8a2b5a082b05252a8a2b552a8
theorem box249_gram31_checked : box249_gram31.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram30_left = true :=
  Tree.checkToFrom_close_eq box249_gram31_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
