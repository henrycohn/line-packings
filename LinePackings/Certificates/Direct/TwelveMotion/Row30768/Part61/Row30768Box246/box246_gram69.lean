module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.Bounds

/-! # Motion replay on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box246_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram68_left.bind (run (encodedSigns sides) 32 0x43a6a574a1436381a73143a6a186a14386726381643143a6763164318195a9857394a5749183a86363819451a7319170a18681957154918370828672873176317531803175908195b094715491839083805350417531803140317590439780957394905363814351504140317310))).map Grid.toRows)
private def box246_gram69_run0 : Option (Grid 12) := box246_gram69_run0Rows.map Grid.ofRows
private theorem box246_gram69_run0_eq : (box246_gram68_left.bind (run (encodedSigns sides) 32 0x43a6a574a1436381a73143a6a186a14386726381643143a6763164318195a9857394a5749183a86363819451a7319170a18681957154918370828672873176317531803175908195b094715491839083805350417531803140317590439780957394905363814351504140317310)) = box246_gram69_run0 := by decide +kernel

private def box246_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram69_run0.bind (run (encodedSigns sides) 23 0x43a6a574a1436381a73143a6a186a14386726381643143a6763164318195a9857394a5749183a86363819451a731))).map Grid.toRows)
private def box246_gram69_run32 : Option (Grid 12) := box246_gram69_run32Rows.map Grid.ofRows
private theorem box246_gram69_run32_eq : (box246_gram69_run0.bind (run (encodedSigns sides) 23 0x43a6a574a1436381a73143a6a186a14386726381643143a6763164318195a9857394a5749183a86363819451a731)) = box246_gram69_run32 := by decide +kernel

private theorem box246_gram69_run : box246_gram68_left.bind (run (encodedSigns sides) 55 0x43a6a574a1436381a73143a6a186a14386726381643143a6763164318195a9857394a5749183a86363819451a7319170a18681957154918370828672873176317531803175908195b094715491839083805350417531803140317590439780957394905363814351504140317310) = box246_gram69_run32 :=
  run_from_eq (encodedSigns sides) 32 23 0x43a6a574a1436381a73143a6a186a14386726381643143a6763164318195a9857394a5749183a86363819451a7319170a18681957154918370828672873176317531803175908195b094715491839083805350417531803140317590439780957394905363814351504140317310 box246_gram69_run0_eq (box246_gram69_run32_eq)

private def box246_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram69_run32 0 0 3 5 (-102866997869588) false).map Grid.toRows)
private def box246_gram69_left : Option (Grid 12) := box246_gram69_leftRows.map Grid.ofRows
private theorem box246_gram69_left_eq : splitChild? (encodedSigns sides) box246_gram69_run32 0 0 3 5 (-102866997869588) false = box246_gram69_left := by decide +kernel

private def box246_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram69_run32 0 0 3 5 (-102866997869588) true).map Grid.toRows)
private def box246_gram69_right : Option (Grid 12) := box246_gram69_rightRows.map Grid.ofRows
private theorem box246_gram69_right_eq : splitChild? (encodedSigns sides) box246_gram69_run32 0 0 3 5 (-102866997869588) true = box246_gram69_right := by decide +kernel

private def box246_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram69_left.bind (run (encodedSigns sides) 32 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b89163817631643143a6b186b8a581957394a57471549183867263819451a731763175316431a1868195739471549183b8719451759081959183908398538053a143))).map Grid.toRows)
private def box246_gram70_run0 : Option (Grid 12) := box246_gram70_run0Rows.map Grid.ofRows
private theorem box246_gram70_run0_eq : (box246_gram69_left.bind (run (encodedSigns sides) 32 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b89163817631643143a6b186b8a581957394a57471549183867263819451a731763175316431a1868195739471549183b8719451759081959183908398538053a143)) = box246_gram70_run0 := by decide +kernel

private def box246_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram70_run0.bind (run (encodedSigns sides) 32 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b891))).map Grid.toRows)
private def box246_gram70_run32 : Option (Grid 12) := box246_gram70_run32Rows.map Grid.ofRows
private theorem box246_gram70_run32_eq : (box246_gram70_run0.bind (run (encodedSigns sides) 32 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b891)) = box246_gram70_run32 := by decide +kernel

private def box246_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram70_run32.bind (run (encodedSigns sides) 5 0x43a6b0916381643143a6))).map Grid.toRows)
private def box246_gram70_run64 : Option (Grid 12) := box246_gram70_run64Rows.map Grid.ofRows
private theorem box246_gram70_run64_eq : (box246_gram70_run32.bind (run (encodedSigns sides) 5 0x43a6b0916381643143a6)) = box246_gram70_run64 := by decide +kernel

private theorem box246_gram70_run : box246_gram69_left.bind (run (encodedSigns sides) 69 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b89163817631643143a6b186b8a581957394a57471549183867263819451a731763175316431a1868195739471549183b8719451759081959183908398538053a143) = box246_gram70_run64 :=
  run_from_eq (encodedSigns sides) 32 37 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b89163817631643143a6b186b8a581957394a57471549183867263819451a731763175316431a1868195739471549183b8719451759081959183908398538053a143 box246_gram70_run0_eq (run_from_eq (encodedSigns sides) 32 5 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b891 box246_gram70_run32_eq (box246_gram70_run64_eq))

private def box246_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram70_run64 0 0 1 3 (40315915989468) false).map Grid.toRows)
private def box246_gram70_left : Option (Grid 12) := box246_gram70_leftRows.map Grid.ofRows
private theorem box246_gram70_left_eq : splitChild? (encodedSigns sides) box246_gram70_run64 0 0 1 3 (40315915989468) false = box246_gram70_left := by decide +kernel

private def box246_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram70_run64 0 0 1 3 (40315915989468) true).map Grid.toRows)
private def box246_gram70_right : Option (Grid 12) := box246_gram70_rightRows.map Grid.ofRows
private theorem box246_gram70_right_eq : splitChild? (encodedSigns sides) box246_gram70_run64 0 0 1 3 (40315915989468) true = box246_gram70_right := by decide +kernel

private def box246_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram70_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310))).map Grid.toRows)
private def box246_gram71_run0 : Option (Grid 12) := box246_gram71_run0Rows.map Grid.ofRows
private theorem box246_gram71_run0_eq : (box246_gram70_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310)) = box246_gram71_run0 := by decide +kernel

private theorem box246_gram71_run : box246_gram70_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310) = box246_gram71_run0 :=
  box246_gram71_run0_eq

def box246_gram71 : Tree 12 := .close 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310
private theorem box246_gram71_checked : box246_gram71.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram70_left = true :=
  Tree.checkToFrom_close_eq box246_gram71_run (by decide +kernel)

private def box246_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram70_right.bind (run (encodedSigns sides) 23 0xa8b6b8938672a681b381b8617631b1a8b186b8a5b3a57394a574a893a943a143867263814351a73176317531b590))).map Grid.toRows)
private def box246_gram72_run0 : Option (Grid 12) := box246_gram72_run0Rows.map Grid.ofRows
private theorem box246_gram72_run0_eq : (box246_gram70_right.bind (run (encodedSigns sides) 23 0xa8b6b8938672a681b381b8617631b1a8b186b8a5b3a57394a574a893a943a143867263814351a73176317531b590)) = box246_gram72_run0 := by decide +kernel

private theorem box246_gram72_run : box246_gram70_right.bind (run (encodedSigns sides) 23 0xa8b6b8938672a681b381b8617631b1a8b186b8a5b3a57394a574a893a943a143867263814351a73176317531b590) = box246_gram72_run0 :=
  box246_gram72_run0_eq

def box246_gram72 : Tree 12 := .close 23 0xa8b6b8938672a681b381b8617631b1a8b186b8a5b3a57394a574a893a943a143867263814351a73176317531b590
private theorem box246_gram72_checked : box246_gram72.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram70_right = true :=
  Tree.checkToFrom_close_eq box246_gram72_run (by decide +kernel)

def box246_gram70 : Tree 12 := .split 69 0x43a6b0916381643143a6b186b8a5a574a893a9538672a73176316431b59043a6a574a143b0916381b071a73143a6b186a186a893a953a1438672b89163817631643143a6b1868672b89163817631643143a6b186b8a581957394a57471549183867263819451a731763175316431a1868195739471549183b8719451759081959183908398538053a143 1 3 (40315915989468) box246_gram71 box246_gram72
private theorem box246_gram70_checked : box246_gram70.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram69_left = true :=
  Tree.checkToFrom_split_eq box246_gram70_run box246_gram70_left_eq box246_gram70_right_eq box246_gram71_checked box246_gram72_checked

private def box246_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram69_right.bind (run (encodedSigns sides) 32 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b57065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a143b871735143516051a73175316531b5707350))).map Grid.toRows)
private def box246_gram73_run0 : Option (Grid 12) := box246_gram73_run0Rows.map Grid.ofRows
private theorem box246_gram73_run0_eq : (box246_gram69_right.bind (run (encodedSigns sides) 32 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b57065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a143b871735143516051a73175316531b5707350)) = box246_gram73_run0 := by decide +kernel

private def box246_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram73_run0.bind (run (encodedSigns sides) 7 0xb1a8b8a6b186b865a893a953a153))).map Grid.toRows)
private def box246_gram73_run32 : Option (Grid 12) := box246_gram73_run32Rows.map Grid.ofRows
private theorem box246_gram73_run32_eq : (box246_gram73_run0.bind (run (encodedSigns sides) 7 0xb1a8b8a6b186b865a893a953a153)) = box246_gram73_run32 := by decide +kernel

private theorem box246_gram73_run : box246_gram69_right.bind (run (encodedSigns sides) 39 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b57065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a143b871735143516051a73175316531b5707350) = box246_gram73_run32 :=
  run_from_eq (encodedSigns sides) 32 7 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b57065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a143b871735143516051a73175316531b5707350 box246_gram73_run0_eq (box246_gram73_run32_eq)

def box246_gram73 : Tree 12 := .close 39 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b57065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a143b871735143516051a73175316531b5707350
private theorem box246_gram73_checked : box246_gram73.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram69_right = true :=
  Tree.checkToFrom_close_eq box246_gram73_run (by decide +kernel)

def box246_gram69 : Tree 12 := .split 55 0x43a6a574a1436381a73143a6a186a14386726381643143a6763164318195a9857394a5749183a86363819451a7319170a18681957154918370828672873176317531803175908195b094715491839083805350417531803140317590439780957394905363814351504140317310 3 5 (-102866997869588) box246_gram70 box246_gram73
theorem box246_gram69_checked : box246_gram69.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram68_left = true :=
  Tree.checkToFrom_split_eq box246_gram69_run box246_gram69_left_eq box246_gram69_right_eq box246_gram70_checked box246_gram73_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
