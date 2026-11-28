module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

/-! # Motion replay on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130))).map Grid.toRows)
private def box254_gram94_run0 : Option (Grid 12) := box254_gram94_run0Rows.map Grid.ofRows
private theorem box254_gram94_run0_eq : (box254_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130)) = box254_gram94_run0 := by decide +kernel

private theorem box254_gram94_run : box254_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130) = box254_gram94_run0 :=
  box254_gram94_run0_eq

private def box254_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram94_run0 0 0 1 3 (92540493884060) false).map Grid.toRows)
private def box254_gram94_left : Option (Grid 12) := box254_gram94_leftRows.map Grid.ofRows
private theorem box254_gram94_left_eq : splitChild? (encodedSigns sides) box254_gram94_run0 0 0 1 3 (92540493884060) false = box254_gram94_left := by decide +kernel

private def box254_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram94_run0 0 0 1 3 (92540493884060) true).map Grid.toRows)
private def box254_gram94_right : Option (Grid 12) := box254_gram94_rightRows.map Grid.ofRows
private theorem box254_gram94_right_eq : splitChild? (encodedSigns sides) box254_gram94_run0 0 0 1 3 (92540493884060) true = box254_gram94_right := by decide +kernel

private def box254_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram94_left.bind (run (encodedSigns sides) 14 0x809550615341603165a843a6a86398536381645153416531a0316310))).map Grid.toRows)
private def box254_gram95_run0 : Option (Grid 12) := box254_gram95_run0Rows.map Grid.ofRows
private theorem box254_gram95_run0_eq : (box254_gram94_left.bind (run (encodedSigns sides) 14 0x809550615341603165a843a6a86398536381645153416531a0316310)) = box254_gram95_run0 := by decide +kernel

private theorem box254_gram95_run : box254_gram94_left.bind (run (encodedSigns sides) 14 0x809550615341603165a843a6a86398536381645153416531a0316310) = box254_gram95_run0 :=
  box254_gram95_run0_eq

private def box254_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram95_run0 0 0 3 5 (-112732205458777) false).map Grid.toRows)
private def box254_gram95_left : Option (Grid 12) := box254_gram95_leftRows.map Grid.ofRows
private theorem box254_gram95_left_eq : splitChild? (encodedSigns sides) box254_gram95_run0 0 0 3 5 (-112732205458777) false = box254_gram95_left := by decide +kernel

private def box254_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram95_run0 0 0 3 5 (-112732205458777) true).map Grid.toRows)
private def box254_gram95_right : Option (Grid 12) := box254_gram95_rightRows.map Grid.ofRows
private theorem box254_gram95_right_eq : splitChild? (encodedSigns sides) box254_gram95_run0 0 0 3 5 (-112732205458777) true = box254_gram95_right := by decide +kernel

private def box254_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531))).map Grid.toRows)
private def box254_gram96_run0 : Option (Grid 12) := box254_gram96_run0Rows.map Grid.ofRows
private theorem box254_gram96_run0_eq : (box254_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531)) = box254_gram96_run0 := by decide +kernel

private def box254_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083))).map Grid.toRows)
private def box254_gram96_run32 : Option (Grid 12) := box254_gram96_run32Rows.map Grid.ofRows
private theorem box254_gram96_run32_eq : (box254_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083)) = box254_gram96_run32 := by decide +kernel

private def box254_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram96_run32.bind (run (encodedSigns sides) 22 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a84097))).map Grid.toRows)
private def box254_gram96_run64 : Option (Grid 12) := box254_gram96_run64Rows.map Grid.ofRows
private theorem box254_gram96_run64_eq : (box254_gram96_run32.bind (run (encodedSigns sides) 22 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a84097)) = box254_gram96_run64 := by decide +kernel

private theorem box254_gram96_run : box254_gram95_left.bind (run (encodedSigns sides) 86 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531) = box254_gram96_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531 box254_gram96_run0_eq (run_from_eq (encodedSigns sides) 32 22 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083 box254_gram96_run32_eq (box254_gram96_run64_eq))

def box254_gram96 : Tree 12 := .close 86 0xb0977094b074908380539743708287b1b891b871b45150418731403197b0b590b570917075407310b1a8409781958095948571a473949183908398537082b8918491b091b07150615341a731873187909170731065a8b1a843a681a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531
private theorem box254_gram96_checked : box254_gram96.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram95_left = true :=
  Tree.checkToFrom_close_eq box254_gram96_run (by decide +kernel)

private def box254_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053))).map Grid.toRows)
private def box254_gram97_run0 : Option (Grid 12) := box254_gram97_run0Rows.map Grid.ofRows
private theorem box254_gram97_run0_eq : (box254_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053)) = box254_gram97_run0 := by decide +kernel

private theorem box254_gram97_run : box254_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053) = box254_gram97_run0 :=
  box254_gram97_run0_eq

private def box254_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram97_run0 0 0 1 3 (82190437868094) false).map Grid.toRows)
private def box254_gram97_left : Option (Grid 12) := box254_gram97_leftRows.map Grid.ofRows
private theorem box254_gram97_left_eq : splitChild? (encodedSigns sides) box254_gram97_run0 0 0 1 3 (82190437868094) false = box254_gram97_left := by decide +kernel

private def box254_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram97_run0 0 0 1 3 (82190437868094) true).map Grid.toRows)
private def box254_gram97_right : Option (Grid 12) := box254_gram97_rightRows.map Grid.ofRows
private theorem box254_gram97_right_eq : splitChild? (encodedSigns sides) box254_gram97_run0 0 0 1 3 (82190437868094) true = box254_gram97_right := by decide +kernel

private def box254_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram97_left.bind (run (encodedSigns sides) 4 0x8431918381534351))).map Grid.toRows)
private def box254_gram98_run0 : Option (Grid 12) := box254_gram98_run0Rows.map Grid.ofRows
private theorem box254_gram98_run0_eq : (box254_gram97_left.bind (run (encodedSigns sides) 4 0x8431918381534351)) = box254_gram98_run0 := by decide +kernel

private theorem box254_gram98_run : box254_gram97_left.bind (run (encodedSigns sides) 4 0x8431918381534351) = box254_gram98_run0 :=
  box254_gram98_run0_eq

private def box254_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram98_run0 0 0 3 5 (-106326908752860) false).map Grid.toRows)
private def box254_gram98_left : Option (Grid 12) := box254_gram98_leftRows.map Grid.ofRows
private theorem box254_gram98_left_eq : splitChild? (encodedSigns sides) box254_gram98_run0 0 0 3 5 (-106326908752860) false = box254_gram98_left := by decide +kernel

private def box254_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram98_run0 0 0 3 5 (-106326908752860) true).map Grid.toRows)
private def box254_gram98_right : Option (Grid 12) := box254_gram98_rightRows.map Grid.ofRows
private theorem box254_gram98_right_eq : splitChild? (encodedSigns sides) box254_gram98_run0 0 0 3 5 (-106326908752860) true = box254_gram98_right := by decide +kernel

private def box254_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094715470828672b891b091b07187317631879075909170974075407310b1a840979485739471947094b0a3b893a893a9537082a54184314031879081959485908398538453a1539153a053805343515031))).map Grid.toRows)
private def box254_gram99_run0 : Option (Grid 12) := box254_gram99_run0Rows.map Grid.ofRows
private theorem box254_gram99_run0_eq : (box254_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094715470828672b891b091b07187317631879075909170974075407310b1a840979485739471947094b0a3b893a893a9537082a54184314031879081959485908398538453a1539153a053805343515031)) = box254_gram99_run0 := by decide +kernel

private def box254_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram99_run0.bind (run (encodedSigns sides) 14 0x10b7b197b097b18681957094715470828672b891b091b07187317631))).map Grid.toRows)
private def box254_gram99_run32 : Option (Grid 12) := box254_gram99_run32Rows.map Grid.ofRows
private theorem box254_gram99_run32_eq : (box254_gram99_run0.bind (run (encodedSigns sides) 14 0x10b7b197b097b18681957094715470828672b891b091b07187317631)) = box254_gram99_run32 := by decide +kernel

private theorem box254_gram99_run : box254_gram98_left.bind (run (encodedSigns sides) 46 0x10b7b197b097b18681957094715470828672b891b091b07187317631879075909170974075407310b1a840979485739471947094b0a3b893a893a9537082a54184314031879081959485908398538453a1539153a053805343515031) = box254_gram99_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x10b7b197b097b18681957094715470828672b891b091b07187317631879075909170974075407310b1a840979485739471947094b0a3b893a893a9537082a54184314031879081959485908398538453a1539153a053805343515031 box254_gram99_run0_eq (box254_gram99_run32_eq)

def box254_gram99 : Tree 12 := .close 46 0x10b7b197b097b18681957094715470828672b891b091b07187317631879075909170974075407310b1a840979485739471947094b0a3b893a893a9537082a54184314031879081959485908398538453a1539153a053805343515031
private theorem box254_gram99_checked : box254_gram99.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram98_left = true :=
  Tree.checkToFrom_close_eq box254_gram99_run (by decide +kernel)

private def box254_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram98_right.bind (run (encodedSigns sides) 32 0x91b7b197b186819571548672b8917631917097507540409771547082879075909750945075407310b1a8409794857082843140318790908398539153815380535031))).map Grid.toRows)
private def box254_gram100_run0 : Option (Grid 12) := box254_gram100_run0Rows.map Grid.ofRows
private theorem box254_gram100_run0_eq : (box254_gram98_right.bind (run (encodedSigns sides) 32 0x91b7b197b186819571548672b8917631917097507540409771547082879075909750945075407310b1a8409794857082843140318790908398539153815380535031)) = box254_gram100_run0 := by decide +kernel

private def box254_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram100_run0.bind (run (encodedSigns sides) 1 0x91b7))).map Grid.toRows)
private def box254_gram100_run32 : Option (Grid 12) := box254_gram100_run32Rows.map Grid.ofRows
private theorem box254_gram100_run32_eq : (box254_gram100_run0.bind (run (encodedSigns sides) 1 0x91b7)) = box254_gram100_run32 := by decide +kernel

private theorem box254_gram100_run : box254_gram98_right.bind (run (encodedSigns sides) 33 0x91b7b197b186819571548672b8917631917097507540409771547082879075909750945075407310b1a8409794857082843140318790908398539153815380535031) = box254_gram100_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x91b7b197b186819571548672b8917631917097507540409771547082879075909750945075407310b1a8409794857082843140318790908398539153815380535031 box254_gram100_run0_eq (box254_gram100_run32_eq)

def box254_gram100 : Tree 12 := .close 33 0x91b7b197b186819571548672b8917631917097507540409771547082879075909750945075407310b1a8409794857082843140318790908398539153815380535031
private theorem box254_gram100_checked : box254_gram100.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram98_right = true :=
  Tree.checkToFrom_close_eq box254_gram100_run (by decide +kernel)

def box254_gram98 : Tree 12 := .split 4 0x8431918381534351 3 5 (-106326908752860) box254_gram99 box254_gram100
private theorem box254_gram98_checked : box254_gram98.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram97_left = true :=
  Tree.checkToFrom_split_eq box254_gram98_run box254_gram98_left_eq box254_gram98_right_eq box254_gram99_checked box254_gram100_checked

private def box254_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram97_right.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140319150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310))).map Grid.toRows)
private def box254_gram101_run0 : Option (Grid 12) := box254_gram101_run0Rows.map Grid.ofRows
private theorem box254_gram101_run0_eq : (box254_gram97_right.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140319150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310)) = box254_gram101_run0 := by decide +kernel

private def box254_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram101_run0.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541))).map Grid.toRows)
private def box254_gram101_run32 : Option (Grid 12) := box254_gram101_run32Rows.map Grid.ofRows
private theorem box254_gram101_run32_eq : (box254_gram101_run0.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541)) = box254_gram101_run32 := by decide +kernel

private def box254_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram101_run32.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b07150617631))).map Grid.toRows)
private def box254_gram101_run64 : Option (Grid 12) := box254_gram101_run64Rows.map Grid.ofRows
private theorem box254_gram101_run64_eq : (box254_gram101_run32.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b07150617631)) = box254_gram101_run64 := by decide +kernel

private def box254_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram101_run64.bind (run (encodedSigns sides) 2 0x70b6b095))).map Grid.toRows)
private def box254_gram101_run96 : Option (Grid 12) := box254_gram101_run96Rows.map Grid.ofRows
private theorem box254_gram101_run96_eq : (box254_gram101_run64.bind (run (encodedSigns sides) 2 0x70b6b095)) = box254_gram101_run96 := by decide +kernel

private theorem box254_gram101_run : box254_gram97_right.bind (run (encodedSigns sides) 98 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140319150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310) = box254_gram101_run96 :=
  run_from_eq (encodedSigns sides) 32 66 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140319150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310 box254_gram101_run0_eq (run_from_eq (encodedSigns sides) 32 34 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541 box254_gram101_run32_eq (run_from_eq (encodedSigns sides) 32 2 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b07150617631 box254_gram101_run64_eq (box254_gram101_run96_eq)))

def box254_gram101 : Tree 12 := .close 98 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879390832163805376437062b091b0715061763160314031759042903280917097509250325075407310b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140319150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310
private theorem box254_gram101_checked : box254_gram101.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram97_right = true :=
  Tree.checkToFrom_close_eq box254_gram101_run (by decide +kernel)

def box254_gram97 : Tree 12 := .split 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053 1 3 (82190437868094) box254_gram98 box254_gram101
private theorem box254_gram97_checked : box254_gram97.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram95_right = true :=
  Tree.checkToFrom_split_eq box254_gram97_run box254_gram97_left_eq box254_gram97_right_eq box254_gram98_checked box254_gram101_checked

def box254_gram95 : Tree 12 := .split 14 0x809550615341603165a843a6a86398536381645153416531a0316310 3 5 (-112732205458777) box254_gram96 box254_gram97
private theorem box254_gram95_checked : box254_gram95.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram94_left = true :=
  Tree.checkToFrom_split_eq box254_gram95_run box254_gram95_left_eq box254_gram95_right_eq box254_gram96_checked box254_gram97_checked

private def box254_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310))).map Grid.toRows)
private def box254_gram102_run0 : Option (Grid 12) := box254_gram102_run0Rows.map Grid.ofRows
private theorem box254_gram102_run0_eq : (box254_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310)) = box254_gram102_run0 := by decide +kernel

private theorem box254_gram102_run : box254_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310) = box254_gram102_run0 :=
  box254_gram102_run0_eq

def box254_gram102 : Tree 12 := .close 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310
private theorem box254_gram102_checked : box254_gram102.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram94_right = true :=
  Tree.checkToFrom_close_eq box254_gram102_run (by decide +kernel)

def box254_gram94 : Tree 12 := .split 4 0x7394a15360212130 1 3 (92540493884060) box254_gram95 box254_gram102
theorem box254_gram94_checked : box254_gram94.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram2_right = true :=
  Tree.checkToFrom_split_eq box254_gram94_run box254_gram94_left_eq box254_gram94_right_eq box254_gram95_checked box254_gram102_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
