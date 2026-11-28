module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

/-! # Motion replay on coherence interval 252
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box252_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130))).map Grid.toRows)
private def box252_gram94_run0 : Option (Grid 12) := box252_gram94_run0Rows.map Grid.ofRows
private theorem box252_gram94_run0_eq : (box252_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130)) = box252_gram94_run0 := by decide +kernel

private theorem box252_gram94_run : box252_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130) = box252_gram94_run0 :=
  box252_gram94_run0_eq

private def box252_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram94_run0 0 0 1 3 (92500651297064) false).map Grid.toRows)
private def box252_gram94_left : Option (Grid 12) := box252_gram94_leftRows.map Grid.ofRows
private theorem box252_gram94_left_eq : splitChild? (encodedSigns sides) box252_gram94_run0 0 0 1 3 (92500651297064) false = box252_gram94_left := by decide +kernel

private def box252_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram94_run0 0 0 1 3 (92500651297064) true).map Grid.toRows)
private def box252_gram94_right : Option (Grid 12) := box252_gram94_rightRows.map Grid.ofRows
private theorem box252_gram94_right_eq : splitChild? (encodedSigns sides) box252_gram94_run0 0 0 1 3 (92500651297064) true = box252_gram94_right := by decide +kernel

private def box252_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram94_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310))).map Grid.toRows)
private def box252_gram95_run0 : Option (Grid 12) := box252_gram95_run0Rows.map Grid.ofRows
private theorem box252_gram95_run0_eq : (box252_gram94_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310)) = box252_gram95_run0 := by decide +kernel

private theorem box252_gram95_run : box252_gram94_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310) = box252_gram95_run0 :=
  box252_gram95_run0_eq

private def box252_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram95_run0 0 0 3 5 (-112898113068310) false).map Grid.toRows)
private def box252_gram95_left : Option (Grid 12) := box252_gram95_leftRows.map Grid.ofRows
private theorem box252_gram95_left_eq : splitChild? (encodedSigns sides) box252_gram95_run0 0 0 3 5 (-112898113068310) false = box252_gram95_left := by decide +kernel

private def box252_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram95_run0 0 0 3 5 (-112898113068310) true).map Grid.toRows)
private def box252_gram95_right : Option (Grid 12) := box252_gram95_rightRows.map Grid.ofRows
private theorem box252_gram95_right_eq : splitChild? (encodedSigns sides) box252_gram95_run0 0 0 3 5 (-112898113068310) true = box252_gram95_right := by decide +kernel

private def box252_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531))).map Grid.toRows)
private def box252_gram96_run0 : Option (Grid 12) := box252_gram96_run0Rows.map Grid.ofRows
private theorem box252_gram96_run0_eq : (box252_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531)) = box252_gram96_run0 := by decide +kernel

private def box252_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083))).map Grid.toRows)
private def box252_gram96_run32 : Option (Grid 12) := box252_gram96_run32Rows.map Grid.ofRows
private theorem box252_gram96_run32_eq : (box252_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083)) = box252_gram96_run32 := by decide +kernel

private def box252_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram96_run32.bind (run (encodedSigns sides) 30 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394))).map Grid.toRows)
private def box252_gram96_run64 : Option (Grid 12) := box252_gram96_run64Rows.map Grid.ofRows
private theorem box252_gram96_run64_eq : (box252_gram96_run32.bind (run (encodedSigns sides) 30 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394)) = box252_gram96_run64 := by decide +kernel

private theorem box252_gram96_run : box252_gram95_left.bind (run (encodedSigns sides) 94 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531) = box252_gram96_run64 :=
  run_from_eq (encodedSigns sides) 32 62 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531 box252_gram96_run0_eq (run_from_eq (encodedSigns sides) 32 30 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083 box252_gram96_run32_eq (box252_gram96_run64_eq))

def box252_gram96 : Tree 12 := .close 94 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a473949183908398537082b8918491b091a6816381b071506164515341a7318731653187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a5415341403187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531
private theorem box252_gram96_checked : box252_gram96.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram95_left = true :=
  Tree.checkToFrom_close_eq box252_gram96_run (by decide +kernel)

private def box252_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053))).map Grid.toRows)
private def box252_gram97_run0 : Option (Grid 12) := box252_gram97_run0Rows.map Grid.ofRows
private theorem box252_gram97_run0_eq : (box252_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053)) = box252_gram97_run0 := by decide +kernel

private theorem box252_gram97_run : box252_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053) = box252_gram97_run0 :=
  box252_gram97_run0_eq

private def box252_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram97_run0 0 0 1 3 (82134844880945) false).map Grid.toRows)
private def box252_gram97_left : Option (Grid 12) := box252_gram97_leftRows.map Grid.ofRows
private theorem box252_gram97_left_eq : splitChild? (encodedSigns sides) box252_gram97_run0 0 0 1 3 (82134844880945) false = box252_gram97_left := by decide +kernel

private def box252_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram97_run0 0 0 1 3 (82134844880945) true).map Grid.toRows)
private def box252_gram97_right : Option (Grid 12) := box252_gram97_rightRows.map Grid.ofRows
private theorem box252_gram97_right_eq : splitChild? (encodedSigns sides) box252_gram97_run0 0 0 1 3 (82134844880945) true = box252_gram97_right := by decide +kernel

private def box252_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram97_left.bind (run (encodedSigns sides) 7 0x7082879091839083815380535031))).map Grid.toRows)
private def box252_gram98_run0 : Option (Grid 12) := box252_gram98_run0Rows.map Grid.ofRows
private theorem box252_gram98_run0_eq : (box252_gram97_left.bind (run (encodedSigns sides) 7 0x7082879091839083815380535031)) = box252_gram98_run0 := by decide +kernel

private theorem box252_gram98_run : box252_gram97_left.bind (run (encodedSigns sides) 7 0x7082879091839083815380535031) = box252_gram98_run0 :=
  box252_gram98_run0_eq

private def box252_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram98_run0 0 0 3 5 (-106428177987168) false).map Grid.toRows)
private def box252_gram98_left : Option (Grid 12) := box252_gram98_leftRows.map Grid.ofRows
private theorem box252_gram98_left_eq : splitChild? (encodedSigns sides) box252_gram98_run0 0 0 3 5 (-106428177987168) false = box252_gram98_left := by decide +kernel

private def box252_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram98_run0 0 0 3 5 (-106428177987168) true).map Grid.toRows)
private def box252_gram98_right : Option (Grid 12) := box252_gram98_rightRows.map Grid.ofRows
private theorem box252_gram98_right_eq : splitChild? (encodedSigns sides) box252_gram98_run0 0 0 3 5 (-106428177987168) true = box252_gram98_right := by decide +kernel

private def box252_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b07471549083805370828672b891b09150418731763187907590b490b4709170974075407310b1a8409794857154b0a37082b8916381b071b45184314031879075907390b1a843a6b3a58195908398538453a1539153a0538053645143515031))).map Grid.toRows)
private def box252_gram99_run0 : Option (Grid 12) := box252_gram99_run0Rows.map Grid.ofRows
private theorem box252_gram99_run0_eq : (box252_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b07471549083805370828672b891b09150418731763187907590b490b4709170974075407310b1a8409794857154b0a37082b8916381b071b45184314031879075907390b1a843a6b3a58195908398538453a1539153a0538053645143515031)) = box252_gram99_run0 := by decide +kernel

private def box252_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram99_run0.bind (run (encodedSigns sides) 22 0x10b7b197b097b18681957094b07471549083805370828672b891b09150418731763187907590b490b4709170))).map Grid.toRows)
private def box252_gram99_run32 : Option (Grid 12) := box252_gram99_run32Rows.map Grid.ofRows
private theorem box252_gram99_run32_eq : (box252_gram99_run0.bind (run (encodedSigns sides) 22 0x10b7b197b097b18681957094b07471549083805370828672b891b09150418731763187907590b490b4709170)) = box252_gram99_run32 := by decide +kernel

private theorem box252_gram99_run : box252_gram98_left.bind (run (encodedSigns sides) 54 0x10b7b197b097b18681957094b07471549083805370828672b891b09150418731763187907590b490b4709170974075407310b1a8409794857154b0a37082b8916381b071b45184314031879075907390b1a843a6b3a58195908398538453a1539153a0538053645143515031) = box252_gram99_run32 :=
  run_from_eq (encodedSigns sides) 32 22 0x10b7b197b097b18681957094b07471549083805370828672b891b09150418731763187907590b490b4709170974075407310b1a8409794857154b0a37082b8916381b071b45184314031879075907390b1a843a6b3a58195908398538453a1539153a0538053645143515031 box252_gram99_run0_eq (box252_gram99_run32_eq)

def box252_gram99 : Tree 12 := .close 54 0x10b7b197b097b18681957094b07471549083805370828672b891b09150418731763187907590b490b4709170974075407310b1a8409794857154b0a37082b8916381b071b45184314031879075907390b1a843a6b3a58195908398538453a1539153a0538053645143515031
private theorem box252_gram99_checked : box252_gram99.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram98_left = true :=
  Tree.checkToFrom_close_eq box252_gram99_run (by decide +kernel)

private def box252_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram98_right.bind (run (encodedSigns sides) 32 0x10b7b197b097b186819571549083805370828672b891b091b0715041763187907590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082638184314031879075908195908398539153805343515031))).map Grid.toRows)
private def box252_gram100_run0 : Option (Grid 12) := box252_gram100_run0Rows.map Grid.ofRows
private theorem box252_gram100_run0_eq : (box252_gram98_right.bind (run (encodedSigns sides) 32 0x10b7b197b097b186819571549083805370828672b891b091b0715041763187907590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082638184314031879075908195908398539153805343515031)) = box252_gram100_run0 := by decide +kernel

private def box252_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram100_run0.bind (run (encodedSigns sides) 21 0x10b7b197b097b186819571549083805370828672b891b091b07150417631879075909170975073507540))).map Grid.toRows)
private def box252_gram100_run32 : Option (Grid 12) := box252_gram100_run32Rows.map Grid.ofRows
private theorem box252_gram100_run32_eq : (box252_gram100_run0.bind (run (encodedSigns sides) 21 0x10b7b197b097b186819571549083805370828672b891b091b07150417631879075909170975073507540)) = box252_gram100_run32 := by decide +kernel

private theorem box252_gram100_run : box252_gram98_right.bind (run (encodedSigns sides) 53 0x10b7b197b097b186819571549083805370828672b891b091b0715041763187907590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082638184314031879075908195908398539153805343515031) = box252_gram100_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0x10b7b197b097b186819571549083805370828672b891b091b0715041763187907590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082638184314031879075908195908398539153805343515031 box252_gram100_run0_eq (box252_gram100_run32_eq)

def box252_gram100 : Tree 12 := .close 53 0x10b7b197b097b186819571549083805370828672b891b091b0715041763187907590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082638184314031879075908195908398539153805343515031
private theorem box252_gram100_checked : box252_gram100.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram98_right = true :=
  Tree.checkToFrom_close_eq box252_gram100_run (by decide +kernel)

def box252_gram98 : Tree 12 := .split 7 0x7082879091839083815380535031 3 5 (-106428177987168) box252_gram99 box252_gram100
private theorem box252_gram98_checked : box252_gram98.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram97_left = true :=
  Tree.checkToFrom_split_eq box252_gram98_run box252_gram98_left_eq box252_gram98_right_eq box252_gram99_checked box252_gram100_checked

private def box252_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram97_right.bind (run (encodedSigns sides) 32 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a153915380536381506164514351a541a731863165316031a13073106310))).map Grid.toRows)
private def box252_gram101_run0 : Option (Grid 12) := box252_gram101_run0Rows.map Grid.ofRows
private theorem box252_gram101_run0_eq : (box252_gram97_right.bind (run (encodedSigns sides) 32 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a153915380536381506164514351a541a731863165316031a13073106310)) = box252_gram101_run0 := by decide +kernel

private def box252_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram101_run0.bind (run (encodedSigns sides) 32 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451))).map Grid.toRows)
private def box252_gram101_run32 : Option (Grid 12) := box252_gram101_run32Rows.map Grid.ofRows
private theorem box252_gram101_run32_eq : (box252_gram101_run0.bind (run (encodedSigns sides) 32 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451)) = box252_gram101_run32 := by decide +kernel

private def box252_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram101_run32.bind (run (encodedSigns sides) 28 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b071))).map Grid.toRows)
private def box252_gram101_run64 : Option (Grid 12) := box252_gram101_run64Rows.map Grid.ofRows
private theorem box252_gram101_run64_eq : (box252_gram101_run32.bind (run (encodedSigns sides) 28 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b071)) = box252_gram101_run64 := by decide +kernel

private theorem box252_gram101_run : box252_gram97_right.bind (run (encodedSigns sides) 92 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a153915380536381506164514351a541a731863165316031a13073106310) = box252_gram101_run64 :=
  run_from_eq (encodedSigns sides) 32 60 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a153915380536381506164514351a541a731863165316031a13073106310 box252_gram101_run0_eq (run_from_eq (encodedSigns sides) 32 28 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451 box252_gram101_run32_eq (box252_gram101_run64_eq))

def box252_gram101 : Tree 12 := .close 92 0x70b6b095908380538092708260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a153915380536381506164514351a541a731863165316031a13073106310
private theorem box252_gram101_checked : box252_gram101.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram97_right = true :=
  Tree.checkToFrom_close_eq box252_gram101_run (by decide +kernel)

def box252_gram97 : Tree 12 := .split 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053 1 3 (82134844880945) box252_gram98 box252_gram101
private theorem box252_gram97_checked : box252_gram97.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram95_right = true :=
  Tree.checkToFrom_split_eq box252_gram97_run box252_gram97_left_eq box252_gram97_right_eq box252_gram98_checked box252_gram101_checked

def box252_gram95 : Tree 12 := .split 12 0x8095985350615341603165a843a6a86363816531a0316310 3 5 (-112898113068310) box252_gram96 box252_gram97
private theorem box252_gram95_checked : box252_gram95.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram94_left = true :=
  Tree.checkToFrom_split_eq box252_gram95_run box252_gram95_left_eq box252_gram95_right_eq box252_gram96_checked box252_gram97_checked

private def box252_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310))).map Grid.toRows)
private def box252_gram102_run0 : Option (Grid 12) := box252_gram102_run0Rows.map Grid.ofRows
private theorem box252_gram102_run0_eq : (box252_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310)) = box252_gram102_run0 := by decide +kernel

private theorem box252_gram102_run : box252_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310) = box252_gram102_run0 :=
  box252_gram102_run0_eq

def box252_gram102 : Tree 12 := .close 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310
private theorem box252_gram102_checked : box252_gram102.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram94_right = true :=
  Tree.checkToFrom_close_eq box252_gram102_run (by decide +kernel)

def box252_gram94 : Tree 12 := .split 3 0xa15360212130 1 3 (92500651297064) box252_gram95 box252_gram102
theorem box252_gram94_checked : box252_gram94.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram2_right = true :=
  Tree.checkToFrom_split_eq box252_gram94_run box252_gram94_left_eq box252_gram94_right_eq box252_gram95_checked box252_gram102_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
