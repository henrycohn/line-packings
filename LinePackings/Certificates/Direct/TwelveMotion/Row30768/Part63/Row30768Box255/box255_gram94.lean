module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

/-! # Motion replay on coherence interval 255
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box255_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130))).map Grid.toRows)
private def box255_gram94_run0 : Option (Grid 12) := box255_gram94_run0Rows.map Grid.ofRows
private theorem box255_gram94_run0_eq : (box255_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130)) = box255_gram94_run0 := by decide +kernel

private theorem box255_gram94_run : box255_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130) = box255_gram94_run0 :=
  box255_gram94_run0_eq

private def box255_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram94_run0 0 0 1 3 (92560390985622) false).map Grid.toRows)
private def box255_gram94_left : Option (Grid 12) := box255_gram94_leftRows.map Grid.ofRows
private theorem box255_gram94_left_eq : splitChild? (encodedSigns sides) box255_gram94_run0 0 0 1 3 (92560390985622) false = box255_gram94_left := by decide +kernel

private def box255_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram94_run0 0 0 1 3 (92560390985622) true).map Grid.toRows)
private def box255_gram94_right : Option (Grid 12) := box255_gram94_rightRows.map Grid.ofRows
private theorem box255_gram94_right_eq : splitChild? (encodedSigns sides) box255_gram94_run0 0 0 1 3 (92560390985622) true = box255_gram94_right := by decide +kernel

private def box255_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram94_left.bind (run (encodedSigns sides) 16 0x65a88095638150615341603143a6a863816398536381645153416531a0316310))).map Grid.toRows)
private def box255_gram95_run0 : Option (Grid 12) := box255_gram95_run0Rows.map Grid.ofRows
private theorem box255_gram95_run0_eq : (box255_gram94_left.bind (run (encodedSigns sides) 16 0x65a88095638150615341603143a6a863816398536381645153416531a0316310)) = box255_gram95_run0 := by decide +kernel

private theorem box255_gram95_run : box255_gram94_left.bind (run (encodedSigns sides) 16 0x65a88095638150615341603143a6a863816398536381645153416531a0316310) = box255_gram95_run0 :=
  box255_gram95_run0_eq

private def box255_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram95_run0 0 0 3 5 (-112649050413008) false).map Grid.toRows)
private def box255_gram95_left : Option (Grid 12) := box255_gram95_leftRows.map Grid.ofRows
private theorem box255_gram95_left_eq : splitChild? (encodedSigns sides) box255_gram95_run0 0 0 3 5 (-112649050413008) false = box255_gram95_left := by decide +kernel

private def box255_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram95_run0 0 0 3 5 (-112649050413008) true).map Grid.toRows)
private def box255_gram95_right : Option (Grid 12) := box255_gram95_rightRows.map Grid.ofRows
private theorem box255_gram95_right_eq : splitChild? (encodedSigns sides) box255_gram95_run0 0 0 3 5 (-112649050413008) true = box255_gram95_right := by decide +kernel

private def box255_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a6816381a541534187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531))).map Grid.toRows)
private def box255_gram96_run0 : Option (Grid 12) := box255_gram96_run0Rows.map Grid.ofRows
private theorem box255_gram96_run0_eq : (box255_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a6816381a541534187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531)) = box255_gram96_run0 := by decide +kernel

private def box255_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083))).map Grid.toRows)
private def box255_gram96_run32 : Option (Grid 12) := box255_gram96_run32Rows.map Grid.ofRows
private theorem box255_gram96_run32_eq : (box255_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083)) = box255_gram96_run32 := by decide +kernel

private def box255_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram96_run32.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a89391839083))).map Grid.toRows)
private def box255_gram96_run64 : Option (Grid 12) := box255_gram96_run64Rows.map Grid.ofRows
private theorem box255_gram96_run64_eq : (box255_gram96_run32.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a89391839083)) = box255_gram96_run64 := by decide +kernel

private def box255_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram96_run64.bind (run (encodedSigns sides) 1 0xb097))).map Grid.toRows)
private def box255_gram96_run96 : Option (Grid 12) := box255_gram96_run96Rows.map Grid.ofRows
private theorem box255_gram96_run96_eq : (box255_gram96_run64.bind (run (encodedSigns sides) 1 0xb097)) = box255_gram96_run96 := by decide +kernel

private theorem box255_gram96_run : box255_gram95_left.bind (run (encodedSigns sides) 97 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a6816381a541534187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531) = box255_gram96_run96 :=
  run_from_eq (encodedSigns sides) 32 65 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a6816381a541534187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531 box255_gram96_run0_eq (run_from_eq (encodedSigns sides) 32 33 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083 box255_gram96_run32_eq (run_from_eq (encodedSigns sides) 32 1 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a89391839083 box255_gram96_run64_eq (box255_gram96_run96_eq)))

def box255_gram96 : Tree 12 := .close 97 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a731873165316031403187909170731065a8b1a843a663a581a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a6816381a541534187907310b1a843a681a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531
private theorem box255_gram96_checked : box255_gram96.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram95_left = true :=
  Tree.checkToFrom_close_eq box255_gram96_run (by decide +kernel)

private def box255_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053))).map Grid.toRows)
private def box255_gram97_run0 : Option (Grid 12) := box255_gram97_run0Rows.map Grid.ofRows
private theorem box255_gram97_run0_eq : (box255_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053)) = box255_gram97_run0 := by decide +kernel

private theorem box255_gram97_run : box255_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053) = box255_gram97_run0 :=
  box255_gram97_run0_eq

private def box255_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram97_run0 0 0 1 3 (82218216010353) false).map Grid.toRows)
private def box255_gram97_left : Option (Grid 12) := box255_gram97_leftRows.map Grid.ofRows
private theorem box255_gram97_left_eq : splitChild? (encodedSigns sides) box255_gram97_run0 0 0 1 3 (82218216010353) false = box255_gram97_left := by decide +kernel

private def box255_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram97_run0 0 0 1 3 (82218216010353) true).map Grid.toRows)
private def box255_gram97_right : Option (Grid 12) := box255_gram97_rightRows.map Grid.ofRows
private theorem box255_gram97_right_eq : splitChild? (encodedSigns sides) box255_gram97_run0 0 0 1 3 (82218216010353) true = box255_gram97_right := by decide +kernel

private def box255_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram97_left.bind (run (encodedSigns sides) 10 0x7082843187909183908384638153805343515031))).map Grid.toRows)
private def box255_gram98_run0 : Option (Grid 12) := box255_gram98_run0Rows.map Grid.ofRows
private theorem box255_gram98_run0_eq : (box255_gram97_left.bind (run (encodedSigns sides) 10 0x7082843187909183908384638153805343515031)) = box255_gram98_run0 := by decide +kernel

private theorem box255_gram98_run : box255_gram97_left.bind (run (encodedSigns sides) 10 0x7082843187909183908384638153805343515031) = box255_gram98_run0 :=
  box255_gram98_run0_eq

private def box255_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram98_run0 0 0 3 5 (-106276159943820) false).map Grid.toRows)
private def box255_gram98_left : Option (Grid 12) := box255_gram98_leftRows.map Grid.ofRows
private theorem box255_gram98_left_eq : splitChild? (encodedSigns sides) box255_gram98_run0 0 0 3 5 (-106276159943820) false = box255_gram98_left := by decide +kernel

private def box255_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram98_run0 0 0 3 5 (-106276159943820) true).map Grid.toRows)
private def box255_gram98_right : Option (Grid 12) := box255_gram98_rightRows.map Grid.ofRows
private theorem box255_gram98_right_eq : splitChild? (encodedSigns sides) box255_gram98_run0 0 0 3 5 (-106276159943820) true = box255_gram98_right := by decide +kernel

private def box255_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b07471549083805370828672b891b091b07150418731763187907590b490b4709170974075407310b1a840979485739471947094b0a3b893a893a95370826381b071a541b431843140318790b3a581959485908398538453a1539153a053805343515031))).map Grid.toRows)
private def box255_gram99_run0 : Option (Grid 12) := box255_gram99_run0Rows.map Grid.ofRows
private theorem box255_gram99_run0_eq : (box255_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b07471549083805370828672b891b091b07150418731763187907590b490b4709170974075407310b1a840979485739471947094b0a3b893a893a95370826381b071a541b431843140318790b3a581959485908398538453a1539153a053805343515031)) = box255_gram99_run0 := by decide +kernel

private def box255_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram99_run0.bind (run (encodedSigns sides) 24 0x10b7b197b097b18681957094b07471549083805370828672b891b091b07150418731763187907590b490b47091709740))).map Grid.toRows)
private def box255_gram99_run32 : Option (Grid 12) := box255_gram99_run32Rows.map Grid.ofRows
private theorem box255_gram99_run32_eq : (box255_gram99_run0.bind (run (encodedSigns sides) 24 0x10b7b197b097b18681957094b07471549083805370828672b891b091b07150418731763187907590b490b47091709740)) = box255_gram99_run32 := by decide +kernel

private theorem box255_gram99_run : box255_gram98_left.bind (run (encodedSigns sides) 56 0x10b7b197b097b18681957094b07471549083805370828672b891b091b07150418731763187907590b490b4709170974075407310b1a840979485739471947094b0a3b893a893a95370826381b071a541b431843140318790b3a581959485908398538453a1539153a053805343515031) = box255_gram99_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x10b7b197b097b18681957094b07471549083805370828672b891b091b07150418731763187907590b490b4709170974075407310b1a840979485739471947094b0a3b893a893a95370826381b071a541b431843140318790b3a581959485908398538453a1539153a053805343515031 box255_gram99_run0_eq (box255_gram99_run32_eq)

def box255_gram99 : Tree 12 := .close 56 0x10b7b197b097b18681957094b07471549083805370828672b891b091b07150418731763187907590b490b4709170974075407310b1a840979485739471947094b0a3b893a893a95370826381b071a541b431843140318790b3a581959485908398538453a1539153a053805343515031
private theorem box255_gram99_checked : box255_gram99.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram98_left = true :=
  Tree.checkToFrom_close_eq box255_gram99_run (by decide +kernel)

private def box255_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram98_right.bind (run (encodedSigns sides) 32 0x91b7b197b186819571548672b87187317631759091709750754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082b89163818431403187907590b1a8819590839853915380535031))).map Grid.toRows)
private def box255_gram100_run0 : Option (Grid 12) := box255_gram100_run0Rows.map Grid.ofRows
private theorem box255_gram100_run0_eq : (box255_gram98_right.bind (run (encodedSigns sides) 32 0x91b7b197b186819571548672b87187317631759091709750754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082b89163818431403187907590b1a8819590839853915380535031)) = box255_gram100_run0 := by decide +kernel

private def box255_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram100_run0.bind (run (encodedSigns sides) 14 0x91b7b197b186819571548672b8718731763175909170975075407310))).map Grid.toRows)
private def box255_gram100_run32 : Option (Grid 12) := box255_gram100_run32Rows.map Grid.ofRows
private theorem box255_gram100_run32_eq : (box255_gram100_run0.bind (run (encodedSigns sides) 14 0x91b7b197b186819571548672b8718731763175909170975075407310)) = box255_gram100_run32 := by decide +kernel

private theorem box255_gram100_run : box255_gram98_right.bind (run (encodedSigns sides) 46 0x91b7b197b186819571548672b87187317631759091709750754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082b89163818431403187907590b1a8819590839853915380535031) = box255_gram100_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x91b7b197b186819571548672b87187317631759091709750754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082b89163818431403187907590b1a8819590839853915380535031 box255_gram100_run0_eq (box255_gram100_run32_eq)

def box255_gram100 : Tree 12 := .close 46 0x91b7b197b186819571548672b87187317631759091709750754073104097b186715470828672b89176318790759073909750945075407310b1a84097948571547082b89163818431403187907590b1a8819590839853915380535031
private theorem box255_gram100_checked : box255_gram100.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram98_right = true :=
  Tree.checkToFrom_close_eq box255_gram100_run (by decide +kernel)

def box255_gram98 : Tree 12 := .split 10 0x7082843187909183908384638153805343515031 3 5 (-106276159943820) box255_gram99 box255_gram100
private theorem box255_gram98_checked : box255_gram98.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram97_left = true :=
  Tree.checkToFrom_split_eq box255_gram98_run box255_gram98_left_eq box255_gram98_right_eq box255_gram99_checked box255_gram100_checked

private def box255_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram97_right.bind (run (encodedSigns sides) 32 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140317350731065a8b1a843a6a186948571a491a3a89384638163a953a153915380536381506164514351a541a731863165316031a13073106310))).map Grid.toRows)
private def box255_gram101_run0 : Option (Grid 12) := box255_gram101_run0Rows.map Grid.ofRows
private theorem box255_gram101_run0_eq : (box255_gram97_right.bind (run (encodedSigns sides) 32 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140317350731065a8b1a843a6a186948571a491a3a89384638163a953a153915380536381506164514351a541a731863165316031a13073106310)) = box255_gram101_run0 := by decide +kernel

private def box255_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram101_run0.bind (run (encodedSigns sides) 32 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451))).map Grid.toRows)
private def box255_gram101_run32 : Option (Grid 12) := box255_gram101_run32Rows.map Grid.ofRows
private theorem box255_gram101_run32_eq : (box255_gram101_run0.bind (run (encodedSigns sides) 32 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451)) = box255_gram101_run32 := by decide +kernel

private def box255_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram101_run32.bind (run (encodedSigns sides) 27 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891))).map Grid.toRows)
private def box255_gram101_run64 : Option (Grid 12) := box255_gram101_run64Rows.map Grid.ofRows
private theorem box255_gram101_run64_eq : (box255_gram101_run32.bind (run (encodedSigns sides) 27 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891)) = box255_gram101_run64 := by decide +kernel

private theorem box255_gram101_run : box255_gram97_right.bind (run (encodedSigns sides) 91 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140317350731065a8b1a843a6a186948571a491a3a89384638163a953a153915380536381506164514351a541a731863165316031a13073106310) = box255_gram101_run64 :=
  run_from_eq (encodedSigns sides) 32 59 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140317350731065a8b1a843a6a186948571a491a3a89384638163a953a153915380536381506164514351a541a731863165316031a13073106310 box255_gram101_run0_eq (run_from_eq (encodedSigns sides) 32 27 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451 box255_gram101_run32_eq (box255_gram101_run64_eq))

def box255_gram101 : Tree 12 := .close 91 0xb09770b6b0957094908380537643708280726072b0715041b57097509450754076207310b1a84097948570947154879376437062b891b091b07150617631603140317590917097507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a731603140317350731065a8b1a843a6a186948571a491a3a89384638163a953a153915380536381506164514351a541a731863165316031a13073106310
private theorem box255_gram101_checked : box255_gram101.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram97_right = true :=
  Tree.checkToFrom_close_eq box255_gram101_run (by decide +kernel)

def box255_gram97 : Tree 12 := .split 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053 1 3 (82218216010353) box255_gram98 box255_gram101
private theorem box255_gram97_checked : box255_gram97.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram95_right = true :=
  Tree.checkToFrom_split_eq box255_gram97_run box255_gram97_left_eq box255_gram97_right_eq box255_gram98_checked box255_gram101_checked

def box255_gram95 : Tree 12 := .split 16 0x65a88095638150615341603143a6a863816398536381645153416531a0316310 3 5 (-112649050413008) box255_gram96 box255_gram97
private theorem box255_gram95_checked : box255_gram95.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram94_left = true :=
  Tree.checkToFrom_split_eq box255_gram95_run box255_gram95_left_eq box255_gram95_right_eq box255_gram96_checked box255_gram97_checked

private def box255_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310))).map Grid.toRows)
private def box255_gram102_run0 : Option (Grid 12) := box255_gram102_run0Rows.map Grid.ofRows
private theorem box255_gram102_run0_eq : (box255_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310)) = box255_gram102_run0 := by decide +kernel

private theorem box255_gram102_run : box255_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310) = box255_gram102_run0 :=
  box255_gram102_run0_eq

def box255_gram102 : Tree 12 := .close 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310
private theorem box255_gram102_checked : box255_gram102.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram94_right = true :=
  Tree.checkToFrom_close_eq box255_gram102_run (by decide +kernel)

def box255_gram94 : Tree 12 := .split 4 0x7394a15360212130 1 3 (92560390985622) box255_gram95 box255_gram102
theorem box255_gram94_checked : box255_gram94.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram2_right = true :=
  Tree.checkToFrom_split_eq box255_gram94_run box255_gram94_left_eq box255_gram94_right_eq box255_gram95_checked box255_gram102_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
