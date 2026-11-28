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

private def box249_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130))).map Grid.toRows)
private def box249_gram88_run0 : Option (Grid 12) := box249_gram88_run0Rows.map Grid.ofRows
private theorem box249_gram88_run0_eq : (box249_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130)) = box249_gram88_run0 := by decide +kernel

private theorem box249_gram88_run : box249_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130) = box249_gram88_run0 :=
  box249_gram88_run0_eq

private def box249_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram88_run0 0 0 1 3 (92440766904855) false).map Grid.toRows)
private def box249_gram88_left : Option (Grid 12) := box249_gram88_leftRows.map Grid.ofRows
private theorem box249_gram88_left_eq : splitChild? (encodedSigns sides) box249_gram88_run0 0 0 1 3 (92440766904855) false = box249_gram88_left := by decide +kernel

private def box249_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram88_run0 0 0 1 3 (92440766904855) true).map Grid.toRows)
private def box249_gram88_right : Option (Grid 12) := box249_gram88_rightRows.map Grid.ofRows
private theorem box249_gram88_right_eq : splitChild? (encodedSigns sides) box249_gram88_run0 0 0 1 3 (92440766904855) true = box249_gram88_right := by decide +kernel

private def box249_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram88_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310))).map Grid.toRows)
private def box249_gram89_run0 : Option (Grid 12) := box249_gram89_run0Rows.map Grid.ofRows
private theorem box249_gram89_run0_eq : (box249_gram88_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310)) = box249_gram89_run0 := by decide +kernel

private theorem box249_gram89_run : box249_gram88_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310) = box249_gram89_run0 :=
  box249_gram89_run0_eq

private def box249_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram89_run0 0 0 3 5 (-113145969877812) false).map Grid.toRows)
private def box249_gram89_left : Option (Grid 12) := box249_gram89_leftRows.map Grid.ofRows
private theorem box249_gram89_left_eq : splitChild? (encodedSigns sides) box249_gram89_run0 0 0 3 5 (-113145969877812) false = box249_gram89_left := by decide +kernel

private def box249_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram89_run0 0 0 3 5 (-113145969877812) true).map Grid.toRows)
private def box249_gram89_right : Option (Grid 12) := box249_gram89_rightRows.map Grid.ofRows
private theorem box249_gram89_right_eq : splitChild? (encodedSigns sides) box249_gram89_run0 0 0 3 5 (-113145969877812) true = box249_gram89_right := by decide +kernel

private def box249_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram89_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a9539853a0537082a7b1b8918491a6816381a54153414031879043a6b1a681a68095a98594859184b89391839083a56384639853a153805350616451435165317350))).map Grid.toRows)
private def box249_gram90_run0 : Option (Grid 12) := box249_gram90_run0Rows.map Grid.ofRows
private theorem box249_gram90_run0_eq : (box249_gram89_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a9539853a0537082a7b1b8918491a6816381a54153414031879043a6b1a681a68095a98594859184b89391839083a56384639853a153805350616451435165317350)) = box249_gram90_run0 := by decide +kernel

private def box249_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram90_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a953))).map Grid.toRows)
private def box249_gram90_run32 : Option (Grid 12) := box249_gram90_run32Rows.map Grid.ofRows
private theorem box249_gram90_run32_eq : (box249_gram90_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a953)) = box249_gram90_run32 := by decide +kernel

private def box249_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram90_run32.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b891))).map Grid.toRows)
private def box249_gram90_run64 : Option (Grid 12) := box249_gram90_run64Rows.map Grid.ofRows
private theorem box249_gram90_run64_eq : (box249_gram90_run32.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b891)) = box249_gram90_run64 := by decide +kernel

private def box249_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram90_run64.bind (run (encodedSigns sides) 4 0xb0977094b0749083))).map Grid.toRows)
private def box249_gram90_run96 : Option (Grid 12) := box249_gram90_run96Rows.map Grid.ofRows
private theorem box249_gram90_run96_eq : (box249_gram90_run64.bind (run (encodedSigns sides) 4 0xb0977094b0749083)) = box249_gram90_run96 := by decide +kernel

private theorem box249_gram90_run : box249_gram89_left.bind (run (encodedSigns sides) 100 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a9539853a0537082a7b1b8918491a6816381a54153414031879043a6b1a681a68095a98594859184b89391839083a56384639853a153805350616451435165317350) = box249_gram90_run96 :=
  run_from_eq (encodedSigns sides) 32 68 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a9539853a0537082a7b1b8918491a6816381a54153414031879043a6b1a681a68095a98594859184b89391839083a56384639853a153805350616451435165317350 box249_gram90_run0_eq (run_from_eq (encodedSigns sides) 32 36 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a953 box249_gram90_run32_eq (run_from_eq (encodedSigns sides) 32 4 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b891 box249_gram90_run64_eq (box249_gram90_run96_eq)))

def box249_gram90 : Tree 12 := .close 100 0xb0977094b0749083985380539743708287b1b891b871b451534150418731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b071506164515341a731873165318790917097507540731065a8b1a8409743a663a581a5b0a58095a985948571a47394a89391839083a9539853a0537082a7b1b8918491a6816381a54153414031879043a6b1a681a68095a98594859184b89391839083a56384639853a153805350616451435165317350
private theorem box249_gram90_checked : box249_gram90.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram89_left = true :=
  Tree.checkToFrom_close_eq box249_gram90_run (by decide +kernel)

private def box249_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram89_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053))).map Grid.toRows)
private def box249_gram91_run0 : Option (Grid 12) := box249_gram91_run0Rows.map Grid.ofRows
private theorem box249_gram91_run0_eq : (box249_gram89_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053)) = box249_gram91_run0 := by decide +kernel

private theorem box249_gram91_run : box249_gram89_right.bind (run (encodedSigns sides) 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053) = box249_gram91_run0 :=
  box249_gram91_run0_eq

private def box249_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram91_run0 0 0 1 3 (82051364016950) false).map Grid.toRows)
private def box249_gram91_left : Option (Grid 12) := box249_gram91_leftRows.map Grid.ofRows
private theorem box249_gram91_left_eq : splitChild? (encodedSigns sides) box249_gram91_run0 0 0 1 3 (82051364016950) false = box249_gram91_left := by decide +kernel

private def box249_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram91_run0 0 0 1 3 (82051364016950) true).map Grid.toRows)
private def box249_gram91_right : Option (Grid 12) := box249_gram91_rightRows.map Grid.ofRows
private theorem box249_gram91_right_eq : splitChild? (encodedSigns sides) box249_gram91_run0 0 0 1 3 (82051364016950) true = box249_gram91_right := by decide +kernel

private def box249_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram91_left.bind (run (encodedSigns sides) 2 0x91836310))).map Grid.toRows)
private def box249_gram92_run0 : Option (Grid 12) := box249_gram92_run0Rows.map Grid.ofRows
private theorem box249_gram92_run0_eq : (box249_gram91_left.bind (run (encodedSigns sides) 2 0x91836310)) = box249_gram92_run0 := by decide +kernel

private theorem box249_gram92_run : box249_gram91_left.bind (run (encodedSigns sides) 2 0x91836310) = box249_gram92_run0 :=
  box249_gram92_run0_eq

private def box249_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram92_run0 0 0 3 5 (-106579511751846) false).map Grid.toRows)
private def box249_gram92_left : Option (Grid 12) := box249_gram92_leftRows.map Grid.ofRows
private theorem box249_gram92_left_eq : splitChild? (encodedSigns sides) box249_gram92_run0 0 0 3 5 (-106579511751846) false = box249_gram92_left := by decide +kernel

private def box249_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram92_run0 0 0 3 5 (-106579511751846) true).map Grid.toRows)
private def box249_gram92_right : Option (Grid 12) := box249_gram92_rightRows.map Grid.ofRows
private theorem box249_gram92_right_eq : splitChild? (encodedSigns sides) box249_gram92_run0 0 0 3 5 (-106579511751846) true = box249_gram92_right := by decide +kernel

private def box249_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram92_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094715470828672b891b091b0718731763140318790759091709740754073104310b1a8409794857154b0a37082b891638184314031879075907390b1a8b3a5b893a8939083a9539853a15391538153a053805343515031))).map Grid.toRows)
private def box249_gram93_run0 : Option (Grid 12) := box249_gram93_run0Rows.map Grid.ofRows
private theorem box249_gram93_run0_eq : (box249_gram92_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094715470828672b891b091b0718731763140318790759091709740754073104310b1a8409794857154b0a37082b891638184314031879075907390b1a8b3a5b893a8939083a9539853a15391538153a053805343515031)) = box249_gram93_run0 := by decide +kernel

private def box249_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram93_run0.bind (run (encodedSigns sides) 17 0x10b7b197b097b18681957094715470828672b891b091b07187317631403187907590))).map Grid.toRows)
private def box249_gram93_run32 : Option (Grid 12) := box249_gram93_run32Rows.map Grid.ofRows
private theorem box249_gram93_run32_eq : (box249_gram93_run0.bind (run (encodedSigns sides) 17 0x10b7b197b097b18681957094715470828672b891b091b07187317631403187907590)) = box249_gram93_run32 := by decide +kernel

private theorem box249_gram93_run : box249_gram92_left.bind (run (encodedSigns sides) 49 0x10b7b197b097b18681957094715470828672b891b091b0718731763140318790759091709740754073104310b1a8409794857154b0a37082b891638184314031879075907390b1a8b3a5b893a8939083a9539853a15391538153a053805343515031) = box249_gram93_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0x10b7b197b097b18681957094715470828672b891b091b0718731763140318790759091709740754073104310b1a8409794857154b0a37082b891638184314031879075907390b1a8b3a5b893a8939083a9539853a15391538153a053805343515031 box249_gram93_run0_eq (box249_gram93_run32_eq)

def box249_gram93 : Tree 12 := .close 49 0x10b7b197b097b18681957094715470828672b891b091b0718731763140318790759091709740754073104310b1a8409794857154b0a37082b891638184314031879075907390b1a8b3a5b893a8939083a9539853a15391538153a053805343515031
private theorem box249_gram93_checked : box249_gram93.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram92_left = true :=
  Tree.checkToFrom_close_eq box249_gram93_run (by decide +kernel)

private def box249_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram92_right.bind (run (encodedSigns sides) 32 0xb197b186819571548672b891879176317590917097507350754073104097b18671549083805370828672b891504176318790759073909750945075407310b1a840979485715484637082b89163818431403187907590b1a88195908398539153805343515031))).map Grid.toRows)
private def box249_gram94_run0 : Option (Grid 12) := box249_gram94_run0Rows.map Grid.ofRows
private theorem box249_gram94_run0_eq : (box249_gram92_right.bind (run (encodedSigns sides) 32 0xb197b186819571548672b891879176317590917097507350754073104097b18671549083805370828672b891504176318790759073909750945075407310b1a840979485715484637082b89163818431403187907590b1a88195908398539153805343515031)) = box249_gram94_run0 := by decide +kernel

private def box249_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram94_run0.bind (run (encodedSigns sides) 19 0xb197b186819571548672b891879176317590917097507350754073104097b186715490838053))).map Grid.toRows)
private def box249_gram94_run32 : Option (Grid 12) := box249_gram94_run32Rows.map Grid.ofRows
private theorem box249_gram94_run32_eq : (box249_gram94_run0.bind (run (encodedSigns sides) 19 0xb197b186819571548672b891879176317590917097507350754073104097b186715490838053)) = box249_gram94_run32 := by decide +kernel

private theorem box249_gram94_run : box249_gram92_right.bind (run (encodedSigns sides) 51 0xb197b186819571548672b891879176317590917097507350754073104097b18671549083805370828672b891504176318790759073909750945075407310b1a840979485715484637082b89163818431403187907590b1a88195908398539153805343515031) = box249_gram94_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0xb197b186819571548672b891879176317590917097507350754073104097b18671549083805370828672b891504176318790759073909750945075407310b1a840979485715484637082b89163818431403187907590b1a88195908398539153805343515031 box249_gram94_run0_eq (box249_gram94_run32_eq)

def box249_gram94 : Tree 12 := .close 51 0xb197b186819571548672b891879176317590917097507350754073104097b18671549083805370828672b891504176318790759073909750945075407310b1a840979485715484637082b89163818431403187907590b1a88195908398539153805343515031
private theorem box249_gram94_checked : box249_gram94.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram92_right = true :=
  Tree.checkToFrom_close_eq box249_gram94_run (by decide +kernel)

def box249_gram92 : Tree 12 := .split 2 0x91836310 3 5 (-106579511751846) box249_gram93 box249_gram94
private theorem box249_gram92_checked : box249_gram92.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram91_left = true :=
  Tree.checkToFrom_split_eq box249_gram92_run box249_gram92_left_eq box249_gram92_right_eq box249_gram93_checked box249_gram94_checked

private def box249_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram91_right.bind (run (encodedSigns sides) 32 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a7316031403191707350731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310))).map Grid.toRows)
private def box249_gram95_run0 : Option (Grid 12) := box249_gram95_run0Rows.map Grid.ofRows
private theorem box249_gram95_run0_eq : (box249_gram91_right.bind (run (encodedSigns sides) 32 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a7316031403191707350731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310)) = box249_gram95_run0 := by decide +kernel

private def box249_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram95_run0.bind (run (encodedSigns sides) 32 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a731))).map Grid.toRows)
private def box249_gram95_run32 : Option (Grid 12) := box249_gram95_run32Rows.map Grid.ofRows
private theorem box249_gram95_run32_eq : (box249_gram95_run0.bind (run (encodedSigns sides) 32 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a731)) = box249_gram95_run32 := by decide +kernel

private def box249_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram95_run32.bind (run (encodedSigns sides) 16 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793))).map Grid.toRows)
private def box249_gram95_run64 : Option (Grid 12) := box249_gram95_run64Rows.map Grid.ofRows
private theorem box249_gram95_run64_eq : (box249_gram95_run32.bind (run (encodedSigns sides) 16 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793)) = box249_gram95_run64 := by decide +kernel

private theorem box249_gram95_run : box249_gram91_right.bind (run (encodedSigns sides) 80 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a7316031403191707350731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310) = box249_gram95_run64 :=
  run_from_eq (encodedSigns sides) 32 48 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a7316031403191707350731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310 box249_gram95_run0_eq (run_from_eq (encodedSigns sides) 32 16 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a731 box249_gram95_run32_eq (box249_gram95_run64_eq))

def box249_gram95 : Tree 12 := .close 80 0xb891b8718721219092809270b1709170b1a891b7b197b0977094927471548793908380727062b8918791b091b071873176317590429091709750925075407310b1a84097948571a473947094a8938463a9537082b891879163815061a541a7316031403191707350731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a731863165316031a13073106310
private theorem box249_gram95_checked : box249_gram95.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram91_right = true :=
  Tree.checkToFrom_close_eq box249_gram95_run (by decide +kernel)

def box249_gram91 : Tree 12 := .split 12 0x735065a8a893a9537590a950b0a3b89390839853a0538053 1 3 (82051364016950) box249_gram92 box249_gram95
private theorem box249_gram91_checked : box249_gram91.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram89_right = true :=
  Tree.checkToFrom_split_eq box249_gram91_run box249_gram91_left_eq box249_gram91_right_eq box249_gram92_checked box249_gram95_checked

def box249_gram89 : Tree 12 := .split 12 0x8095985350615341603165a843a6a86363816531a0316310 3 5 (-113145969877812) box249_gram90 box249_gram91
private theorem box249_gram89_checked : box249_gram89.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram88_left = true :=
  Tree.checkToFrom_split_eq box249_gram89_run box249_gram89_left_eq box249_gram89_right_eq box249_gram90_checked box249_gram91_checked

private def box249_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram88_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310))).map Grid.toRows)
private def box249_gram96_run0 : Option (Grid 12) := box249_gram96_run0Rows.map Grid.ofRows
private theorem box249_gram96_run0_eq : (box249_gram88_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310)) = box249_gram96_run0 := by decide +kernel

private theorem box249_gram96_run : box249_gram88_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310) = box249_gram96_run0 :=
  box249_gram96_run0_eq

def box249_gram96 : Tree 12 := .close 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310
private theorem box249_gram96_checked : box249_gram96.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram88_right = true :=
  Tree.checkToFrom_close_eq box249_gram96_run (by decide +kernel)

def box249_gram88 : Tree 12 := .split 3 0xa15360212130 1 3 (92440766904855) box249_gram89 box249_gram96
theorem box249_gram88_checked : box249_gram88.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram2_right = true :=
  Tree.checkToFrom_split_eq box249_gram88_run box249_gram88_left_eq box249_gram88_right_eq box249_gram89_checked box249_gram96_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
