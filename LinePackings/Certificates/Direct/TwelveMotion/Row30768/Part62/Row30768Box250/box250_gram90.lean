module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130))).map Grid.toRows)
private def box250_gram90_run0 : Option (Grid 12) := box250_gram90_run0Rows.map Grid.ofRows
private theorem box250_gram90_run0_eq : (box250_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130)) = box250_gram90_run0 := by decide +kernel

private theorem box250_gram90_run : box250_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130) = box250_gram90_run0 :=
  box250_gram90_run0_eq

private def box250_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram90_run0 0 0 1 3 (92460744397478) false).map Grid.toRows)
private def box250_gram90_left : Option (Grid 12) := box250_gram90_leftRows.map Grid.ofRows
private theorem box250_gram90_left_eq : splitChild? (encodedSigns sides) box250_gram90_run0 0 0 1 3 (92460744397478) false = box250_gram90_left := by decide +kernel

private def box250_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram90_run0 0 0 1 3 (92460744397478) true).map Grid.toRows)
private def box250_gram90_right : Option (Grid 12) := box250_gram90_rightRows.map Grid.ofRows
private theorem box250_gram90_right_eq : splitChild? (encodedSigns sides) box250_gram90_run0 0 0 1 3 (92460744397478) true = box250_gram90_right := by decide +kernel

private def box250_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram90_left.bind (run (encodedSigns sides) 13 0x8095985350615341603165a843a6a863816363816531a0316310))).map Grid.toRows)
private def box250_gram91_run0 : Option (Grid 12) := box250_gram91_run0Rows.map Grid.ofRows
private theorem box250_gram91_run0_eq : (box250_gram90_left.bind (run (encodedSigns sides) 13 0x8095985350615341603165a843a6a863816363816531a0316310)) = box250_gram91_run0 := by decide +kernel

private theorem box250_gram91_run : box250_gram90_left.bind (run (encodedSigns sides) 13 0x8095985350615341603165a843a6a863816363816531a0316310) = box250_gram91_run0 :=
  box250_gram91_run0_eq

private def box250_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram91_run0 0 0 3 5 (-113063484747254) false).map Grid.toRows)
private def box250_gram91_left : Option (Grid 12) := box250_gram91_leftRows.map Grid.ofRows
private theorem box250_gram91_left_eq : splitChild? (encodedSigns sides) box250_gram91_run0 0 0 3 5 (-113063484747254) false = box250_gram91_left := by decide +kernel

private def box250_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram91_run0 0 0 3 5 (-113063484747254) true).map Grid.toRows)
private def box250_gram91_right : Option (Grid 12) := box250_gram91_rightRows.map Grid.ofRows
private theorem box250_gram91_right_eq : splitChild? (encodedSigns sides) box250_gram91_run0 0 0 3 5 (-113063484747254) true = box250_gram91_right := by decide +kernel

private def box250_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram91_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a541534187907310b1a843a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531))).map Grid.toRows)
private def box250_gram92_run0 : Option (Grid 12) := box250_gram92_run0Rows.map Grid.ofRows
private theorem box250_gram92_run0_eq : (box250_gram91_left.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a541534187907310b1a843a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531)) = box250_gram92_run0 := by decide +kernel

private def box250_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram92_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a893))).map Grid.toRows)
private def box250_gram92_run32 : Option (Grid 12) := box250_gram92_run32Rows.map Grid.ofRows
private theorem box250_gram92_run32_eq : (box250_gram92_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a893)) = box250_gram92_run32 := by decide +kernel

private def box250_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram92_run32.bind (run (encodedSigns sides) 20 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b57091707540))).map Grid.toRows)
private def box250_gram92_run64 : Option (Grid 12) := box250_gram92_run64Rows.map Grid.ofRows
private theorem box250_gram92_run64_eq : (box250_gram92_run32.bind (run (encodedSigns sides) 20 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b57091707540)) = box250_gram92_run64 := by decide +kernel

private theorem box250_gram92_run : box250_gram91_left.bind (run (encodedSigns sides) 84 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a541534187907310b1a843a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531) = box250_gram92_run64 :=
  run_from_eq (encodedSigns sides) 32 52 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a541534187907310b1a843a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531 box250_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 20 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a893 box250_gram92_run32_eq (box250_gram92_run64_eq))

def box250_gram92 : Tree 12 := .close 84 0xb0977094b0749083985380539743708287b1b891b871b45153415041873197b0b590b570917075407310b1a8409743a681958095948571a47394a893918390837082b8918491b091b071a73187314031879091707310b1a881a58095a985948571a47394b0a3a89391839083a95398537082a7b1b8918491a681a541534187907310b1a843a6b3a58095a9859485b89391839083a56384639853a153805391435061645143516531
private theorem box250_gram92_checked : box250_gram92.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram91_left = true :=
  Tree.checkToFrom_close_eq box250_gram92_run (by decide +kernel)

private def box250_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram91_right.bind (run (encodedSigns sides) 12 0x73507590506165a8a893a953a950b89390839853a0538053))).map Grid.toRows)
private def box250_gram93_run0 : Option (Grid 12) := box250_gram93_run0Rows.map Grid.ofRows
private theorem box250_gram93_run0_eq : (box250_gram91_right.bind (run (encodedSigns sides) 12 0x73507590506165a8a893a953a950b89390839853a0538053)) = box250_gram93_run0 := by decide +kernel

private theorem box250_gram93_run : box250_gram91_right.bind (run (encodedSigns sides) 12 0x73507590506165a8a893a953a950b89390839853a0538053) = box250_gram93_run0 :=
  box250_gram93_run0_eq

private def box250_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram93_run0 0 0 1 3 (82079203122988) false).map Grid.toRows)
private def box250_gram93_left : Option (Grid 12) := box250_gram93_leftRows.map Grid.ofRows
private theorem box250_gram93_left_eq : splitChild? (encodedSigns sides) box250_gram93_run0 0 0 1 3 (82079203122988) false = box250_gram93_left := by decide +kernel

private def box250_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram93_run0 0 0 1 3 (82079203122988) true).map Grid.toRows)
private def box250_gram93_right : Option (Grid 12) := box250_gram93_rightRows.map Grid.ofRows
private theorem box250_gram93_right_eq : splitChild? (encodedSigns sides) box250_gram93_run0 0 0 1 3 (82079203122988) true = box250_gram93_right := by decide +kernel

private def box250_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram93_left.bind (run (encodedSigns sides) 1 0x9183))).map Grid.toRows)
private def box250_gram94_run0 : Option (Grid 12) := box250_gram94_run0Rows.map Grid.ofRows
private theorem box250_gram94_run0_eq : (box250_gram93_left.bind (run (encodedSigns sides) 1 0x9183)) = box250_gram94_run0 := by decide +kernel

private theorem box250_gram94_run : box250_gram93_left.bind (run (encodedSigns sides) 1 0x9183) = box250_gram94_run0 :=
  box250_gram94_run0_eq

private def box250_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram94_run0 0 0 3 5 (-106529143098080) false).map Grid.toRows)
private def box250_gram94_left : Option (Grid 12) := box250_gram94_leftRows.map Grid.ofRows
private theorem box250_gram94_left_eq : splitChild? (encodedSigns sides) box250_gram94_run0 0 0 3 5 (-106529143098080) false = box250_gram94_left := by decide +kernel

private def box250_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram94_run0 0 0 3 5 (-106529143098080) true).map Grid.toRows)
private def box250_gram94_right : Option (Grid 12) := box250_gram94_rightRows.map Grid.ofRows
private theorem box250_gram94_right_eq : splitChild? (encodedSigns sides) box250_gram94_run0 0 0 3 5 (-106529143098080) true = box250_gram94_right := by decide +kernel

private def box250_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram94_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b074715470828672b891b091b07187317631403187907590b490b47091709740754073104310b1a8409794857154b0a3a893a9537082b8916381b071b451a54184314031879075907390b1a843a6b3a590839853a15391538153a0538053645143515031))).map Grid.toRows)
private def box250_gram95_run0 : Option (Grid 12) := box250_gram95_run0Rows.map Grid.ofRows
private theorem box250_gram95_run0_eq : (box250_gram94_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b074715470828672b891b091b07187317631403187907590b490b47091709740754073104310b1a8409794857154b0a3a893a9537082b8916381b071b451a54184314031879075907390b1a843a6b3a590839853a15391538153a0538053645143515031)) = box250_gram95_run0 := by decide +kernel

private def box250_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram95_run0.bind (run (encodedSigns sides) 24 0x10b7b197b097b18681957094b074715470828672b891b091b07187317631403187907590b490b4709170974075407310))).map Grid.toRows)
private def box250_gram95_run32 : Option (Grid 12) := box250_gram95_run32Rows.map Grid.ofRows
private theorem box250_gram95_run32_eq : (box250_gram95_run0.bind (run (encodedSigns sides) 24 0x10b7b197b097b18681957094b074715470828672b891b091b07187317631403187907590b490b4709170974075407310)) = box250_gram95_run32 := by decide +kernel

private theorem box250_gram95_run : box250_gram94_left.bind (run (encodedSigns sides) 56 0x10b7b197b097b18681957094b074715470828672b891b091b07187317631403187907590b490b47091709740754073104310b1a8409794857154b0a3a893a9537082b8916381b071b451a54184314031879075907390b1a843a6b3a590839853a15391538153a0538053645143515031) = box250_gram95_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x10b7b197b097b18681957094b074715470828672b891b091b07187317631403187907590b490b47091709740754073104310b1a8409794857154b0a3a893a9537082b8916381b071b451a54184314031879075907390b1a843a6b3a590839853a15391538153a0538053645143515031 box250_gram95_run0_eq (box250_gram95_run32_eq)

def box250_gram95 : Tree 12 := .close 56 0x10b7b197b097b18681957094b074715470828672b891b091b07187317631403187907590b490b47091709740754073104310b1a8409794857154b0a3a893a9537082b8916381b071b451a54184314031879075907390b1a843a6b3a590839853a15391538153a0538053645143515031
private theorem box250_gram95_checked : box250_gram95.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram94_left = true :=
  Tree.checkToFrom_close_eq box250_gram95_run (by decide +kernel)

private def box250_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram94_right.bind (run (encodedSigns sides) 32 0x10b7b197b097b186819571549083805370828672b8918791b091b071504176317590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a8409794857154708263818431403187907590b0a39083985391538153805343515031))).map Grid.toRows)
private def box250_gram96_run0 : Option (Grid 12) := box250_gram96_run0Rows.map Grid.ofRows
private theorem box250_gram96_run0_eq : (box250_gram94_right.bind (run (encodedSigns sides) 32 0x10b7b197b097b186819571549083805370828672b8918791b091b071504176317590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a8409794857154708263818431403187907590b0a39083985391538153805343515031)) = box250_gram96_run0 := by decide +kernel

private def box250_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram96_run0.bind (run (encodedSigns sides) 22 0x10b7b197b097b186819571549083805370828672b8918791b091b07150417631759091709750735075407310))).map Grid.toRows)
private def box250_gram96_run32 : Option (Grid 12) := box250_gram96_run32Rows.map Grid.ofRows
private theorem box250_gram96_run32_eq : (box250_gram96_run0.bind (run (encodedSigns sides) 22 0x10b7b197b097b186819571549083805370828672b8918791b091b07150417631759091709750735075407310)) = box250_gram96_run32 := by decide +kernel

private theorem box250_gram96_run : box250_gram94_right.bind (run (encodedSigns sides) 54 0x10b7b197b097b186819571549083805370828672b8918791b091b071504176317590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a8409794857154708263818431403187907590b0a39083985391538153805343515031) = box250_gram96_run32 :=
  run_from_eq (encodedSigns sides) 32 22 0x10b7b197b097b186819571549083805370828672b8918791b091b071504176317590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a8409794857154708263818431403187907590b0a39083985391538153805343515031 box250_gram96_run0_eq (box250_gram96_run32_eq)

def box250_gram96 : Tree 12 := .close 54 0x10b7b197b097b186819571549083805370828672b8918791b091b071504176317590917097507350754073104097b186715470828672b89176318790759073909750945075407310b1a8409794857154708263818431403187907590b0a39083985391538153805343515031
private theorem box250_gram96_checked : box250_gram96.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram94_right = true :=
  Tree.checkToFrom_close_eq box250_gram96_run (by decide +kernel)

def box250_gram94 : Tree 12 := .split 1 0x9183 3 5 (-106529143098080) box250_gram95 box250_gram96
private theorem box250_gram94_checked : box250_gram94.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram93_left = true :=
  Tree.checkToFrom_split_eq box250_gram94_run box250_gram94_left_eq box250_gram94_right_eq box250_gram95_checked box250_gram96_checked

private def box250_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram93_right.bind (run (encodedSigns sides) 32 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a73160314031735032509150731065a8b1a843a6a186948571a4a893908384638163a953a153915380536381506164514351a541a731863165316031a13073106310))).map Grid.toRows)
private def box250_gram97_run0 : Option (Grid 12) := box250_gram97_run0Rows.map Grid.ofRows
private theorem box250_gram97_run0_eq : (box250_gram93_right.bind (run (encodedSigns sides) 32 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a73160314031735032509150731065a8b1a843a6a186948571a4a893908384638163a953a153915380536381506164514351a541a731863165316031a13073106310)) = box250_gram97_run0 := by decide +kernel

private def box250_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram97_run0.bind (run (encodedSigns sides) 32 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a731))).map Grid.toRows)
private def box250_gram97_run32 : Option (Grid 12) := box250_gram97_run32Rows.map Grid.ofRows
private theorem box250_gram97_run32_eq : (box250_gram97_run0.bind (run (encodedSigns sides) 32 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a731)) = box250_gram97_run32 := by decide +kernel

private def box250_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram97_run32.bind (run (encodedSigns sides) 22 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b19740977094927471549083))).map Grid.toRows)
private def box250_gram97_run64 : Option (Grid 12) := box250_gram97_run64Rows.map Grid.ofRows
private theorem box250_gram97_run64_eq : (box250_gram97_run32.bind (run (encodedSigns sides) 22 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b19740977094927471549083)) = box250_gram97_run64 := by decide +kernel

private theorem box250_gram97_run : box250_gram93_right.bind (run (encodedSigns sides) 86 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a73160314031735032509150731065a8b1a843a6a186948571a4a893908384638163a953a153915380536381506164514351a541a731863165316031a13073106310) = box250_gram97_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a73160314031735032509150731065a8b1a843a6a186948571a4a893908384638163a953a153915380536381506164514351a541a731863165316031a13073106310 box250_gram97_run0_eq (run_from_eq (encodedSigns sides) 32 22 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a731 box250_gram97_run32_eq (box250_gram97_run64_eq))

def box250_gram97 : Tree 12 := .close 86 0xb872b8918791b29192819871b2718721219092809270917097507540b1a891b7b1974097709492747154908380727062b8918791873176317590917097509250754042307310b1a84097948571a473947094a89390838463a95380537082b8918791638150616451a541a73160314031735032509150731065a8b1a843a6a186948571a4a893908384638163a953a153915380536381506164514351a541a731863165316031a13073106310
private theorem box250_gram97_checked : box250_gram97.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram93_right = true :=
  Tree.checkToFrom_close_eq box250_gram97_run (by decide +kernel)

def box250_gram93 : Tree 12 := .split 12 0x73507590506165a8a893a953a950b89390839853a0538053 1 3 (82079203122988) box250_gram94 box250_gram97
private theorem box250_gram93_checked : box250_gram93.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram91_right = true :=
  Tree.checkToFrom_split_eq box250_gram93_run box250_gram93_left_eq box250_gram93_right_eq box250_gram94_checked box250_gram97_checked

def box250_gram91 : Tree 12 := .split 13 0x8095985350615341603165a843a6a863816363816531a0316310 3 5 (-113063484747254) box250_gram92 box250_gram93
private theorem box250_gram91_checked : box250_gram91.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram90_left = true :=
  Tree.checkToFrom_split_eq box250_gram91_run box250_gram91_left_eq box250_gram91_right_eq box250_gram92_checked box250_gram93_checked

private def box250_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram90_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310))).map Grid.toRows)
private def box250_gram98_run0 : Option (Grid 12) := box250_gram98_run0Rows.map Grid.ofRows
private theorem box250_gram98_run0_eq : (box250_gram90_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310)) = box250_gram98_run0 := by decide +kernel

private theorem box250_gram98_run : box250_gram90_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310) = box250_gram98_run0 :=
  box250_gram98_run0_eq

def box250_gram98 : Tree 12 := .close 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310
private theorem box250_gram98_checked : box250_gram98.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram90_right = true :=
  Tree.checkToFrom_close_eq box250_gram98_run (by decide +kernel)

def box250_gram90 : Tree 12 := .split 3 0xa15360212130 1 3 (92460744397478) box250_gram91 box250_gram98
theorem box250_gram90_checked : box250_gram90.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram2_right = true :=
  Tree.checkToFrom_split_eq box250_gram90_run box250_gram90_left_eq box250_gram90_right_eq box250_gram91_checked box250_gram98_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
