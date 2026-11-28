module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

/-! # Motion replay on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130))).map Grid.toRows)
private def box251_gram90_run0 : Option (Grid 12) := box251_gram90_run0Rows.map Grid.ofRows
private theorem box251_gram90_run0_eq : (box251_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130)) = box251_gram90_run0 := by decide +kernel

private theorem box251_gram90_run : box251_gram2_right.bind (run (encodedSigns sides) 3 0xa15360212130) = box251_gram90_run0 :=
  box251_gram90_run0_eq

private def box251_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram90_run0 0 0 1 3 (92480705871446) false).map Grid.toRows)
private def box251_gram90_left : Option (Grid 12) := box251_gram90_leftRows.map Grid.ofRows
private theorem box251_gram90_left_eq : splitChild? (encodedSigns sides) box251_gram90_run0 0 0 1 3 (92480705871446) false = box251_gram90_left := by decide +kernel

private def box251_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram90_run0 0 0 1 3 (92480705871446) true).map Grid.toRows)
private def box251_gram90_right : Option (Grid 12) := box251_gram90_rightRows.map Grid.ofRows
private theorem box251_gram90_right_eq : splitChild? (encodedSigns sides) box251_gram90_run0 0 0 1 3 (92480705871446) true = box251_gram90_right := by decide +kernel

private def box251_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram90_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310))).map Grid.toRows)
private def box251_gram91_run0 : Option (Grid 12) := box251_gram91_run0Rows.map Grid.ofRows
private theorem box251_gram91_run0_eq : (box251_gram90_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310)) = box251_gram91_run0 := by decide +kernel

private theorem box251_gram91_run : box251_gram90_left.bind (run (encodedSigns sides) 12 0x8095985350615341603165a843a6a86363816531a0316310) = box251_gram91_run0 :=
  box251_gram91_run0_eq

private def box251_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram91_run0 0 0 3 5 (-112980865845965) false).map Grid.toRows)
private def box251_gram91_left : Option (Grid 12) := box251_gram91_leftRows.map Grid.ofRows
private theorem box251_gram91_left_eq : splitChild? (encodedSigns sides) box251_gram91_run0 0 0 3 5 (-112980865845965) false = box251_gram91_left := by decide +kernel

private def box251_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram91_run0 0 0 3 5 (-112980865845965) true).map Grid.toRows)
private def box251_gram91_right : Option (Grid 12) := box251_gram91_rightRows.map Grid.ofRows
private theorem box251_gram91_right_eq : splitChild? (encodedSigns sides) box251_gram91_run0 0 0 3 5 (-112980865845965) true = box251_gram91_right := by decide +kernel

private def box251_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram91_left.bind (run (encodedSigns sides) 32 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5809571a4a89391839083a9539853a0537082a7b1b891a6816381a54153418790a950b1a843a681a68095b893918390839853a153805391435061645143516531))).map Grid.toRows)
private def box251_gram92_run0 : Option (Grid 12) := box251_gram92_run0Rows.map Grid.ofRows
private theorem box251_gram92_run0_eq : (box251_gram91_left.bind (run (encodedSigns sides) 32 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5809571a4a89391839083a9539853a0537082a7b1b891a6816381a54153418790a950b1a843a681a68095b893918390839853a153805391435061645143516531)) = box251_gram92_run0 := by decide +kernel

private def box251_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram92_run0.bind (run (encodedSigns sides) 32 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5))).map Grid.toRows)
private def box251_gram92_run32 : Option (Grid 12) := box251_gram92_run32Rows.map Grid.ofRows
private theorem box251_gram92_run32_eq : (box251_gram92_run0.bind (run (encodedSigns sides) 32 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5)) = box251_gram92_run32 := by decide +kernel

private def box251_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram92_run32.bind (run (encodedSigns sides) 22 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310))).map Grid.toRows)
private def box251_gram92_run64 : Option (Grid 12) := box251_gram92_run64Rows.map Grid.ofRows
private theorem box251_gram92_run64_eq : (box251_gram92_run32.bind (run (encodedSigns sides) 22 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310)) = box251_gram92_run64 := by decide +kernel

private theorem box251_gram92_run : box251_gram91_left.bind (run (encodedSigns sides) 86 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5809571a4a89391839083a9539853a0537082a7b1b891a6816381a54153418790a950b1a843a681a68095b893918390839853a153805391435061645143516531) = box251_gram92_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5809571a4a89391839083a9539853a0537082a7b1b891a6816381a54153418790a950b1a843a681a68095b893918390839853a153805391435061645143516531 box251_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 22 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5 box251_gram92_run32_eq (box251_gram92_run64_eq))

def box251_gram92 : Tree 12 := .close 86 0xb0977094b074908398538053708287b1b891b871b451534150418731403197b0b590b5709170975075407310b1a8409743a681958095948571a49183908398537082b8918491b0916381b07150615341a73187316531403187909170731065a8b1a884a643a663a581a5b0a5809571a4a89391839083a9539853a0537082a7b1b891a6816381a54153418790a950b1a843a681a68095b893918390839853a153805391435061645143516531
private theorem box251_gram92_checked : box251_gram92.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram91_left = true :=
  Tree.checkToFrom_close_eq box251_gram92_run (by decide +kernel)

private def box251_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram91_right.bind (run (encodedSigns sides) 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053))).map Grid.toRows)
private def box251_gram93_run0 : Option (Grid 12) := box251_gram93_run0Rows.map Grid.ofRows
private theorem box251_gram93_run0_eq : (box251_gram91_right.bind (run (encodedSigns sides) 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053)) = box251_gram93_run0 := by decide +kernel

private theorem box251_gram93_run : box251_gram91_right.bind (run (encodedSigns sides) 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053) = box251_gram93_run0 :=
  box251_gram93_run0_eq

private def box251_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram93_run0 0 0 1 3 (82107030085902) false).map Grid.toRows)
private def box251_gram93_left : Option (Grid 12) := box251_gram93_leftRows.map Grid.ofRows
private theorem box251_gram93_left_eq : splitChild? (encodedSigns sides) box251_gram93_run0 0 0 1 3 (82107030085902) false = box251_gram93_left := by decide +kernel

private def box251_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram93_run0 0 0 1 3 (82107030085902) true).map Grid.toRows)
private def box251_gram93_right : Option (Grid 12) := box251_gram93_rightRows.map Grid.ofRows
private theorem box251_gram93_right_eq : splitChild? (encodedSigns sides) box251_gram93_run0 0 0 1 3 (82107030085902) true = box251_gram93_right := by decide +kernel

private def box251_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram93_left.bind (run (encodedSigns sides) 3 0x918384638153))).map Grid.toRows)
private def box251_gram94_run0 : Option (Grid 12) := box251_gram94_run0Rows.map Grid.ofRows
private theorem box251_gram94_run0_eq : (box251_gram93_left.bind (run (encodedSigns sides) 3 0x918384638153)) = box251_gram94_run0 := by decide +kernel

private theorem box251_gram94_run : box251_gram93_left.bind (run (encodedSigns sides) 3 0x918384638153) = box251_gram94_run0 :=
  box251_gram94_run0_eq

private def box251_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram94_run0 0 0 3 5 (-106478698529065) false).map Grid.toRows)
private def box251_gram94_left : Option (Grid 12) := box251_gram94_leftRows.map Grid.ofRows
private theorem box251_gram94_left_eq : splitChild? (encodedSigns sides) box251_gram94_run0 0 0 3 5 (-106478698529065) false = box251_gram94_left := by decide +kernel

private def box251_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram94_run0 0 0 3 5 (-106478698529065) true).map Grid.toRows)
private def box251_gram94_right : Option (Grid 12) := box251_gram94_rightRows.map Grid.ofRows
private theorem box251_gram94_right_eq : splitChild? (encodedSigns sides) box251_gram94_run0 0 0 3 5 (-106478698529065) true = box251_gram94_right := by decide +kernel

private def box251_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram94_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b074715470828672b891b09187317631403187907590b490b47091709740754073104310b1a8409794857154b0a37082b8916381b4318431403187907590b1a843a6b3a58195a8939083a9539853a1539153a0538053b0716451435150317350))).map Grid.toRows)
private def box251_gram95_run0 : Option (Grid 12) := box251_gram95_run0Rows.map Grid.ofRows
private theorem box251_gram95_run0_eq : (box251_gram94_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b18681957094b074715470828672b891b09187317631403187907590b490b47091709740754073104310b1a8409794857154b0a37082b8916381b4318431403187907590b1a843a6b3a58195a8939083a9539853a1539153a0538053b0716451435150317350)) = box251_gram95_run0 := by decide +kernel

private def box251_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram95_run0.bind (run (encodedSigns sides) 22 0x10b7b197b097b18681957094b074715470828672b891b09187317631403187907590b490b470917097407540))).map Grid.toRows)
private def box251_gram95_run32 : Option (Grid 12) := box251_gram95_run32Rows.map Grid.ofRows
private theorem box251_gram95_run32_eq : (box251_gram95_run0.bind (run (encodedSigns sides) 22 0x10b7b197b097b18681957094b074715470828672b891b09187317631403187907590b490b470917097407540)) = box251_gram95_run32 := by decide +kernel

private theorem box251_gram95_run : box251_gram94_left.bind (run (encodedSigns sides) 54 0x10b7b197b097b18681957094b074715470828672b891b09187317631403187907590b490b47091709740754073104310b1a8409794857154b0a37082b8916381b4318431403187907590b1a843a6b3a58195a8939083a9539853a1539153a0538053b0716451435150317350) = box251_gram95_run32 :=
  run_from_eq (encodedSigns sides) 32 22 0x10b7b197b097b18681957094b074715470828672b891b09187317631403187907590b490b47091709740754073104310b1a8409794857154b0a37082b8916381b4318431403187907590b1a843a6b3a58195a8939083a9539853a1539153a0538053b0716451435150317350 box251_gram95_run0_eq (box251_gram95_run32_eq)

def box251_gram95 : Tree 12 := .close 54 0x10b7b197b097b18681957094b074715470828672b891b09187317631403187907590b490b47091709740754073104310b1a8409794857154b0a37082b8916381b4318431403187907590b1a843a6b3a58195a8939083a9539853a1539153a0538053b0716451435150317350
private theorem box251_gram95_checked : box251_gram95.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram94_left = true :=
  Tree.checkToFrom_close_eq box251_gram95_run (by decide +kernel)

private def box251_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram94_right.bind (run (encodedSigns sides) 32 0x10b7b197b097b1868195715470828672b891b091b071763187907590917097507350754073104097b186715470828672b89187317631879075907390945075407310b1a871547082b8916381403187907590b1a88195908398539153805343515031))).map Grid.toRows)
private def box251_gram96_run0 : Option (Grid 12) := box251_gram96_run0Rows.map Grid.ofRows
private theorem box251_gram96_run0_eq : (box251_gram94_right.bind (run (encodedSigns sides) 32 0x10b7b197b097b1868195715470828672b891b091b071763187907590917097507350754073104097b186715470828672b89187317631879075907390945075407310b1a871547082b8916381403187907590b1a88195908398539153805343515031)) = box251_gram96_run0 := by decide +kernel

private def box251_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram96_run0.bind (run (encodedSigns sides) 17 0x10b7b197b097b1868195715470828672b891b091b071763187907590917097507350))).map Grid.toRows)
private def box251_gram96_run32 : Option (Grid 12) := box251_gram96_run32Rows.map Grid.ofRows
private theorem box251_gram96_run32_eq : (box251_gram96_run0.bind (run (encodedSigns sides) 17 0x10b7b197b097b1868195715470828672b891b091b071763187907590917097507350)) = box251_gram96_run32 := by decide +kernel

private theorem box251_gram96_run : box251_gram94_right.bind (run (encodedSigns sides) 49 0x10b7b197b097b1868195715470828672b891b091b071763187907590917097507350754073104097b186715470828672b89187317631879075907390945075407310b1a871547082b8916381403187907590b1a88195908398539153805343515031) = box251_gram96_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0x10b7b197b097b1868195715470828672b891b091b071763187907590917097507350754073104097b186715470828672b89187317631879075907390945075407310b1a871547082b8916381403187907590b1a88195908398539153805343515031 box251_gram96_run0_eq (box251_gram96_run32_eq)

def box251_gram96 : Tree 12 := .close 49 0x10b7b197b097b1868195715470828672b891b091b071763187907590917097507350754073104097b186715470828672b89187317631879075907390945075407310b1a871547082b8916381403187907590b1a88195908398539153805343515031
private theorem box251_gram96_checked : box251_gram96.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram94_right = true :=
  Tree.checkToFrom_close_eq box251_gram96_run (by decide +kernel)

def box251_gram94 : Tree 12 := .split 3 0x918384638153 3 5 (-106478698529065) box251_gram95 box251_gram96
private theorem box251_gram94_checked : box251_gram94.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram93_left = true :=
  Tree.checkToFrom_split_eq box251_gram94_run box251_gram94_left_eq box251_gram94_right_eq box251_gram95_checked box251_gram96_checked

private def box251_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram93_right.bind (run (encodedSigns sides) 32 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a1539153805363813261506164514351a541a73186316531a130213073106310))).map Grid.toRows)
private def box251_gram97_run0 : Option (Grid 12) := box251_gram97_run0Rows.map Grid.ofRows
private theorem box251_gram97_run0_eq : (box251_gram93_right.bind (run (encodedSigns sides) 32 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a1539153805363813261506164514351a541a73186316531a130213073106310)) = box251_gram97_run0 := by decide +kernel

private def box251_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram97_run0.bind (run (encodedSigns sides) 32 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541))).map Grid.toRows)
private def box251_gram97_run32 : Option (Grid 12) := box251_gram97_run32Rows.map Grid.ofRows
private theorem box251_gram97_run32_eq : (box251_gram97_run0.bind (run (encodedSigns sides) 32 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541)) = box251_gram97_run32 := by decide +kernel

private def box251_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram97_run32.bind (run (encodedSigns sides) 32 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631))).map Grid.toRows)
private def box251_gram97_run64 : Option (Grid 12) := box251_gram97_run64Rows.map Grid.ofRows
private theorem box251_gram97_run64_eq : (box251_gram97_run32.bind (run (encodedSigns sides) 32 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631)) = box251_gram97_run64 := by decide +kernel

private def box251_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram97_run64.bind (run (encodedSigns sides) 7 0x70b6b09590835083805380927082))).map Grid.toRows)
private def box251_gram97_run96 : Option (Grid 12) := box251_gram97_run96Rows.map Grid.ofRows
private theorem box251_gram97_run96_eq : (box251_gram97_run64.bind (run (encodedSigns sides) 7 0x70b6b09590835083805380927082)) = box251_gram97_run96 := by decide +kernel

private theorem box251_gram97_run : box251_gram93_right.bind (run (encodedSigns sides) 103 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a1539153805363813261506164514351a541a73186316531a130213073106310) = box251_gram97_run96 :=
  run_from_eq (encodedSigns sides) 32 71 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a1539153805363813261506164514351a541a73186316531a130213073106310 box251_gram97_run0_eq (run_from_eq (encodedSigns sides) 32 39 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541 box251_gram97_run32_eq (run_from_eq (encodedSigns sides) 32 7 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631 box251_gram97_run64_eq (box251_gram97_run96_eq)))

def box251_gram97 : Tree 12 := .close 103 0x70b6b0959083508380538092708260729281b07150414031b5709270917021709750754076204310b1a8409794857094927471548793908384632163805376437062b891b091b071506164517631603140317590429091709750925032507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a73160314031731065a8b1a843a6a186948571a491a3a893928384638163a953a1539153805363813261506164514351a541a73186316531a130213073106310
private theorem box251_gram97_checked : box251_gram97.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram93_right = true :=
  Tree.checkToFrom_close_eq box251_gram97_run (by decide +kernel)

def box251_gram93 : Tree 12 := .split 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053 1 3 (82107030085902) box251_gram94 box251_gram97
private theorem box251_gram93_checked : box251_gram93.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram91_right = true :=
  Tree.checkToFrom_split_eq box251_gram93_run box251_gram93_left_eq box251_gram93_right_eq box251_gram94_checked box251_gram97_checked

def box251_gram91 : Tree 12 := .split 12 0x8095985350615341603165a843a6a86363816531a0316310 3 5 (-112980865845965) box251_gram92 box251_gram93
private theorem box251_gram91_checked : box251_gram91.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram90_left = true :=
  Tree.checkToFrom_split_eq box251_gram91_run box251_gram91_left_eq box251_gram91_right_eq box251_gram92_checked box251_gram93_checked

private def box251_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram90_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310))).map Grid.toRows)
private def box251_gram98_run0 : Option (Grid 12) := box251_gram98_run0Rows.map Grid.ofRows
private theorem box251_gram98_run0_eq : (box251_gram90_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310)) = box251_gram98_run0 := by decide +kernel

private theorem box251_gram98_run : box251_gram90_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310) = box251_gram98_run0 :=
  box251_gram98_run0_eq

def box251_gram98 : Tree 12 := .close 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310
private theorem box251_gram98_checked : box251_gram98.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram90_right = true :=
  Tree.checkToFrom_close_eq box251_gram98_run (by decide +kernel)

def box251_gram90 : Tree 12 := .split 3 0xa15360212130 1 3 (92480705871446) box251_gram91 box251_gram98
theorem box251_gram90_checked : box251_gram90.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram2_right = true :=
  Tree.checkToFrom_split_eq box251_gram90_run box251_gram90_left_eq box251_gram90_right_eq box251_gram91_checked box251_gram98_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
