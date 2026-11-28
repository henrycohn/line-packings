module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

/-! # Motion replay on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram70_left.bind (run (encodedSigns sides) 32 0x43a6a143638164317590917043a6a1868195a985a57491839083a863708286726381a7317631753164318031a186819571549183a8638672638176317531759091708195918390837082867263818731763181957394b094715491838053504140317590439780959053638143515041753140317310))).map Grid.toRows)
private def box247_gram71_run0 : Option (Grid 12) := box247_gram71_run0Rows.map Grid.ofRows
private theorem box247_gram71_run0_eq : (box247_gram70_left.bind (run (encodedSigns sides) 32 0x43a6a143638164317590917043a6a1868195a985a57491839083a863708286726381a7317631753164318031a186819571549183a8638672638176317531759091708195918390837082867263818731763181957394b094715491838053504140317590439780959053638143515041753140317310)) = box247_gram71_run0 := by decide +kernel

private def box247_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram71_run0.bind (run (encodedSigns sides) 27 0x43a6a143638164317590917043a6a1868195a985a57491839083a863708286726381a7317631753164318031a186819571549183a863))).map Grid.toRows)
private def box247_gram71_run32 : Option (Grid 12) := box247_gram71_run32Rows.map Grid.ofRows
private theorem box247_gram71_run32_eq : (box247_gram71_run0.bind (run (encodedSigns sides) 27 0x43a6a143638164317590917043a6a1868195a985a57491839083a863708286726381a7317631753164318031a186819571549183a863)) = box247_gram71_run32 := by decide +kernel

private theorem box247_gram71_run : box247_gram70_left.bind (run (encodedSigns sides) 59 0x43a6a143638164317590917043a6a1868195a985a57491839083a863708286726381a7317631753164318031a186819571549183a8638672638176317531759091708195918390837082867263818731763181957394b094715491838053504140317590439780959053638143515041753140317310) = box247_gram71_run32 :=
  run_from_eq (encodedSigns sides) 32 27 0x43a6a143638164317590917043a6a1868195a985a57491839083a863708286726381a7317631753164318031a186819571549183a8638672638176317531759091708195918390837082867263818731763181957394b094715491838053504140317590439780959053638143515041753140317310 box247_gram71_run0_eq (box247_gram71_run32_eq)

private def box247_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram71_run32 0 0 3 5 (-102852705830011) false).map Grid.toRows)
private def box247_gram71_left : Option (Grid 12) := box247_gram71_leftRows.map Grid.ofRows
private theorem box247_gram71_left_eq : splitChild? (encodedSigns sides) box247_gram71_run32 0 0 3 5 (-102852705830011) false = box247_gram71_left := by decide +kernel

private def box247_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram71_run32 0 0 3 5 (-102852705830011) true).map Grid.toRows)
private def box247_gram71_right : Option (Grid 12) := box247_gram71_rightRows.map Grid.ofRows
private theorem box247_gram71_right_eq : splitChild? (encodedSigns sides) box247_gram71_run32 0 0 3 5 (-102852705830011) true = box247_gram71_right := by decide +kernel

private def box247_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram71_left.bind (run (encodedSigns sides) 32 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731763175316431917043a6b186a186b8a581957394a5747154a8939183a95370826381b8719451a7318731643175908195a5749183908398538053a143b071a731))).map Grid.toRows)
private def box247_gram72_run0 : Option (Grid 12) := box247_gram72_run0Rows.map Grid.ofRows
private theorem box247_gram72_run0_eq : (box247_gram71_left.bind (run (encodedSigns sides) 32 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731763175316431917043a6b186a186b8a581957394a5747154a8939183a95370826381b8719451a7318731643175908195a5749183908398538053a143b071a731)) = box247_gram72_run0 := by decide +kernel

private def box247_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram72_run0.bind (run (encodedSigns sides) 32 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731))).map Grid.toRows)
private def box247_gram72_run32 : Option (Grid 12) := box247_gram72_run32Rows.map Grid.ofRows
private theorem box247_gram72_run32_eq : (box247_gram72_run0.bind (run (encodedSigns sides) 32 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731)) = box247_gram72_run32 := by decide +kernel

private def box247_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram72_run32.bind (run (encodedSigns sides) 22 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381))).map Grid.toRows)
private def box247_gram72_run64 : Option (Grid 12) := box247_gram72_run64Rows.map Grid.ofRows
private theorem box247_gram72_run64_eq : (box247_gram72_run32.bind (run (encodedSigns sides) 22 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381)) = box247_gram72_run64 := by decide +kernel

private theorem box247_gram72_run : box247_gram71_left.bind (run (encodedSigns sides) 86 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731763175316431917043a6b186a186b8a581957394a5747154a8939183a95370826381b8719451a7318731643175908195a5749183908398538053a143b071a731) = box247_gram72_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731763175316431917043a6b186a186b8a581957394a5747154a8939183a95370826381b8719451a7318731643175908195a5749183908398538053a143b071a731 box247_gram72_run0_eq (run_from_eq (encodedSigns sides) 32 22 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731 box247_gram72_run32_eq (box247_gram72_run64_eq))

private def box247_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram72_run64 0 0 1 3 (40375191442635) false).map Grid.toRows)
private def box247_gram72_left : Option (Grid 12) := box247_gram72_leftRows.map Grid.ofRows
private theorem box247_gram72_left_eq : splitChild? (encodedSigns sides) box247_gram72_run64 0 0 1 3 (40375191442635) false = box247_gram72_left := by decide +kernel

private def box247_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram72_run64 0 0 1 3 (40375191442635) true).map Grid.toRows)
private def box247_gram72_right : Option (Grid 12) := box247_gram72_rightRows.map Grid.ofRows
private theorem box247_gram72_right_eq : splitChild? (encodedSigns sides) box247_gram72_run64 0 0 1 3 (40375191442635) true = box247_gram72_right := by decide +kernel

private def box247_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram72_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310))).map Grid.toRows)
private def box247_gram73_run0 : Option (Grid 12) := box247_gram73_run0Rows.map Grid.ofRows
private theorem box247_gram73_run0_eq : (box247_gram72_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310)) = box247_gram73_run0 := by decide +kernel

private theorem box247_gram73_run : box247_gram72_left.bind (run (encodedSigns sides) 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310) = box247_gram73_run0 :=
  box247_gram73_run0_eq

def box247_gram73 : Tree 12 := .close 19 0x31b6b3a6b3a563a5b1a5a574a7939753a743a643a143638173514351753165316431b5907310
private theorem box247_gram73_checked : box247_gram73.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram72_left = true :=
  Tree.checkToFrom_close_eq box247_gram73_run (by decide +kernel)

private def box247_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram72_right.bind (run (encodedSigns sides) 28 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b5909170b1a843a6a1869083a143708286726381435150417631643180314031))).map Grid.toRows)
private def box247_gram74_run0 : Option (Grid 12) := box247_gram74_run0Rows.map Grid.ofRows
private theorem box247_gram74_run0_eq : (box247_gram72_right.bind (run (encodedSigns sides) 28 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b5909170b1a843a6a1869083a143708286726381435150417631643180314031)) = box247_gram74_run0 := by decide +kernel

private theorem box247_gram74_run : box247_gram72_right.bind (run (encodedSigns sides) 28 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b5909170b1a843a6a1869083a143708286726381435150417631643180314031) = box247_gram74_run0 :=
  box247_gram74_run0_eq

def box247_gram74 : Tree 12 := .close 28 0xa8b6b8a5a574a893a9438672a681b8619451a73176317531b5909170b1a843a6a1869083a143708286726381435150417631643180314031
private theorem box247_gram74_checked : box247_gram74.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram72_right = true :=
  Tree.checkToFrom_close_eq box247_gram74_run (by decide +kernel)

def box247_gram72 : Tree 12 := .split 86 0xb09143a6b186b8a5a574a893a953b590b0916381a731643143a6b186a186b8a5a574a893a953a14386726381a73176316431b59043a6a186a574a893a953a1438672b0916381a731763143a6b186a18681957394a5747154a8939183a953a14386726381b8719451a7318731763175316431917043a6b186a186b8a581957394a5747154a8939183a95370826381b8719451a7318731643175908195a5749183908398538053a143b071a731 1 3 (40375191442635) box247_gram73 box247_gram74
private theorem box247_gram72_checked : box247_gram72.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram71_left = true :=
  Tree.checkToFrom_split_eq box247_gram72_run box247_gram72_left_eq box247_gram72_right_eq box247_gram73_checked box247_gram74_checked

private def box247_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram71_right.bind (run (encodedSigns sides) 32 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b570317065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a1438672b871735143516051a7317631753165316031b5707350))).map Grid.toRows)
private def box247_gram75_run0 : Option (Grid 12) := box247_gram75_run0Rows.map Grid.ofRows
private theorem box247_gram75_run0_eq : (box247_gram71_right.bind (run (encodedSigns sides) 32 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b570317065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a1438672b871735143516051a7317631753165316031b5707350)) = box247_gram75_run0 := by decide +kernel

private def box247_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram75_run0.bind (run (encodedSigns sides) 11 0xb1a8b8a6b186b865a893a953a1538672a681b871b861))).map Grid.toRows)
private def box247_gram75_run32 : Option (Grid 12) := box247_gram75_run32Rows.map Grid.ofRows
private theorem box247_gram75_run32_eq : (box247_gram75_run0.bind (run (encodedSigns sides) 11 0xb1a8b8a6b186b865a893a953a1538672a681b871b861)) = box247_gram75_run32 := by decide +kernel

private theorem box247_gram75_run : box247_gram71_right.bind (run (encodedSigns sides) 43 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b570317065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a1438672b871735143516051a7317631753165316031b5707350) = box247_gram75_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b570317065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a1438672b871735143516051a7317631753165316031b5707350 box247_gram75_run0_eq (box247_gram75_run32_eq)

def box247_gram75 : Tree 12 := .close 43 0xb1a8b8a6b186b865a893a953a1538672a681b871b861873176316531b570317065a8b1a8b8a563a58195b065a5747154a8938793a95398539153a743a1438672b871735143516051a7317631753165316031b5707350
private theorem box247_gram75_checked : box247_gram75.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram71_right = true :=
  Tree.checkToFrom_close_eq box247_gram75_run (by decide +kernel)

def box247_gram71 : Tree 12 := .split 59 0x43a6a143638164317590917043a6a1868195a985a57491839083a863708286726381a7317631753164318031a186819571549183a8638672638176317531759091708195918390837082867263818731763181957394b094715491838053504140317590439780959053638143515041753140317310 3 5 (-102852705830011) box247_gram72 box247_gram75
theorem box247_gram71_checked : box247_gram71.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram70_left = true :=
  Tree.checkToFrom_split_eq box247_gram71_run box247_gram71_left_eq box247_gram71_right_eq box247_gram72_checked box247_gram75_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
