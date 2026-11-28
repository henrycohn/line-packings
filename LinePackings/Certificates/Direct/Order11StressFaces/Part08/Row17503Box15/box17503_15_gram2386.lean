module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2370_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_15_gram2386_run0 : Option (Grid 11) := box17503_15_gram2386_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2386_run0_eq : (box17503_15_gram2370_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_15_gram2386_run0 := by decide +kernel

private theorem box17503_15_gram2386_run : box17503_15_gram2370_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_15_gram2386_run0 :=
  box17503_15_gram2386_run0_eq

private def box17503_15_gram2386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2386_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2386_left : Option (Grid 11) := box17503_15_gram2386_leftRows.map Grid.ofRows
private theorem box17503_15_gram2386_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2386_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2386_left := by decide +kernel

private def box17503_15_gram2386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2386_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2386_right : Option (Grid 11) := box17503_15_gram2386_rightRows.map Grid.ofRows
private theorem box17503_15_gram2386_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2386_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2386_right := by decide +kernel

private def box17503_15_gram2387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2386_left.bind (run row17503Orientation.signs 5 0x938191a451a4a981a031))).map Grid.toRows)
private def box17503_15_gram2387_run0 : Option (Grid 11) := box17503_15_gram2387_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2387_run0_eq : (box17503_15_gram2386_left.bind (run row17503Orientation.signs 5 0x938191a451a4a981a031)) = box17503_15_gram2387_run0 := by decide +kernel

private theorem box17503_15_gram2387_run : box17503_15_gram2386_left.bind (run row17503Orientation.signs 5 0x938191a451a4a981a031) = box17503_15_gram2387_run0 :=
  box17503_15_gram2387_run0_eq

private def box17503_15_gram2387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2387_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram2387_left : Option (Grid 11) := box17503_15_gram2387_leftRows.map Grid.ofRows
private theorem box17503_15_gram2387_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2387_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram2387_left := by decide +kernel

private def box17503_15_gram2387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2387_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram2387_right : Option (Grid 11) := box17503_15_gram2387_rightRows.map Grid.ofRows
private theorem box17503_15_gram2387_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2387_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram2387_right := by decide +kernel

private def box17503_15_gram2388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2387_left.bind (run row17503Orientation.signs 8 0x53a8a371903191a886a7718387a150a140a1a081))).map Grid.toRows)
private def box17503_15_gram2388_run0 : Option (Grid 11) := box17503_15_gram2388_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2388_run0_eq : (box17503_15_gram2387_left.bind (run row17503Orientation.signs 8 0x53a8a371903191a886a7718387a150a140a1a081)) = box17503_15_gram2388_run0 := by decide +kernel

private def box17503_15_gram2388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2388_run0.bind (run row17503Orientation.signs 2 0x53a8a371))).map Grid.toRows)
private def box17503_15_gram2388_run8 : Option (Grid 11) := box17503_15_gram2388_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2388_run8_eq : (box17503_15_gram2388_run0.bind (run row17503Orientation.signs 2 0x53a8a371)) = box17503_15_gram2388_run8 := by decide +kernel

private theorem box17503_15_gram2388_run : box17503_15_gram2387_left.bind (run row17503Orientation.signs 10 0x53a8a371903191a886a7718387a150a140a1a081) = box17503_15_gram2388_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a371903191a886a7718387a150a140a1a081 box17503_15_gram2388_run0_eq (box17503_15_gram2388_run8_eq)

private def box17503_15_gram2388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2388_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2388_left : Option (Grid 11) := box17503_15_gram2388_leftRows.map Grid.ofRows
private theorem box17503_15_gram2388_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2388_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2388_left := by decide +kernel

private def box17503_15_gram2388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2388_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2388_right : Option (Grid 11) := box17503_15_gram2388_rightRows.map Grid.ofRows
private theorem box17503_15_gram2388_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2388_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2388_right := by decide +kernel

private def box17503_15_gram2389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2388_left.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081a251215051a850a884a19381a0818031))).map Grid.toRows)
private def box17503_15_gram2389_run0 : Option (Grid 11) := box17503_15_gram2389_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2389_run0_eq : (box17503_15_gram2388_left.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081a251215051a850a884a19381a0818031)) = box17503_15_gram2389_run0 := by decide +kernel

private def box17503_15_gram2389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2389_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081))).map Grid.toRows)
private def box17503_15_gram2389_run8 : Option (Grid 11) := box17503_15_gram2389_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2389_run8_eq : (box17503_15_gram2389_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081)) = box17503_15_gram2389_run8 := by decide +kernel

private def box17503_15_gram2389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2389_run8.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480))).map Grid.toRows)
private def box17503_15_gram2389_run16 : Option (Grid 11) := box17503_15_gram2389_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2389_run16_eq : (box17503_15_gram2389_run8.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480)) = box17503_15_gram2389_run16 := by decide +kernel

private def box17503_15_gram2389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2389_run16.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a2859285608493819081))).map Grid.toRows)
private def box17503_15_gram2389_run24 : Option (Grid 11) := box17503_15_gram2389_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2389_run24_eq : (box17503_15_gram2389_run16.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a2859285608493819081)) = box17503_15_gram2389_run24 := by decide +kernel

private def box17503_15_gram2389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2389_run24.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0))).map Grid.toRows)
private def box17503_15_gram2389_run32 : Option (Grid 11) := box17503_15_gram2389_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2389_run32_eq : (box17503_15_gram2389_run24.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0)) = box17503_15_gram2389_run32 := by decide +kernel

private def box17503_15_gram2389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2389_run32.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a94191808240))).map Grid.toRows)
private def box17503_15_gram2389_run40 : Option (Grid 11) := box17503_15_gram2389_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2389_run40_eq : (box17503_15_gram2389_run32.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25342539381a94191808240)) = box17503_15_gram2389_run40 := by decide +kernel

private def box17503_15_gram2389_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2389_run40.bind (run row17503Orientation.signs 3 0x321032a921a8))).map Grid.toRows)
private def box17503_15_gram2389_run48 : Option (Grid 11) := box17503_15_gram2389_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2389_run48_eq : (box17503_15_gram2389_run40.bind (run row17503Orientation.signs 3 0x321032a921a8)) = box17503_15_gram2389_run48 := by decide +kernel

private theorem box17503_15_gram2389_run : box17503_15_gram2388_left.bind (run row17503Orientation.signs 51 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081a251215051a850a884a19381a0818031) = box17503_15_gram2389_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081a251215051a850a884a19381a0818031 box17503_15_gram2389_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081 box17503_15_gram2389_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480 box17503_15_gram2389_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a2859285608493819081 box17503_15_gram2389_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0 box17503_15_gram2389_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a8a28521a4a25342539381a94191808240 box17503_15_gram2389_run40_eq (box17503_15_gram2389_run48_eq))))))

def box17503_15_gram2389 : Tree 11 := .close 51 0x321032a921a8a28521a4a25342539381a941918082403240429692a34253a943906292a121a0648032404296a28592856084938190818671425182a095a8a285619482a06480612091a4a9439543605254a143814081a251215051a850a884a19381a0818031
private theorem box17503_15_gram2389_checked : box17503_15_gram2389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2388_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2389_run (by decide +kernel)

private def box17503_15_gram2390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2388_right.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a495a3718387a184a1a9819381a0818031))).map Grid.toRows)
private def box17503_15_gram2390_run0 : Option (Grid 11) := box17503_15_gram2390_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run0_eq : (box17503_15_gram2388_right.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a495a3718387a184a1a9819381a0818031)) = box17503_15_gram2390_run0 := by decide +kernel

private def box17503_15_gram2390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run0.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a4))).map Grid.toRows)
private def box17503_15_gram2390_run8 : Option (Grid 11) := box17503_15_gram2390_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run8_eq : (box17503_15_gram2390_run0.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a4)) = box17503_15_gram2390_run8 := by decide +kernel

private def box17503_15_gram2390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run8.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a9416480))).map Grid.toRows)
private def box17503_15_gram2390_run16 : Option (Grid 11) := box17503_15_gram2390_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run16_eq : (box17503_15_gram2390_run8.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a9416480)) = box17503_15_gram2390_run16 := by decide +kernel

private def box17503_15_gram2390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run16.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a94164805198))).map Grid.toRows)
private def box17503_15_gram2390_run24 : Option (Grid 11) := box17503_15_gram2390_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run24_eq : (box17503_15_gram2390_run16.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a94164805198)) = box17503_15_gram2390_run24 := by decide +kernel

private def box17503_15_gram2390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run24.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150))).map Grid.toRows)
private def box17503_15_gram2390_run32 : Option (Grid 11) := box17503_15_gram2390_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run32_eq : (box17503_15_gram2390_run24.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150)) = box17503_15_gram2390_run32 := by decide +kernel

private def box17503_15_gram2390_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run32.bind (run row17503Orientation.signs 8 0x42966084924386716480429661946084924386716480429661949243867164804296619460849243867164804296619492438671648042966194924343818671425164803210429661946084))).map Grid.toRows)
private def box17503_15_gram2390_run40 : Option (Grid 11) := box17503_15_gram2390_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run40_eq : (box17503_15_gram2390_run32.bind (run row17503Orientation.signs 8 0x42966084924386716480429661946084924386716480429661949243867164804296619460849243867164804296619492438671648042966194924343818671425164803210429661946084)) = box17503_15_gram2390_run40 := by decide +kernel

private def box17503_15_gram2390_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run40.bind (run row17503Orientation.signs 8 0x429660849243867164804296619460849243867164804296619492438671648042966194608492438671648042966194924386716480429661949243))).map Grid.toRows)
private def box17503_15_gram2390_run48 : Option (Grid 11) := box17503_15_gram2390_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run48_eq : (box17503_15_gram2390_run40.bind (run row17503Orientation.signs 8 0x429660849243867164804296619460849243867164804296619492438671648042966194608492438671648042966194924386716480429661949243)) = box17503_15_gram2390_run48 := by decide +kernel

private def box17503_15_gram2390_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run48.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480))).map Grid.toRows)
private def box17503_15_gram2390_run56 : Option (Grid 11) := box17503_15_gram2390_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run56_eq : (box17503_15_gram2390_run48.bind (run row17503Orientation.signs 8 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480)) = box17503_15_gram2390_run56 := by decide +kernel

private def box17503_15_gram2390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run56.bind (run row17503Orientation.signs 8 0x42966084924386716480429661946084924386716480429661949243))).map Grid.toRows)
private def box17503_15_gram2390_run64 : Option (Grid 11) := box17503_15_gram2390_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run64_eq : (box17503_15_gram2390_run56.bind (run row17503Orientation.signs 8 0x42966084924386716480429661946084924386716480429661949243)) = box17503_15_gram2390_run64 := by decide +kernel

private def box17503_15_gram2390_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_run64.bind (run row17503Orientation.signs 6 0x429660849243867164804296))).map Grid.toRows)
private def box17503_15_gram2390_run72 : Option (Grid 11) := box17503_15_gram2390_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2390_run72_eq : (box17503_15_gram2390_run64.bind (run row17503Orientation.signs 6 0x429660849243867164804296)) = box17503_15_gram2390_run72 := by decide +kernel

private theorem box17503_15_gram2390_run : box17503_15_gram2388_right.bind (run row17503Orientation.signs 78 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a495a3718387a184a1a9819381a0818031) = box17503_15_gram2390_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a495a3718387a184a1a9819381a0818031 box17503_15_gram2390_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a4 box17503_15_gram2390_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a9416480 box17503_15_gram2390_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a94164805198 box17503_15_gram2390_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150 box17503_15_gram2390_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x42966084924386716480429661946084924386716480429661949243867164804296619460849243867164804296619492438671648042966194924343818671425164803210429661946084 box17503_15_gram2390_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x429660849243867164804296619460849243867164804296619492438671648042966194608492438671648042966194924386716480429661949243 box17503_15_gram2390_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480 box17503_15_gram2390_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x42966084924386716480429661946084924386716480429661949243 box17503_15_gram2390_run64_eq (box17503_15_gram2390_run72_eq)))))))))

private def box17503_15_gram2390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2390_run72 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2390_left : Option (Grid 11) := box17503_15_gram2390_leftRows.map Grid.ofRows
private theorem box17503_15_gram2390_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2390_run72 0 0 1 10 (158120333435148) false = box17503_15_gram2390_left := by decide +kernel

private def box17503_15_gram2390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2390_run72 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2390_right : Option (Grid 11) := box17503_15_gram2390_rightRows.map Grid.ofRows
private theorem box17503_15_gram2390_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2390_run72 0 0 1 10 (158120333435148) true = box17503_15_gram2390_right := by decide +kernel

private def box17503_15_gram2391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_left.bind (run row17503Orientation.signs 8 0xa0855042429692856480824084a154a140a1a081))).map Grid.toRows)
private def box17503_15_gram2391_run0 : Option (Grid 11) := box17503_15_gram2391_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2391_run0_eq : (box17503_15_gram2390_left.bind (run row17503Orientation.signs 8 0xa0855042429692856480824084a154a140a1a081)) = box17503_15_gram2391_run0 := by decide +kernel

private def box17503_15_gram2391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2391_run0.bind (run row17503Orientation.signs 2 0xa0855042))).map Grid.toRows)
private def box17503_15_gram2391_run8 : Option (Grid 11) := box17503_15_gram2391_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2391_run8_eq : (box17503_15_gram2391_run0.bind (run row17503Orientation.signs 2 0xa0855042)) = box17503_15_gram2391_run8 := by decide +kernel

private theorem box17503_15_gram2391_run : box17503_15_gram2390_left.bind (run row17503Orientation.signs 10 0xa0855042429692856480824084a154a140a1a081) = box17503_15_gram2391_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0855042429692856480824084a154a140a1a081 box17503_15_gram2391_run0_eq (box17503_15_gram2391_run8_eq)

def box17503_15_gram2391 : Tree 11 := .close 10 0xa0855042429692856480824084a154a140a1a081
private theorem box17503_15_gram2391_checked : box17503_15_gram2391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2390_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2391_run (by decide +kernel)

private def box17503_15_gram2392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2390_right.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a184a140a1a681a381a081a941a0316480))).map Grid.toRows)
private def box17503_15_gram2392_run0 : Option (Grid 11) := box17503_15_gram2392_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2392_run0_eq : (box17503_15_gram2390_right.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a184a140a1a681a381a081a941a0316480)) = box17503_15_gram2392_run0 := by decide +kernel

private def box17503_15_gram2392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2392_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a1))).map Grid.toRows)
private def box17503_15_gram2392_run8 : Option (Grid 11) := box17503_15_gram2392_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2392_run8_eq : (box17503_15_gram2392_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a1)) = box17503_15_gram2392_run8 := by decide +kernel

private def box17503_15_gram2392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2392_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a8))).map Grid.toRows)
private def box17503_15_gram2392_run16 : Option (Grid 11) := box17503_15_gram2392_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2392_run16_eq : (box17503_15_gram2392_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a8)) = box17503_15_gram2392_run16 := by decide +kernel

private def box17503_15_gram2392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2392_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253))).map Grid.toRows)
private def box17503_15_gram2392_run24 : Option (Grid 11) := box17503_15_gram2392_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2392_run24_eq : (box17503_15_gram2392_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253)) = box17503_15_gram2392_run24 := by decide +kernel

private def box17503_15_gram2392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2392_run24.bind (run row17503Orientation.signs 2 0x842082a9))).map Grid.toRows)
private def box17503_15_gram2392_run32 : Option (Grid 11) := box17503_15_gram2392_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2392_run32_eq : (box17503_15_gram2392_run24.bind (run row17503Orientation.signs 2 0x842082a9)) = box17503_15_gram2392_run32 := by decide +kernel

private theorem box17503_15_gram2392_run : box17503_15_gram2390_right.bind (run row17503Orientation.signs 34 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a184a140a1a681a381a081a941a0316480) = box17503_15_gram2392_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a184a140a1a681a381a081a941a0316480 box17503_15_gram2392_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a1 box17503_15_gram2392_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a8 box17503_15_gram2392_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x842082a942968295a28592a382a3a293a2534253 box17503_15_gram2392_run24_eq (box17503_15_gram2392_run32_eq))))

def box17503_15_gram2392 : Tree 11 := .close 34 0x842082a942968295a28592a382a3a293a253425384919381a251a9416480324095a893a853a891a886a7429691a46084924387a184a140a1a681a381a081a941a0316480
private theorem box17503_15_gram2392_checked : box17503_15_gram2392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2390_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2392_run (by decide +kernel)

def box17503_15_gram2390 : Tree 11 := .split 78 0x4296608492438671648042966194608492438671648042966194924386716480429661946084924386716480429661949243867164804296619492434381867142516480321042966194608454a18491938186719271725164802150519891a46194608475a1a9416480519891a48671a94195a891a46194a941648060528491978191a861a850a886a791a495a3718387a184a1a9819381a0818031 1 10 (158120333435148) box17503_15_gram2391 box17503_15_gram2392
private theorem box17503_15_gram2390_checked : box17503_15_gram2390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2388_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2390_run box17503_15_gram2390_left_eq box17503_15_gram2390_right_eq box17503_15_gram2391_checked box17503_15_gram2392_checked

def box17503_15_gram2388 : Tree 11 := .split 10 0x53a8a371903191a886a7718387a150a140a1a081 1 8 (141423225660397) box17503_15_gram2389 box17503_15_gram2390
private theorem box17503_15_gram2388_checked : box17503_15_gram2388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2387_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2388_run box17503_15_gram2388_left_eq box17503_15_gram2388_right_eq box17503_15_gram2389_checked box17503_15_gram2390_checked

private def box17503_15_gram2393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2387_right.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_15_gram2393_run0 : Option (Grid 11) := box17503_15_gram2393_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2393_run0_eq : (box17503_15_gram2387_right.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_15_gram2393_run0 := by decide +kernel

private theorem box17503_15_gram2393_run : box17503_15_gram2387_right.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_15_gram2393_run0 :=
  box17503_15_gram2393_run0_eq

private def box17503_15_gram2393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2393_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2393_left : Option (Grid 11) := box17503_15_gram2393_leftRows.map Grid.ofRows
private theorem box17503_15_gram2393_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2393_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2393_left := by decide +kernel

private def box17503_15_gram2393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2393_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2393_right : Option (Grid 11) := box17503_15_gram2393_rightRows.map Grid.ofRows
private theorem box17503_15_gram2393_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2393_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2393_right := by decide +kernel

private def box17503_15_gram2394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2393_left.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a851a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram2394_run0 : Option (Grid 11) := box17503_15_gram2394_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2394_run0_eq : (box17503_15_gram2393_left.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a851a850a891a484a1a981a381a0818031)) = box17503_15_gram2394_run0 := by decide +kernel

private def box17503_15_gram2394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_run0.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a8))).map Grid.toRows)
private def box17503_15_gram2394_run8 : Option (Grid 11) := box17503_15_gram2394_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2394_run8_eq : (box17503_15_gram2394_run0.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a8)) = box17503_15_gram2394_run8 := by decide +kernel

private def box17503_15_gram2394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_run8.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0))).map Grid.toRows)
private def box17503_15_gram2394_run16 : Option (Grid 11) := box17503_15_gram2394_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2394_run16_eq : (box17503_15_gram2394_run8.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0)) = box17503_15_gram2394_run16 := by decide +kernel

private def box17503_15_gram2394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_run16.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081))).map Grid.toRows)
private def box17503_15_gram2394_run24 : Option (Grid 11) := box17503_15_gram2394_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2394_run24_eq : (box17503_15_gram2394_run16.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081)) = box17503_15_gram2394_run24 := by decide +kernel

private def box17503_15_gram2394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_run24.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285))).map Grid.toRows)
private def box17503_15_gram2394_run32 : Option (Grid 11) := box17503_15_gram2394_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2394_run32_eq : (box17503_15_gram2394_run24.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285)) = box17503_15_gram2394_run32 := by decide +kernel

private def box17503_15_gram2394_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_run32.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285))).map Grid.toRows)
private def box17503_15_gram2394_run40 : Option (Grid 11) := box17503_15_gram2394_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2394_run40_eq : (box17503_15_gram2394_run32.bind (run row17503Orientation.signs 8 0x32a993a891a4a092905290814081a941849091809285905295a89285)) = box17503_15_gram2394_run40 := by decide +kernel

private def box17503_15_gram2394_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_run40.bind (run row17503Orientation.signs 6 0x32a993a891a4a09290529081))).map Grid.toRows)
private def box17503_15_gram2394_run48 : Option (Grid 11) := box17503_15_gram2394_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2394_run48_eq : (box17503_15_gram2394_run40.bind (run row17503Orientation.signs 6 0x32a993a891a4a09290529081)) = box17503_15_gram2394_run48 := by decide +kernel

private theorem box17503_15_gram2394_run : box17503_15_gram2393_left.bind (run row17503Orientation.signs 54 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a851a850a891a484a1a981a381a0818031) = box17503_15_gram2394_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a851a850a891a484a1a981a381a0818031 box17503_15_gram2394_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a8 box17503_15_gram2394_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0 box17503_15_gram2394_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081 box17503_15_gram2394_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285 box17503_15_gram2394_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x32a993a891a4a092905290814081a941849091809285905295a89285 box17503_15_gram2394_run40_eq (box17503_15_gram2394_run48_eq))))))

private def box17503_15_gram2394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2394_run48 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2394_left : Option (Grid 11) := box17503_15_gram2394_leftRows.map Grid.ofRows
private theorem box17503_15_gram2394_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2394_run48 0 0 1 10 (158120333435148) false = box17503_15_gram2394_left := by decide +kernel

private def box17503_15_gram2394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2394_run48 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2394_right : Option (Grid 11) := box17503_15_gram2394_rightRows.map Grid.ofRows
private theorem box17503_15_gram2394_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2394_run48 0 0 1 10 (158120333435148) true = box17503_15_gram2394_right := by decide +kernel

private def box17503_15_gram2395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_left.bind (run row17503Orientation.signs 8 0x9084409390a2a092905284a192a140a14381a0819081a941849091802130a920))).map Grid.toRows)
private def box17503_15_gram2395_run0 : Option (Grid 11) := box17503_15_gram2395_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2395_run0_eq : (box17503_15_gram2394_left.bind (run row17503Orientation.signs 8 0x9084409390a2a092905284a192a140a14381a0819081a941849091802130a920)) = box17503_15_gram2395_run0 := by decide +kernel

private def box17503_15_gram2395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2395_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092905284a192a140a1))).map Grid.toRows)
private def box17503_15_gram2395_run8 : Option (Grid 11) := box17503_15_gram2395_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2395_run8_eq : (box17503_15_gram2395_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092905284a192a140a1)) = box17503_15_gram2395_run8 := by decide +kernel

private theorem box17503_15_gram2395_run : box17503_15_gram2394_left.bind (run row17503Orientation.signs 16 0x9084409390a2a092905284a192a140a14381a0819081a941849091802130a920) = box17503_15_gram2395_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9084409390a2a092905284a192a140a14381a0819081a941849091802130a920 box17503_15_gram2395_run0_eq (box17503_15_gram2395_run8_eq)

def box17503_15_gram2395 : Tree 11 := .close 16 0x9084409390a2a092905284a192a140a14381a0819081a941849091802130a920
private theorem box17503_15_gram2395_checked : box17503_15_gram2395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2394_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2395_run (by decide +kernel)

private def box17503_15_gram2396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2394_right.bind (run row17503Orientation.signs 3 0x809490a2a941))).map Grid.toRows)
private def box17503_15_gram2396_run0 : Option (Grid 11) := box17503_15_gram2396_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2396_run0_eq : (box17503_15_gram2394_right.bind (run row17503Orientation.signs 3 0x809490a2a941)) = box17503_15_gram2396_run0 := by decide +kernel

private theorem box17503_15_gram2396_run : box17503_15_gram2394_right.bind (run row17503Orientation.signs 3 0x809490a2a941) = box17503_15_gram2396_run0 :=
  box17503_15_gram2396_run0_eq

def box17503_15_gram2396 : Tree 11 := .close 3 0x809490a2a941
private theorem box17503_15_gram2396_checked : box17503_15_gram2396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2394_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2396_run (by decide +kernel)

def box17503_15_gram2394 : Tree 11 := .split 54 0x32a993a891a4a092905290814081a941849091809285905295a89285a94195a891a4a941918091a490529285908195a8a94393819180321090529081a285928591a482a021a095a8a28582a0a943954354a1938143814081a25153a851a850a891a484a1a981a381a0818031 1 10 (158120333435148) box17503_15_gram2395 box17503_15_gram2396
private theorem box17503_15_gram2394_checked : box17503_15_gram2394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2393_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2394_run box17503_15_gram2394_left_eq box17503_15_gram2394_right_eq box17503_15_gram2395_checked box17503_15_gram2396_checked

private def box17503_15_gram2397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2393_right.bind (run row17503Orientation.signs 8 0x9543605254a193814381215053a891a851a850a886a787a184a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2397_run0 : Option (Grid 11) := box17503_15_gram2397_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2397_run0_eq : (box17503_15_gram2393_right.bind (run row17503Orientation.signs 8 0x9543605254a193814381215053a891a851a850a886a787a184a1a381a0818031)) = box17503_15_gram2397_run0 := by decide +kernel

private def box17503_15_gram2397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2397_run0.bind (run row17503Orientation.signs 8 0x9543605254a193814381215053a891a8))).map Grid.toRows)
private def box17503_15_gram2397_run8 : Option (Grid 11) := box17503_15_gram2397_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2397_run8_eq : (box17503_15_gram2397_run0.bind (run row17503Orientation.signs 8 0x9543605254a193814381215053a891a8)) = box17503_15_gram2397_run8 := by decide +kernel

private theorem box17503_15_gram2397_run : box17503_15_gram2393_right.bind (run row17503Orientation.signs 16 0x9543605254a193814381215053a891a851a850a886a787a184a1a381a0818031) = box17503_15_gram2397_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9543605254a193814381215053a891a851a850a886a787a184a1a381a0818031 box17503_15_gram2397_run0_eq (box17503_15_gram2397_run8_eq)

private def box17503_15_gram2397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2397_run8 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2397_left : Option (Grid 11) := box17503_15_gram2397_leftRows.map Grid.ofRows
private theorem box17503_15_gram2397_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2397_run8 0 0 1 10 (158120333435148) false = box17503_15_gram2397_left := by decide +kernel

private def box17503_15_gram2397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2397_run8 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2397_right : Option (Grid 11) := box17503_15_gram2397_rightRows.map Grid.ofRows
private theorem box17503_15_gram2397_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2397_run8 0 0 1 10 (158120333435148) true = box17503_15_gram2397_right := by decide +kernel

private def box17503_15_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2397_left.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a850a891a4a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2398_run0 : Option (Grid 11) := box17503_15_gram2398_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2398_run0_eq : (box17503_15_gram2397_left.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a850a891a4a94384a140a1a381a081a251)) = box17503_15_gram2398_run0 := by decide +kernel

private def box17503_15_gram2398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2398_run0.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a8))).map Grid.toRows)
private def box17503_15_gram2398_run8 : Option (Grid 11) := box17503_15_gram2398_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2398_run8_eq : (box17503_15_gram2398_run0.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a8)) = box17503_15_gram2398_run8 := by decide +kernel

private def box17503_15_gram2398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2398_run8.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943))).map Grid.toRows)
private def box17503_15_gram2398_run16 : Option (Grid 11) := box17503_15_gram2398_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2398_run16_eq : (box17503_15_gram2398_run8.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943)) = box17503_15_gram2398_run16 := by decide +kernel

private def box17503_15_gram2398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2398_run16.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081))).map Grid.toRows)
private def box17503_15_gram2398_run24 : Option (Grid 11) := box17503_15_gram2398_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2398_run24_eq : (box17503_15_gram2398_run16.bind (run row17503Orientation.signs 8 0x321021a43254a2934293a25393819180324042969052504292a19081)) = box17503_15_gram2398_run24 := by decide +kernel

private def box17503_15_gram2398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2398_run24.bind (run row17503Orientation.signs 6 0x321021a43254a2934293a253))).map Grid.toRows)
private def box17503_15_gram2398_run32 : Option (Grid 11) := box17503_15_gram2398_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2398_run32_eq : (box17503_15_gram2398_run24.bind (run row17503Orientation.signs 6 0x321021a43254a2934293a253)) = box17503_15_gram2398_run32 := by decide +kernel

private theorem box17503_15_gram2398_run : box17503_15_gram2397_left.bind (run row17503Orientation.signs 38 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a850a891a4a94384a140a1a381a081a251) = box17503_15_gram2398_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a850a891a4a94384a140a1a381a081a251 box17503_15_gram2398_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a8 box17503_15_gram2398_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943 box17503_15_gram2398_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a43254a2934293a25393819180324042969052504292a19081 box17503_15_gram2398_run24_eq (box17503_15_gram2398_run32_eq))))

def box17503_15_gram2398 : Tree 11 := .close 38 0x321021a43254a2934293a25393819180324042969052504292a19081425121a0648095a84296a2859285a943605254a1438182a0648064a995a851a850a891a4a94384a140a1a381a081a251
private theorem box17503_15_gram2398_checked : box17503_15_gram2398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2397_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2398_run (by decide +kernel)

private def box17503_15_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2397_right.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a791a454a3a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2399_run0 : Option (Grid 11) := box17503_15_gram2399_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2399_run0_eq : (box17503_15_gram2397_right.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a791a454a3a94387a184a140a1a381a081)) = box17503_15_gram2399_run0 := by decide +kernel

private def box17503_15_gram2399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2399_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a7))).map Grid.toRows)
private def box17503_15_gram2399_run8 : Option (Grid 11) := box17503_15_gram2399_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2399_run8_eq : (box17503_15_gram2399_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a7)) = box17503_15_gram2399_run8 := by decide +kernel

private def box17503_15_gram2399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2399_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a251))).map Grid.toRows)
private def box17503_15_gram2399_run16 : Option (Grid 11) := box17503_15_gram2399_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2399_run16_eq : (box17503_15_gram2399_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a251)) = box17503_15_gram2399_run16 := by decide +kernel

private def box17503_15_gram2399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2399_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a9433240))).map Grid.toRows)
private def box17503_15_gram2399_run24 : Option (Grid 11) := box17503_15_gram2399_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2399_run24_eq : (box17503_15_gram2399_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a285928582a3a2534253a9433240)) = box17503_15_gram2399_run24 := by decide +kernel

private def box17503_15_gram2399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2399_run24.bind (run row17503Orientation.signs 3 0x842082a94296))).map Grid.toRows)
private def box17503_15_gram2399_run32 : Option (Grid 11) := box17503_15_gram2399_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2399_run32_eq : (box17503_15_gram2399_run24.bind (run row17503Orientation.signs 3 0x842082a94296)) = box17503_15_gram2399_run32 := by decide +kernel

private theorem box17503_15_gram2399_run : box17503_15_gram2397_right.bind (run row17503Orientation.signs 35 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a791a454a3a94387a184a140a1a381a081) = box17503_15_gram2399_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a791a454a3a94387a184a140a1a381a081 box17503_15_gram2399_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a7 box17503_15_gram2399_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a251 box17503_15_gram2399_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x842082a942968295a285928582a3a2534253a9433240 box17503_15_gram2399_run24_eq (box17503_15_gram2399_run32_eq))))

def box17503_15_gram2399 : Tree 11 := .close 35 0x842082a942968295a285928582a3a2534253a943324095a893a84296a94392a193814381a25142516480215053a891a851a850a886a791a454a3a94387a184a140a1a381a081
private theorem box17503_15_gram2399_checked : box17503_15_gram2399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2397_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2399_run (by decide +kernel)

def box17503_15_gram2397 : Tree 11 := .split 16 0x9543605254a193814381215053a891a851a850a886a787a184a1a381a0818031 1 10 (158120333435148) box17503_15_gram2398 box17503_15_gram2399
private theorem box17503_15_gram2397_checked : box17503_15_gram2397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2393_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2397_run box17503_15_gram2397_left_eq box17503_15_gram2397_right_eq box17503_15_gram2398_checked box17503_15_gram2399_checked

def box17503_15_gram2393 : Tree 11 := .split 2 0x903191a8 1 8 (141423225660397) box17503_15_gram2394 box17503_15_gram2397
private theorem box17503_15_gram2393_checked : box17503_15_gram2393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2387_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2393_run box17503_15_gram2393_left_eq box17503_15_gram2393_right_eq box17503_15_gram2394_checked box17503_15_gram2397_checked

def box17503_15_gram2387 : Tree 11 := .split 5 0x938191a451a4a981a031 8 10 (-90587810997658) box17503_15_gram2388 box17503_15_gram2393
private theorem box17503_15_gram2387_checked : box17503_15_gram2387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2386_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2387_run box17503_15_gram2387_left_eq box17503_15_gram2387_right_eq box17503_15_gram2388_checked box17503_15_gram2393_checked

private def box17503_15_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2386_right.bind (run row17503Orientation.signs 8 0x53a8504354a193814381a371903153a891a851a891a451a4718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_15_gram2400_run0 : Option (Grid 11) := box17503_15_gram2400_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2400_run0_eq : (box17503_15_gram2386_right.bind (run row17503Orientation.signs 8 0x53a8504354a193814381a371903153a891a851a891a451a4718387a184a140a1a981a081a371a031)) = box17503_15_gram2400_run0 := by decide +kernel

private def box17503_15_gram2400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2400_run0.bind (run row17503Orientation.signs 8 0x53a8504354a193814381a371903153a891a851a891a451a4))).map Grid.toRows)
private def box17503_15_gram2400_run8 : Option (Grid 11) := box17503_15_gram2400_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2400_run8_eq : (box17503_15_gram2400_run0.bind (run row17503Orientation.signs 8 0x53a8504354a193814381a371903153a891a851a891a451a4)) = box17503_15_gram2400_run8 := by decide +kernel

private def box17503_15_gram2400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2400_run8.bind (run row17503Orientation.signs 4 0x53a8504354a19381))).map Grid.toRows)
private def box17503_15_gram2400_run16 : Option (Grid 11) := box17503_15_gram2400_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2400_run16_eq : (box17503_15_gram2400_run8.bind (run row17503Orientation.signs 4 0x53a8504354a19381)) = box17503_15_gram2400_run16 := by decide +kernel

private theorem box17503_15_gram2400_run : box17503_15_gram2386_right.bind (run row17503Orientation.signs 20 0x53a8504354a193814381a371903153a891a851a891a451a4718387a184a140a1a981a081a371a031) = box17503_15_gram2400_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x53a8504354a193814381a371903153a891a851a891a451a4718387a184a140a1a981a081a371a031 box17503_15_gram2400_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x53a8504354a193814381a371903153a891a851a891a451a4 box17503_15_gram2400_run8_eq (box17503_15_gram2400_run16_eq))

private def box17503_15_gram2400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2400_run16 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram2400_left : Option (Grid 11) := box17503_15_gram2400_leftRows.map Grid.ofRows
private theorem box17503_15_gram2400_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2400_run16 0 0 8 10 (-90587810997658) false = box17503_15_gram2400_left := by decide +kernel

private def box17503_15_gram2400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2400_run16 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram2400_right : Option (Grid 11) := box17503_15_gram2400_rightRows.map Grid.ofRows
private theorem box17503_15_gram2400_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2400_run16 0 0 8 10 (-90587810997658) true = box17503_15_gram2400_right := by decide +kernel

private def box17503_15_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2400_left.bind (run row17503Orientation.signs 8 0x95a891a46194a941648086a791a4605275a1a94191a851a850a891a495a387a184a1a981a081))).map Grid.toRows)
private def box17503_15_gram2401_run0 : Option (Grid 11) := box17503_15_gram2401_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2401_run0_eq : (box17503_15_gram2400_left.bind (run row17503Orientation.signs 8 0x95a891a46194a941648086a791a4605275a1a94191a851a850a891a495a387a184a1a981a081)) = box17503_15_gram2401_run0 := by decide +kernel

private def box17503_15_gram2401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2401_run0.bind (run row17503Orientation.signs 8 0x95a891a46194a941648086a791a4605275a1a94191a8))).map Grid.toRows)
private def box17503_15_gram2401_run8 : Option (Grid 11) := box17503_15_gram2401_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2401_run8_eq : (box17503_15_gram2401_run0.bind (run row17503Orientation.signs 8 0x95a891a46194a941648086a791a4605275a1a94191a8)) = box17503_15_gram2401_run8 := by decide +kernel

private def box17503_15_gram2401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2401_run8.bind (run row17503Orientation.signs 3 0x95a891a46194))).map Grid.toRows)
private def box17503_15_gram2401_run16 : Option (Grid 11) := box17503_15_gram2401_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2401_run16_eq : (box17503_15_gram2401_run8.bind (run row17503Orientation.signs 3 0x95a891a46194)) = box17503_15_gram2401_run16 := by decide +kernel

private theorem box17503_15_gram2401_run : box17503_15_gram2400_left.bind (run row17503Orientation.signs 19 0x95a891a46194a941648086a791a4605275a1a94191a851a850a891a495a387a184a1a981a081) = box17503_15_gram2401_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x95a891a46194a941648086a791a4605275a1a94191a851a850a891a495a387a184a1a981a081 box17503_15_gram2401_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x95a891a46194a941648086a791a4605275a1a94191a8 box17503_15_gram2401_run8_eq (box17503_15_gram2401_run16_eq))

private def box17503_15_gram2401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2401_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2401_left : Option (Grid 11) := box17503_15_gram2401_leftRows.map Grid.ofRows
private theorem box17503_15_gram2401_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2401_run16 0 0 1 8 (141423225660397) false = box17503_15_gram2401_left := by decide +kernel

private def box17503_15_gram2401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2401_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2401_right : Option (Grid 11) := box17503_15_gram2401_rightRows.map Grid.ofRows
private theorem box17503_15_gram2401_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2401_run16 0 0 1 8 (141423225660397) true = box17503_15_gram2401_right := by decide +kernel

private def box17503_15_gram2402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2401_left.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a184919781a3819381a081908186718031))).map Grid.toRows)
private def box17503_15_gram2402_run0 : Option (Grid 11) := box17503_15_gram2402_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2402_run0_eq : (box17503_15_gram2401_left.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a184919781a3819381a081908186718031)) = box17503_15_gram2402_run0 := by decide +kernel

private def box17503_15_gram2402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2402_run0.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a1))).map Grid.toRows)
private def box17503_15_gram2402_run8 : Option (Grid 11) := box17503_15_gram2402_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2402_run8_eq : (box17503_15_gram2402_run0.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a1)) = box17503_15_gram2402_run8 := by decide +kernel

private def box17503_15_gram2402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2402_run8.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a37192717251425164802150))).map Grid.toRows)
private def box17503_15_gram2402_run16 : Option (Grid 11) := box17503_15_gram2402_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2402_run16_eq : (box17503_15_gram2402_run8.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a37192717251425164802150)) = box17503_15_gram2402_run16 := by decide +kernel

private def box17503_15_gram2402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2402_run16.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a94390626052))).map Grid.toRows)
private def box17503_15_gram2402_run24 : Option (Grid 11) := box17503_15_gram2402_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2402_run24_eq : (box17503_15_gram2402_run16.bind (run row17503Orientation.signs 8 0x905250429081927197617261918061802150613051985098429691a4609454a3a94390626052)) = box17503_15_gram2402_run24 := by decide +kernel

private def box17503_15_gram2402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2402_run24.bind (run row17503Orientation.signs 8 0x90525042908192719761726191806180215061305198))).map Grid.toRows)
private def box17503_15_gram2402_run32 : Option (Grid 11) := box17503_15_gram2402_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2402_run32_eq : (box17503_15_gram2402_run24.bind (run row17503Orientation.signs 8 0x90525042908192719761726191806180215061305198)) = box17503_15_gram2402_run32 := by decide +kernel

private def box17503_15_gram2402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2402_run32.bind (run row17503Orientation.signs 3 0x905250429081))).map Grid.toRows)
private def box17503_15_gram2402_run40 : Option (Grid 11) := box17503_15_gram2402_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2402_run40_eq : (box17503_15_gram2402_run32.bind (run row17503Orientation.signs 3 0x905250429081)) = box17503_15_gram2402_run40 := by decide +kernel

private theorem box17503_15_gram2402_run : box17503_15_gram2401_left.bind (run row17503Orientation.signs 43 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a184919781a3819381a081908186718031) = box17503_15_gram2402_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a184919781a3819381a081908186718031 box17503_15_gram2402_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a1 box17503_15_gram2402_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a37192717251425164802150 box17503_15_gram2402_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905250429081927197617261918061802150613051985098429691a4609454a3a94390626052 box17503_15_gram2402_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90525042908192719761726191806180215061305198 box17503_15_gram2402_run32_eq (box17503_15_gram2402_run40_eq)))))

def box17503_15_gram2402 : Tree 11 := .close 43 0x905250429081927197617261918061802150613051985098429691a4609454a3a9439062605243818671a3719271725142516480215093a853a850a851986084718384a140a184919781a3819381a081908186718031
private theorem box17503_15_gram2402_checked : box17503_15_gram2402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2401_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2402_run (by decide +kernel)

private def box17503_15_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2401_right.bind (run row17503Orientation.signs 8 0x90626052908160819271726172512150652097a875a891a861a850a8519886a7608487a1a0818031))).map Grid.toRows)
private def box17503_15_gram2403_run0 : Option (Grid 11) := box17503_15_gram2403_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2403_run0_eq : (box17503_15_gram2401_right.bind (run row17503Orientation.signs 8 0x90626052908160819271726172512150652097a875a891a861a850a8519886a7608487a1a0818031)) = box17503_15_gram2403_run0 := by decide +kernel

private def box17503_15_gram2403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2403_run0.bind (run row17503Orientation.signs 8 0x90626052908160819271726172512150652097a875a891a8))).map Grid.toRows)
private def box17503_15_gram2403_run8 : Option (Grid 11) := box17503_15_gram2403_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2403_run8_eq : (box17503_15_gram2403_run0.bind (run row17503Orientation.signs 8 0x90626052908160819271726172512150652097a875a891a8)) = box17503_15_gram2403_run8 := by decide +kernel

private def box17503_15_gram2403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2403_run8.bind (run row17503Orientation.signs 4 0x9062605290816081))).map Grid.toRows)
private def box17503_15_gram2403_run16 : Option (Grid 11) := box17503_15_gram2403_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2403_run16_eq : (box17503_15_gram2403_run8.bind (run row17503Orientation.signs 4 0x9062605290816081)) = box17503_15_gram2403_run16 := by decide +kernel

private theorem box17503_15_gram2403_run : box17503_15_gram2401_right.bind (run row17503Orientation.signs 20 0x90626052908160819271726172512150652097a875a891a861a850a8519886a7608487a1a0818031) = box17503_15_gram2403_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90626052908160819271726172512150652097a875a891a861a850a8519886a7608487a1a0818031 box17503_15_gram2403_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90626052908160819271726172512150652097a875a891a8 box17503_15_gram2403_run8_eq (box17503_15_gram2403_run16_eq))

def box17503_15_gram2403 : Tree 11 := .close 20 0x90626052908160819271726172512150652097a875a891a861a850a8519886a7608487a1a0818031
private theorem box17503_15_gram2403_checked : box17503_15_gram2403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2401_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2403_run (by decide +kernel)

def box17503_15_gram2401 : Tree 11 := .split 19 0x95a891a46194a941648086a791a4605275a1a94191a851a850a891a495a387a184a1a981a081 1 8 (141423225660397) box17503_15_gram2402 box17503_15_gram2403
private theorem box17503_15_gram2401_checked : box17503_15_gram2401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2400_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2401_run box17503_15_gram2401_left_eq box17503_15_gram2401_right_eq box17503_15_gram2402_checked box17503_15_gram2403_checked

private def box17503_15_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2400_right.bind (run row17503Orientation.signs 4 0x605291a850a886a7))).map Grid.toRows)
private def box17503_15_gram2404_run0 : Option (Grid 11) := box17503_15_gram2404_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2404_run0_eq : (box17503_15_gram2400_right.bind (run row17503Orientation.signs 4 0x605291a850a886a7)) = box17503_15_gram2404_run0 := by decide +kernel

private theorem box17503_15_gram2404_run : box17503_15_gram2400_right.bind (run row17503Orientation.signs 4 0x605291a850a886a7) = box17503_15_gram2404_run0 :=
  box17503_15_gram2404_run0_eq

private def box17503_15_gram2404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2404_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2404_left : Option (Grid 11) := box17503_15_gram2404_leftRows.map Grid.ofRows
private theorem box17503_15_gram2404_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2404_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2404_left := by decide +kernel

private def box17503_15_gram2404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2404_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2404_right : Option (Grid 11) := box17503_15_gram2404_rightRows.map Grid.ofRows
private theorem box17503_15_gram2404_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2404_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2404_right := by decide +kernel

private def box17503_15_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2404_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a891a495a3a94384a193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2405_run0 : Option (Grid 11) := box17503_15_gram2405_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run0_eq : (box17503_15_gram2404_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a891a495a3a94384a193814381a0818031)) = box17503_15_gram2405_run0 := by decide +kernel

private def box17503_15_gram2405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2405_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a8))).map Grid.toRows)
private def box17503_15_gram2405_run8 : Option (Grid 11) := box17503_15_gram2405_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run8_eq : (box17503_15_gram2405_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a8)) = box17503_15_gram2405_run8 := by decide +kernel

private def box17503_15_gram2405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2405_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052))).map Grid.toRows)
private def box17503_15_gram2405_run16 : Option (Grid 11) := box17503_15_gram2405_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run16_eq : (box17503_15_gram2405_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052)) = box17503_15_gram2405_run16 := by decide +kernel

private def box17503_15_gram2405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2405_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943))).map Grid.toRows)
private def box17503_15_gram2405_run24 : Option (Grid 11) := box17503_15_gram2405_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run24_eq : (box17503_15_gram2405_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943)) = box17503_15_gram2405_run24 := by decide +kernel

private def box17503_15_gram2405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2405_run24.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a4))).map Grid.toRows)
private def box17503_15_gram2405_run32 : Option (Grid 11) := box17503_15_gram2405_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run32_eq : (box17503_15_gram2405_run24.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a4)) = box17503_15_gram2405_run32 := by decide +kernel

private def box17503_15_gram2405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2405_run32.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062))).map Grid.toRows)
private def box17503_15_gram2405_run40 : Option (Grid 11) := box17503_15_gram2405_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run40_eq : (box17503_15_gram2405_run32.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062)) = box17503_15_gram2405_run40 := by decide +kernel

private def box17503_15_gram2405_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2405_run40.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a9439243))).map Grid.toRows)
private def box17503_15_gram2405_run48 : Option (Grid 11) := box17503_15_gram2405_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run48_eq : (box17503_15_gram2405_run40.bind (run row17503Orientation.signs 8 0x312032a9a28521a4a2934293a2534253a9439243)) = box17503_15_gram2405_run48 := by decide +kernel

private def box17503_15_gram2405_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2405_run48.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_15_gram2405_run56 : Option (Grid 11) := box17503_15_gram2405_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2405_run56_eq : (box17503_15_gram2405_run48.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_15_gram2405_run56 := by decide +kernel

private theorem box17503_15_gram2405_run : box17503_15_gram2404_left.bind (run row17503Orientation.signs 58 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a891a495a3a94384a193814381a0818031) = box17503_15_gram2405_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a891a495a3a94384a193814381a0818031 box17503_15_gram2405_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a8 box17503_15_gram2405_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052 box17503_15_gram2405_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943 box17503_15_gram2405_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a4 box17503_15_gram2405_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062 box17503_15_gram2405_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a9a28521a4a2934293a2534253a9439243 box17503_15_gram2405_run48_eq (box17503_15_gram2405_run56_eq)))))))

def box17503_15_gram2405 : Tree 11 := .close 58 0x312032a9a28521a4a2934293a2534253a943924393819180824032404296425392439062324093a84296908192716480928591a46084a9439781867195a893a86194a943425182a0648093a891a454a3a9436052938143814081a251215051a890a850a891a495a3a94384a193814381a0818031
private theorem box17503_15_gram2405_checked : box17503_15_gram2405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2404_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2405_run (by decide +kernel)

private def box17503_15_gram2406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2404_right.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2406_run0 : Option (Grid 11) := box17503_15_gram2406_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2406_run0_eq : (box17503_15_gram2404_right.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a184a140a19781a38193814381a0818031)) = box17503_15_gram2406_run0 := by decide +kernel

private def box17503_15_gram2406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2406_run0.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a1))).map Grid.toRows)
private def box17503_15_gram2406_run8 : Option (Grid 11) := box17503_15_gram2406_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2406_run8_eq : (box17503_15_gram2406_run0.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a1)) = box17503_15_gram2406_run8 := by decide +kernel

private def box17503_15_gram2406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2406_run8.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a7))).map Grid.toRows)
private def box17503_15_gram2406_run16 : Option (Grid 11) := box17503_15_gram2406_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2406_run16_eq : (box17503_15_gram2406_run8.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a7)) = box17503_15_gram2406_run16 := by decide +kernel

private def box17503_15_gram2406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2406_run16.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a941))).map Grid.toRows)
private def box17503_15_gram2406_run24 : Option (Grid 11) := box17503_15_gram2406_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2406_run24_eq : (box17503_15_gram2406_run16.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a941)) = box17503_15_gram2406_run24 := by decide +kernel

private def box17503_15_gram2406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2406_run24.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a84296))).map Grid.toRows)
private def box17503_15_gram2406_run32 : Option (Grid 11) := box17503_15_gram2406_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2406_run32_eq : (box17503_15_gram2406_run24.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a25390624381908164803240321095a84296)) = box17503_15_gram2406_run32 := by decide +kernel

private def box17503_15_gram2406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2406_run32.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a253))).map Grid.toRows)
private def box17503_15_gram2406_run40 : Option (Grid 11) := box17503_15_gram2406_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2406_run40_eq : (box17503_15_gram2406_run32.bind (run row17503Orientation.signs 8 0x905250429532938191803240429692a3a253)) = box17503_15_gram2406_run40 := by decide +kernel

private def box17503_15_gram2406_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2406_run40.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram2406_run48 : Option (Grid 11) := box17503_15_gram2406_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2406_run48_eq : (box17503_15_gram2406_run40.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram2406_run48 := by decide +kernel

private theorem box17503_15_gram2406_run : box17503_15_gram2404_right.bind (run row17503Orientation.signs 49 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a184a140a19781a38193814381a0818031) = box17503_15_gram2406_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a184a140a19781a38193814381a0818031 box17503_15_gram2406_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a1 box17503_15_gram2406_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a7 box17503_15_gram2406_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a941 box17503_15_gram2406_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x905250429532938191803240429692a3a25390624381908164803240321095a84296 box17503_15_gram2406_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x905250429532938191803240429692a3a253 box17503_15_gram2406_run40_eq (box17503_15_gram2406_run48_eq))))))

def box17503_15_gram2406 : Tree 11 := .close 49 0x905250429532938191803240429692a3a25390624381908164803240321095a8429691a4608460529271a25172514251a9416480215075a853a891a851a850a886a791a451a495a384a354a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_15_gram2406_checked : box17503_15_gram2406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2404_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2406_run (by decide +kernel)

def box17503_15_gram2404 : Tree 11 := .split 4 0x605291a850a886a7 1 8 (141423225660397) box17503_15_gram2405 box17503_15_gram2406
private theorem box17503_15_gram2404_checked : box17503_15_gram2404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2400_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2404_run box17503_15_gram2404_left_eq box17503_15_gram2404_right_eq box17503_15_gram2405_checked box17503_15_gram2406_checked

def box17503_15_gram2400 : Tree 11 := .split 20 0x53a8504354a193814381a371903153a891a851a891a451a4718387a184a140a1a981a081a371a031 8 10 (-90587810997658) box17503_15_gram2401 box17503_15_gram2404
private theorem box17503_15_gram2400_checked : box17503_15_gram2400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2386_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2400_run box17503_15_gram2400_left_eq box17503_15_gram2400_right_eq box17503_15_gram2401_checked box17503_15_gram2404_checked

def box17503_15_gram2386 : Tree 11 := .split 2 0x93818031 1 10 (164259653656738) box17503_15_gram2387 box17503_15_gram2400
theorem box17503_15_gram2386_checked : box17503_15_gram2386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2370_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2386_run box17503_15_gram2386_left_eq box17503_15_gram2386_right_eq box17503_15_gram2387_checked box17503_15_gram2400_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
