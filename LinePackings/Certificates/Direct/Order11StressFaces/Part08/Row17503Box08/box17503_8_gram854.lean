module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram810_right.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a031))).map Grid.toRows)
private def box17503_8_gram854_run0 : Option (Grid 11) := box17503_8_gram854_run0Rows.map Grid.ofRows
private theorem box17503_8_gram854_run0_eq : (box17503_8_gram810_right.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a031)) = box17503_8_gram854_run0 := by decide +kernel

private theorem box17503_8_gram854_run : box17503_8_gram810_right.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a031) = box17503_8_gram854_run0 :=
  box17503_8_gram854_run0_eq

private def box17503_8_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram854_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram854_left : Option (Grid 11) := box17503_8_gram854_leftRows.map Grid.ofRows
private theorem box17503_8_gram854_left_eq : splitChild? row17503Orientation.signs box17503_8_gram854_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram854_left := by decide +kernel

private def box17503_8_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram854_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram854_right : Option (Grid 11) := box17503_8_gram854_rightRows.map Grid.ofRows
private theorem box17503_8_gram854_right_eq : splitChild? row17503Orientation.signs box17503_8_gram854_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram854_right := by decide +kernel

private def box17503_8_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram854_left.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a28591a451a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_8_gram855_run0 : Option (Grid 11) := box17503_8_gram855_run0Rows.map Grid.ofRows
private theorem box17503_8_gram855_run0_eq : (box17503_8_gram854_left.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a28591a451a4718387a184a140a1a981a081)) = box17503_8_gram855_run0 := by decide +kernel

private def box17503_8_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run0.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a285))).map Grid.toRows)
private def box17503_8_gram855_run8 : Option (Grid 11) := box17503_8_gram855_run8Rows.map Grid.ofRows
private theorem box17503_8_gram855_run8_eq : (box17503_8_gram855_run0.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a285)) = box17503_8_gram855_run8 := by decide +kernel

private def box17503_8_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run8.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381))).map Grid.toRows)
private def box17503_8_gram855_run16 : Option (Grid 11) := box17503_8_gram855_run16Rows.map Grid.ofRows
private theorem box17503_8_gram855_run16_eq : (box17503_8_gram855_run8.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381)) = box17503_8_gram855_run16 := by decide +kernel

private def box17503_8_gram855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run16.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a8))).map Grid.toRows)
private def box17503_8_gram855_run24 : Option (Grid 11) := box17503_8_gram855_run24Rows.map Grid.ofRows
private theorem box17503_8_gram855_run24_eq : (box17503_8_gram855_run16.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a8)) = box17503_8_gram855_run24 := by decide +kernel

private def box17503_8_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run24.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381))).map Grid.toRows)
private def box17503_8_gram855_run32 : Option (Grid 11) := box17503_8_gram855_run32Rows.map Grid.ofRows
private theorem box17503_8_gram855_run32_eq : (box17503_8_gram855_run24.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381)) = box17503_8_gram855_run32 := by decide +kernel

private def box17503_8_gram855_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run32.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4))).map Grid.toRows)
private def box17503_8_gram855_run40 : Option (Grid 11) := box17503_8_gram855_run40Rows.map Grid.ofRows
private theorem box17503_8_gram855_run40_eq : (box17503_8_gram855_run32.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4)) = box17503_8_gram855_run40 := by decide +kernel

private def box17503_8_gram855_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run40.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a3718350439781))).map Grid.toRows)
private def box17503_8_gram855_run48 : Option (Grid 11) := box17503_8_gram855_run48Rows.map Grid.ofRows
private theorem box17503_8_gram855_run48_eq : (box17503_8_gram855_run40.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a3718350439781)) = box17503_8_gram855_run48 := by decide +kernel

private def box17503_8_gram855_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run48.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a851984296))).map Grid.toRows)
private def box17503_8_gram855_run56 : Option (Grid 11) := box17503_8_gram855_run56Rows.map Grid.ofRows
private theorem box17503_8_gram855_run56_eq : (box17503_8_gram855_run48.bind (run row17503Orientation.signs 8 0x90626052504260818671657192717251903181a961a975a893a851984296)) = box17503_8_gram855_run56 := by decide +kernel

private def box17503_8_gram855_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram855_run56.bind (run row17503Orientation.signs 7 0x9062605250426081867165719271))).map Grid.toRows)
private def box17503_8_gram855_run64 : Option (Grid 11) := box17503_8_gram855_run64Rows.map Grid.ofRows
private theorem box17503_8_gram855_run64_eq : (box17503_8_gram855_run56.bind (run row17503Orientation.signs 7 0x9062605250426081867165719271)) = box17503_8_gram855_run64 := by decide +kernel

private theorem box17503_8_gram855_run : box17503_8_gram854_left.bind (run row17503Orientation.signs 71 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a28591a451a4718387a184a140a1a981a081) = box17503_8_gram855_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a28591a451a4718387a184a140a1a981a081 box17503_8_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a285 box17503_8_gram855_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381 box17503_8_gram855_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a8 box17503_8_gram855_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381 box17503_8_gram855_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4 box17503_8_gram855_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a3718350439781 box17503_8_gram855_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x90626052504260818671657192717251903181a961a975a893a851984296 box17503_8_gram855_run56_eq (box17503_8_gram855_run64_eq))))))))

def box17503_8_gram855 : Tree 11 := .close 71 0x90626052504260818671657192717251903181a961a975a893a8519842966194608495a354a392a371835043978193818671a371a941648081a991a451a4619454a3718384a140a1849143919381a08186714251a941803181a961a993a853a8519891a451a4619454a354a14381a371a941648053a891a8519886a7a28591a451a4718387a184a140a1a981a081
private theorem box17503_8_gram855_checked : box17503_8_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram854_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram855_run (by decide +kernel)

private def box17503_8_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram854_right.bind (run row17503Orientation.signs 8 0x903191a451a49381a94153a891a851a8))).map Grid.toRows)
private def box17503_8_gram856_run0 : Option (Grid 11) := box17503_8_gram856_run0Rows.map Grid.ofRows
private theorem box17503_8_gram856_run0_eq : (box17503_8_gram854_right.bind (run row17503Orientation.signs 8 0x903191a451a49381a94153a891a851a8)) = box17503_8_gram856_run0 := by decide +kernel

private theorem box17503_8_gram856_run : box17503_8_gram854_right.bind (run row17503Orientation.signs 8 0x903191a451a49381a94153a891a851a8) = box17503_8_gram856_run0 :=
  box17503_8_gram856_run0_eq

private def box17503_8_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram856_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram856_left : Option (Grid 11) := box17503_8_gram856_leftRows.map Grid.ofRows
private theorem box17503_8_gram856_left_eq : splitChild? row17503Orientation.signs box17503_8_gram856_run0 0 0 1 8 (124662301298082) false = box17503_8_gram856_left := by decide +kernel

private def box17503_8_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram856_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram856_right : Option (Grid 11) := box17503_8_gram856_rightRows.map Grid.ofRows
private theorem box17503_8_gram856_right_eq : splitChild? row17503Orientation.signs box17503_8_gram856_run0 0 0 1 8 (124662301298082) true = box17503_8_gram856_right := by decide +kernel

private def box17503_8_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram856_left.bind (run row17503Orientation.signs 7 0x91a4a98191a45083a981a0818031))).map Grid.toRows)
private def box17503_8_gram857_run0 : Option (Grid 11) := box17503_8_gram857_run0Rows.map Grid.ofRows
private theorem box17503_8_gram857_run0_eq : (box17503_8_gram856_left.bind (run row17503Orientation.signs 7 0x91a4a98191a45083a981a0818031)) = box17503_8_gram857_run0 := by decide +kernel

private theorem box17503_8_gram857_run : box17503_8_gram856_left.bind (run row17503Orientation.signs 7 0x91a4a98191a45083a981a0818031) = box17503_8_gram857_run0 :=
  box17503_8_gram857_run0_eq

private def box17503_8_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram857_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram857_left : Option (Grid 11) := box17503_8_gram857_leftRows.map Grid.ofRows
private theorem box17503_8_gram857_left_eq : splitChild? row17503Orientation.signs box17503_8_gram857_run0 0 0 1 10 (185463671228634) false = box17503_8_gram857_left := by decide +kernel

private def box17503_8_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram857_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram857_right : Option (Grid 11) := box17503_8_gram857_rightRows.map Grid.ofRows
private theorem box17503_8_gram857_right_eq : splitChild? row17503Orientation.signs box17503_8_gram857_run0 0 0 1 10 (185463671228634) true = box17503_8_gram857_right := by decide +kernel

private def box17503_8_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram857_left.bind (run row17503Orientation.signs 6 0x6052938150a884a140a1a031))).map Grid.toRows)
private def box17503_8_gram858_run0 : Option (Grid 11) := box17503_8_gram858_run0Rows.map Grid.ofRows
private theorem box17503_8_gram858_run0_eq : (box17503_8_gram857_left.bind (run row17503Orientation.signs 6 0x6052938150a884a140a1a031)) = box17503_8_gram858_run0 := by decide +kernel

private theorem box17503_8_gram858_run : box17503_8_gram857_left.bind (run row17503Orientation.signs 6 0x6052938150a884a140a1a031) = box17503_8_gram858_run0 :=
  box17503_8_gram858_run0_eq

private def box17503_8_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram858_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram858_left : Option (Grid 11) := box17503_8_gram858_leftRows.map Grid.ofRows
private theorem box17503_8_gram858_left_eq : splitChild? row17503Orientation.signs box17503_8_gram858_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram858_left := by decide +kernel

private def box17503_8_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram858_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram858_right : Option (Grid 11) := box17503_8_gram858_rightRows.map Grid.ofRows
private theorem box17503_8_gram858_right_eq : splitChild? row17503Orientation.signs box17503_8_gram858_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram858_right := by decide +kernel

private def box17503_8_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram858_left.bind (run row17503Orientation.signs 8 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a791a495a3718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_8_gram859_run0 : Option (Grid 11) := box17503_8_gram859_run0Rows.map Grid.ofRows
private theorem box17503_8_gram859_run0_eq : (box17503_8_gram858_left.bind (run row17503Orientation.signs 8 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a791a495a3718387a184a140a1a981a081)) = box17503_8_gram859_run0 := by decide +kernel

private def box17503_8_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram859_run0.bind (run row17503Orientation.signs 8 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a7))).map Grid.toRows)
private def box17503_8_gram859_run8 : Option (Grid 11) := box17503_8_gram859_run8Rows.map Grid.ofRows
private theorem box17503_8_gram859_run8_eq : (box17503_8_gram859_run0.bind (run row17503Orientation.signs 8 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a7)) = box17503_8_gram859_run8 := by decide +kernel

private def box17503_8_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram859_run8.bind (run row17503Orientation.signs 8 0x3190931090629381908160818671927121506120519891a46194608460529781))).map Grid.toRows)
private def box17503_8_gram859_run16 : Option (Grid 11) := box17503_8_gram859_run16Rows.map Grid.ofRows
private theorem box17503_8_gram859_run16_eq : (box17503_8_gram859_run8.bind (run row17503Orientation.signs 8 0x3190931090629381908160818671927121506120519891a46194608460529781)) = box17503_8_gram859_run16 := by decide +kernel

private def box17503_8_gram859_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram859_run16.bind (run row17503Orientation.signs 8 0x31909310906293819081608186719271))).map Grid.toRows)
private def box17503_8_gram859_run24 : Option (Grid 11) := box17503_8_gram859_run24Rows.map Grid.ofRows
private theorem box17503_8_gram859_run24_eq : (box17503_8_gram859_run16.bind (run row17503Orientation.signs 8 0x31909310906293819081608186719271)) = box17503_8_gram859_run24 := by decide +kernel

private theorem box17503_8_gram859_run : box17503_8_gram858_left.bind (run row17503Orientation.signs 32 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a791a495a3718387a184a140a1a981a081) = box17503_8_gram859_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a791a495a3718387a184a140a1a981a081 box17503_8_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a7 box17503_8_gram859_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x3190931090629381908160818671927121506120519891a46194608460529781 box17503_8_gram859_run16_eq (box17503_8_gram859_run24_eq)))

def box17503_8_gram859 : Tree 11 := .close 32 0x3190931090629381908160818671927121506120519891a46194608460529781a9416480215091a851a850a8519886a791a495a3718387a184a140a1a981a081
private theorem box17503_8_gram859_checked : box17503_8_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram858_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram859_run (by decide +kernel)

private def box17503_8_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram858_right.bind (run row17503Orientation.signs 8 0x61948671648061946052648091a850a886a7))).map Grid.toRows)
private def box17503_8_gram860_run0 : Option (Grid 11) := box17503_8_gram860_run0Rows.map Grid.ofRows
private theorem box17503_8_gram860_run0_eq : (box17503_8_gram858_right.bind (run row17503Orientation.signs 8 0x61948671648061946052648091a850a886a7)) = box17503_8_gram860_run0 := by decide +kernel

private def box17503_8_gram860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram860_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_8_gram860_run8 : Option (Grid 11) := box17503_8_gram860_run8Rows.map Grid.ofRows
private theorem box17503_8_gram860_run8_eq : (box17503_8_gram860_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_8_gram860_run8 := by decide +kernel

private theorem box17503_8_gram860_run : box17503_8_gram858_right.bind (run row17503Orientation.signs 9 0x61948671648061946052648091a850a886a7) = box17503_8_gram860_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x61948671648061946052648091a850a886a7 box17503_8_gram860_run0_eq (box17503_8_gram860_run8_eq)

private def box17503_8_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram860_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram860_left : Option (Grid 11) := box17503_8_gram860_leftRows.map Grid.ofRows
private theorem box17503_8_gram860_left_eq : splitChild? row17503Orientation.signs box17503_8_gram860_run8 0 0 1 8 (112424931593711) false = box17503_8_gram860_left := by decide +kernel

private def box17503_8_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram860_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram860_right : Option (Grid 11) := box17503_8_gram860_rightRows.map Grid.ofRows
private theorem box17503_8_gram860_right_eq : splitChild? row17503Orientation.signs box17503_8_gram860_run8 0 0 1 8 (112424931593711) true = box17503_8_gram860_right := by decide +kernel

private def box17503_8_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram860_left.bind (run row17503Orientation.signs 8 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a19781a38193814381a081867180316480))).map Grid.toRows)
private def box17503_8_gram861_run0 : Option (Grid 11) := box17503_8_gram861_run0Rows.map Grid.ofRows
private theorem box17503_8_gram861_run0_eq : (box17503_8_gram860_left.bind (run row17503Orientation.signs 8 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a19781a38193814381a081867180316480)) = box17503_8_gram861_run0 := by decide +kernel

private def box17503_8_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram861_run0.bind (run row17503Orientation.signs 8 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a1))).map Grid.toRows)
private def box17503_8_gram861_run8 : Option (Grid 11) := box17503_8_gram861_run8Rows.map Grid.ofRows
private theorem box17503_8_gram861_run8_eq : (box17503_8_gram861_run0.bind (run row17503Orientation.signs 8 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a1)) = box17503_8_gram861_run8 := by decide +kernel

private def box17503_8_gram861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram861_run8.bind (run row17503Orientation.signs 8 0x906260529081927192312150652051a8))).map Grid.toRows)
private def box17503_8_gram861_run16 : Option (Grid 11) := box17503_8_gram861_run16Rows.map Grid.ofRows
private theorem box17503_8_gram861_run16_eq : (box17503_8_gram861_run8.bind (run row17503Orientation.signs 8 0x906260529081927192312150652051a8)) = box17503_8_gram861_run16 := by decide +kernel

private theorem box17503_8_gram861_run : box17503_8_gram860_left.bind (run row17503Orientation.signs 24 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a19781a38193814381a081867180316480) = box17503_8_gram861_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a19781a38193814381a081867180316480 box17503_8_gram861_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a1 box17503_8_gram861_run8_eq (box17503_8_gram861_run16_eq))

def box17503_8_gram861 : Tree 11 := .close 24 0x906260529081927192312150652051a850a8519891a4608495a3a94384a140a19781a38193814381a081867180316480
private theorem box17503_8_gram861_checked : box17503_8_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram860_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram861_run (by decide +kernel)

private def box17503_8_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram860_right.bind (run row17503Orientation.signs 8 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a94384a140a1a38193814381a08186718031))).map Grid.toRows)
private def box17503_8_gram862_run0 : Option (Grid 11) := box17503_8_gram862_run0Rows.map Grid.ofRows
private theorem box17503_8_gram862_run0_eq : (box17503_8_gram860_right.bind (run row17503Orientation.signs 8 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a94384a140a1a38193814381a08186718031)) = box17503_8_gram862_run0 := by decide +kernel

private def box17503_8_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram862_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a943))).map Grid.toRows)
private def box17503_8_gram862_run8 : Option (Grid 11) := box17503_8_gram862_run8Rows.map Grid.ofRows
private theorem box17503_8_gram862_run8_eq : (box17503_8_gram862_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a943)) = box17503_8_gram862_run8 := by decide +kernel

private def box17503_8_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram862_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a253906260529081a251923164802150652053a8))).map Grid.toRows)
private def box17503_8_gram862_run16 : Option (Grid 11) := box17503_8_gram862_run16Rows.map Grid.ofRows
private theorem box17503_8_gram862_run16_eq : (box17503_8_gram862_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a253906260529081a251923164802150652053a8)) = box17503_8_gram862_run16 := by decide +kernel

private def box17503_8_gram862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram862_run16.bind (run row17503Orientation.signs 5 0x2096609492a3a2539062))).map Grid.toRows)
private def box17503_8_gram862_run24 : Option (Grid 11) := box17503_8_gram862_run24Rows.map Grid.ofRows
private theorem box17503_8_gram862_run24_eq : (box17503_8_gram862_run16.bind (run row17503Orientation.signs 5 0x2096609492a3a2539062)) = box17503_8_gram862_run24 := by decide +kernel

private theorem box17503_8_gram862_run : box17503_8_gram860_right.bind (run row17503Orientation.signs 29 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a94384a140a1a38193814381a08186718031) = box17503_8_gram862_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a94384a140a1a38193814381a08186718031 box17503_8_gram862_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a943 box17503_8_gram862_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2096609492a3a253906260529081a251923164802150652053a8 box17503_8_gram862_run16_eq (box17503_8_gram862_run24_eq)))

def box17503_8_gram862 : Tree 11 := .close 29 0x2096609492a3a253906260529081a251923164802150652053a891a851a850a8519891a4608495a3a94384a140a1a38193814381a08186718031
private theorem box17503_8_gram862_checked : box17503_8_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram860_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram862_run (by decide +kernel)

def box17503_8_gram860 : Tree 11 := .split 9 0x61948671648061946052648091a850a886a7 1 8 (112424931593711) box17503_8_gram861 box17503_8_gram862
private theorem box17503_8_gram860_checked : box17503_8_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram858_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram860_run box17503_8_gram860_left_eq box17503_8_gram860_right_eq box17503_8_gram861_checked box17503_8_gram862_checked

def box17503_8_gram858 : Tree 11 := .split 6 0x6052938150a884a140a1a031 8 10 (-109726581454584) box17503_8_gram859 box17503_8_gram860
private theorem box17503_8_gram858_checked : box17503_8_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram857_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram858_run box17503_8_gram858_left_eq box17503_8_gram858_right_eq box17503_8_gram859_checked box17503_8_gram860_checked

private def box17503_8_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram857_right.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183867387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_8_gram863_run0 : Option (Grid 11) := box17503_8_gram863_run0Rows.map Grid.ofRows
private theorem box17503_8_gram863_run0_eq : (box17503_8_gram857_right.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183867387a184a140a1a981a081a371a031)) = box17503_8_gram863_run0 := by decide +kernel

private def box17503_8_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram863_run0.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183))).map Grid.toRows)
private def box17503_8_gram863_run8 : Option (Grid 11) := box17503_8_gram863_run8Rows.map Grid.ofRows
private theorem box17503_8_gram863_run8_eq : (box17503_8_gram863_run0.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183)) = box17503_8_gram863_run8 := by decide +kernel

private def box17503_8_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram863_run8.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250))).map Grid.toRows)
private def box17503_8_gram863_run16 : Option (Grid 11) := box17503_8_gram863_run16Rows.map Grid.ofRows
private theorem box17503_8_gram863_run16_eq : (box17503_8_gram863_run8.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250)) = box17503_8_gram863_run16 := by decide +kernel

private def box17503_8_gram863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram863_run16.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a3))).map Grid.toRows)
private def box17503_8_gram863_run24 : Option (Grid 11) := box17503_8_gram863_run24Rows.map Grid.ofRows
private theorem box17503_8_gram863_run24_eq : (box17503_8_gram863_run16.bind (run row17503Orientation.signs 8 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a3)) = box17503_8_gram863_run24 := by decide +kernel

private def box17503_8_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram863_run24.bind (run row17503Orientation.signs 8 0x9052504290819271976172614251618021506130))).map Grid.toRows)
private def box17503_8_gram863_run32 : Option (Grid 11) := box17503_8_gram863_run32Rows.map Grid.ofRows
private theorem box17503_8_gram863_run32_eq : (box17503_8_gram863_run24.bind (run row17503Orientation.signs 8 0x9052504290819271976172614251618021506130)) = box17503_8_gram863_run32 := by decide +kernel

private def box17503_8_gram863_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram863_run32.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_8_gram863_run40 : Option (Grid 11) := box17503_8_gram863_run40Rows.map Grid.ofRows
private theorem box17503_8_gram863_run40_eq : (box17503_8_gram863_run32.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_8_gram863_run40 := by decide +kernel

private theorem box17503_8_gram863_run : box17503_8_gram857_right.bind (run row17503Orientation.signs 42 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183867387a184a140a1a981a081a371a031) = box17503_8_gram863_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183867387a184a140a1a981a081a371a031 box17503_8_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183 box17503_8_gram863_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250 box17503_8_gram863_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a3 box17503_8_gram863_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504290819271976172614251618021506130 box17503_8_gram863_run32_eq (box17503_8_gram863_run40_eq)))))

def box17503_8_gram863 : Tree 11 := .close 42 0x90525042908192719761726142516180215061305198429691a451a46194608495a354a392a3a943605293814381a3716480a250652053a891a850a886a791a460847183867387a184a140a1a981a081a371a031
private theorem box17503_8_gram863_checked : box17503_8_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram857_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram863_run (by decide +kernel)

def box17503_8_gram857 : Tree 11 := .split 7 0x91a4a98191a45083a981a0818031 1 10 (185463671228634) box17503_8_gram858 box17503_8_gram863
private theorem box17503_8_gram857_checked : box17503_8_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram856_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram857_run box17503_8_gram857_left_eq box17503_8_gram857_right_eq box17503_8_gram858_checked box17503_8_gram863_checked

private def box17503_8_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram856_right.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a3718387a184a154a140a1a9814381a0818031))).map Grid.toRows)
private def box17503_8_gram864_run0 : Option (Grid 11) := box17503_8_gram864_run0Rows.map Grid.ofRows
private theorem box17503_8_gram864_run0_eq : (box17503_8_gram856_right.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a3718387a184a154a140a1a9814381a0818031)) = box17503_8_gram864_run0 := by decide +kernel

private def box17503_8_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram864_run0.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a37183))).map Grid.toRows)
private def box17503_8_gram864_run8 : Option (Grid 11) := box17503_8_gram864_run8Rows.map Grid.ofRows
private theorem box17503_8_gram864_run8_eq : (box17503_8_gram864_run0.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a37183)) = box17503_8_gram864_run8 := by decide +kernel

private def box17503_8_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram864_run8.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371))).map Grid.toRows)
private def box17503_8_gram864_run16 : Option (Grid 11) := box17503_8_gram864_run16Rows.map Grid.ofRows
private theorem box17503_8_gram864_run16_eq : (box17503_8_gram864_run8.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371)) = box17503_8_gram864_run16 := by decide +kernel

private def box17503_8_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram864_run16.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150))).map Grid.toRows)
private def box17503_8_gram864_run24 : Option (Grid 11) := box17503_8_gram864_run24Rows.map Grid.ofRows
private theorem box17503_8_gram864_run24_eq : (box17503_8_gram864_run16.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150)) = box17503_8_gram864_run24 := by decide +kernel

private def box17503_8_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram864_run24.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a39062))).map Grid.toRows)
private def box17503_8_gram864_run32 : Option (Grid 11) := box17503_8_gram864_run32Rows.map Grid.ofRows
private theorem box17503_8_gram864_run32_eq : (box17503_8_gram864_run24.bind (run row17503Orientation.signs 8 0x90525042903191805098429691a495a354a39062)) = box17503_8_gram864_run32 := by decide +kernel

private def box17503_8_gram864_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram864_run32.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_8_gram864_run40 : Option (Grid 11) := box17503_8_gram864_run40Rows.map Grid.ofRows
private theorem box17503_8_gram864_run40_eq : (box17503_8_gram864_run32.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_8_gram864_run40 := by decide +kernel

private theorem box17503_8_gram864_run : box17503_8_gram856_right.bind (run row17503Orientation.signs 42 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a3718387a184a154a140a1a9814381a0818031) = box17503_8_gram864_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a3718387a184a154a140a1a9814381a0818031 box17503_8_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a37183 box17503_8_gram864_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371 box17503_8_gram864_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150 box17503_8_gram864_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x90525042903191805098429691a495a354a39062 box17503_8_gram864_run32_eq (box17503_8_gram864_run40_eq)))))

def box17503_8_gram864 : Tree 11 := .close 42 0x90525042903191805098429691a495a354a3906293814381908192714251a94164802150519891a4608495a3605284919781a371a94191a850a886a791a450a454a3718387a184a154a140a1a9814381a0818031
private theorem box17503_8_gram864_checked : box17503_8_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram856_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram864_run (by decide +kernel)

def box17503_8_gram856 : Tree 11 := .split 8 0x903191a451a49381a94153a891a851a8 1 8 (124662301298082) box17503_8_gram857 box17503_8_gram864
private theorem box17503_8_gram856_checked : box17503_8_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram854_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram856_run box17503_8_gram856_left_eq box17503_8_gram856_right_eq box17503_8_gram857_checked box17503_8_gram864_checked

def box17503_8_gram854 : Tree 11 := .split 6 0xa37191a4718387a184a1a031 8 10 (-122349429750259) box17503_8_gram855 box17503_8_gram856
theorem box17503_8_gram854_checked : box17503_8_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram810_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram854_run box17503_8_gram854_left_eq box17503_8_gram854_right_eq box17503_8_gram855_checked box17503_8_gram856_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
