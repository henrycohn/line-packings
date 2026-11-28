module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram704_right.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a031))).map Grid.toRows)
private def box17503_6_gram746_run0 : Option (Grid 11) := box17503_6_gram746_run0Rows.map Grid.ofRows
private theorem box17503_6_gram746_run0_eq : (box17503_6_gram704_right.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a031)) = box17503_6_gram746_run0 := by decide +kernel

private theorem box17503_6_gram746_run : box17503_6_gram704_right.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a031) = box17503_6_gram746_run0 :=
  box17503_6_gram746_run0_eq

private def box17503_6_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram746_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram746_left : Option (Grid 11) := box17503_6_gram746_leftRows.map Grid.ofRows
private theorem box17503_6_gram746_left_eq : splitChild? row17503Orientation.signs box17503_6_gram746_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram746_left := by decide +kernel

private def box17503_6_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram746_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram746_right : Option (Grid 11) := box17503_6_gram746_rightRows.map Grid.ofRows
private theorem box17503_6_gram746_right_eq : splitChild? row17503Orientation.signs box17503_6_gram746_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram746_right := by decide +kernel

private def box17503_6_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram746_left.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a28591a451a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_6_gram747_run0 : Option (Grid 11) := box17503_6_gram747_run0Rows.map Grid.ofRows
private theorem box17503_6_gram747_run0_eq : (box17503_6_gram746_left.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a28591a451a4718387a184a140a1a981a081)) = box17503_6_gram747_run0 := by decide +kernel

private def box17503_6_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram747_run0.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a285))).map Grid.toRows)
private def box17503_6_gram747_run8 : Option (Grid 11) := box17503_6_gram747_run8Rows.map Grid.ofRows
private theorem box17503_6_gram747_run8_eq : (box17503_6_gram747_run0.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a285)) = box17503_6_gram747_run8 := by decide +kernel

private def box17503_6_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram747_run8.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a8))).map Grid.toRows)
private def box17503_6_gram747_run16 : Option (Grid 11) := box17503_6_gram747_run16Rows.map Grid.ofRows
private theorem box17503_6_gram747_run16_eq : (box17503_6_gram747_run8.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a8)) = box17503_6_gram747_run16 := by decide +kernel

private def box17503_6_gram747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram747_run16.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a48491))).map Grid.toRows)
private def box17503_6_gram747_run24 : Option (Grid 11) := box17503_6_gram747_run24Rows.map Grid.ofRows
private theorem box17503_6_gram747_run24_eq : (box17503_6_gram747_run16.bind (run row17503Orientation.signs 8 0x86714251a94191a451a4619454a384914391a941648091a48491)) = box17503_6_gram747_run24 := by decide +kernel

private def box17503_6_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram747_run24.bind (run row17503Orientation.signs 5 0x86714251a94191a451a4))).map Grid.toRows)
private def box17503_6_gram747_run32 : Option (Grid 11) := box17503_6_gram747_run32Rows.map Grid.ofRows
private theorem box17503_6_gram747_run32_eq : (box17503_6_gram747_run24.bind (run row17503Orientation.signs 5 0x86714251a94191a451a4)) = box17503_6_gram747_run32 := by decide +kernel

private theorem box17503_6_gram747_run : box17503_6_gram746_left.bind (run row17503Orientation.signs 37 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a28591a451a4718387a184a140a1a981a081) = box17503_6_gram747_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a28591a451a4718387a184a140a1a981a081 box17503_6_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a285 box17503_6_gram747_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a8 box17503_6_gram747_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x86714251a94191a451a4619454a384914391a941648091a48491 box17503_6_gram747_run24_eq (box17503_6_gram747_run32_eq))))

private def box17503_6_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram747_run32 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram747_left : Option (Grid 11) := box17503_6_gram747_leftRows.map Grid.ofRows
private theorem box17503_6_gram747_left_eq : splitChild? row17503Orientation.signs box17503_6_gram747_run32 0 0 1 8 (123295766157314) false = box17503_6_gram747_left := by decide +kernel

private def box17503_6_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram747_run32 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram747_right : Option (Grid 11) := box17503_6_gram747_rightRows.map Grid.ofRows
private theorem box17503_6_gram747_right_eq : splitChild? row17503Orientation.signs box17503_6_gram747_run32 0 0 1 8 (123295766157314) true = box17503_6_gram747_right := by decide +kernel

private def box17503_6_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram747_left.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285a293a37182403240429692a3718387a184a193814381408180316480))).map Grid.toRows)
private def box17503_6_gram748_run0 : Option (Grid 11) := box17503_6_gram748_run0Rows.map Grid.ofRows
private theorem box17503_6_gram748_run0_eq : (box17503_6_gram747_left.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285a293a37182403240429692a3718387a184a193814381408180316480)) = box17503_6_gram748_run0 := by decide +kernel

private def box17503_6_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram748_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285a293a37182403240429692a3))).map Grid.toRows)
private def box17503_6_gram748_run8 : Option (Grid 11) := box17503_6_gram748_run8Rows.map Grid.ofRows
private theorem box17503_6_gram748_run8_eq : (box17503_6_gram748_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285a293a37182403240429692a3)) = box17503_6_gram748_run8 := by decide +kernel

private def box17503_6_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram748_run8.bind (run row17503Orientation.signs 3 0x321032a92198))).map Grid.toRows)
private def box17503_6_gram748_run16 : Option (Grid 11) := box17503_6_gram748_run16Rows.map Grid.ofRows
private theorem box17503_6_gram748_run16_eq : (box17503_6_gram748_run8.bind (run row17503Orientation.signs 3 0x321032a92198)) = box17503_6_gram748_run16 := by decide +kernel

private theorem box17503_6_gram748_run : box17503_6_gram747_left.bind (run row17503Orientation.signs 19 0x321032a9219882a5a285a293a37182403240429692a3718387a184a193814381408180316480) = box17503_6_gram748_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a9219882a5a285a293a37182403240429692a3718387a184a193814381408180316480 box17503_6_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a9219882a5a285a293a37182403240429692a3 box17503_6_gram748_run8_eq (box17503_6_gram748_run16_eq))

def box17503_6_gram748 : Tree 11 := .close 19 0x321032a9219882a5a285a293a37182403240429692a3718387a184a193814381408180316480
private theorem box17503_6_gram748_checked : box17503_6_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram747_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram748_run (by decide +kernel)

private def box17503_6_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram747_right.bind (run row17503Orientation.signs 3 0xa19891a4a981))).map Grid.toRows)
private def box17503_6_gram749_run0 : Option (Grid 11) := box17503_6_gram749_run0Rows.map Grid.ofRows
private theorem box17503_6_gram749_run0_eq : (box17503_6_gram747_right.bind (run row17503Orientation.signs 3 0xa19891a4a981)) = box17503_6_gram749_run0 := by decide +kernel

private theorem box17503_6_gram749_run : box17503_6_gram747_right.bind (run row17503Orientation.signs 3 0xa19891a4a981) = box17503_6_gram749_run0 :=
  box17503_6_gram749_run0_eq

def box17503_6_gram749 : Tree 11 := .close 3 0xa19891a4a981
private theorem box17503_6_gram749_checked : box17503_6_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram747_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram749_run (by decide +kernel)

def box17503_6_gram747 : Tree 11 := .split 37 0x86714251a94191a451a4619454a384914391a941648091a4849193818671a94191a46194648064a993a853a854a1a371a94191a851a886a7a28591a451a4718387a184a140a1a981a081 1 8 (123295766157314) box17503_6_gram748 box17503_6_gram749
private theorem box17503_6_gram747_checked : box17503_6_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram746_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram747_run box17503_6_gram747_left_eq box17503_6_gram747_right_eq box17503_6_gram748_checked box17503_6_gram749_checked

private def box17503_6_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram746_right.bind (run row17503Orientation.signs 8 0x51a454a1903151a454a1938153a891a851a891a451a4a981))).map Grid.toRows)
private def box17503_6_gram750_run0 : Option (Grid 11) := box17503_6_gram750_run0Rows.map Grid.ofRows
private theorem box17503_6_gram750_run0_eq : (box17503_6_gram746_right.bind (run row17503Orientation.signs 8 0x51a454a1903151a454a1938153a891a851a891a451a4a981)) = box17503_6_gram750_run0 := by decide +kernel

private def box17503_6_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram750_run0.bind (run row17503Orientation.signs 4 0x51a454a1903151a4))).map Grid.toRows)
private def box17503_6_gram750_run8 : Option (Grid 11) := box17503_6_gram750_run8Rows.map Grid.ofRows
private theorem box17503_6_gram750_run8_eq : (box17503_6_gram750_run0.bind (run row17503Orientation.signs 4 0x51a454a1903151a4)) = box17503_6_gram750_run8 := by decide +kernel

private theorem box17503_6_gram750_run : box17503_6_gram746_right.bind (run row17503Orientation.signs 12 0x51a454a1903151a454a1938153a891a851a891a451a4a981) = box17503_6_gram750_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a454a1903151a454a1938153a891a851a891a451a4a981 box17503_6_gram750_run0_eq (box17503_6_gram750_run8_eq)

private def box17503_6_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram750_run8 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram750_left : Option (Grid 11) := box17503_6_gram750_leftRows.map Grid.ofRows
private theorem box17503_6_gram750_left_eq : splitChild? row17503Orientation.signs box17503_6_gram750_run8 0 0 1 8 (123295766157314) false = box17503_6_gram750_left := by decide +kernel

private def box17503_6_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram750_run8 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram750_right : Option (Grid 11) := box17503_6_gram750_rightRows.map Grid.ofRows
private theorem box17503_6_gram750_right_eq : splitChild? row17503Orientation.signs box17503_6_gram750_run8 0 0 1 8 (123295766157314) true = box17503_6_gram750_right := by decide +kernel

private def box17503_6_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram750_left.bind (run row17503Orientation.signs 8 0x504354a354a14381408184a1a0818031))).map Grid.toRows)
private def box17503_6_gram751_run0 : Option (Grid 11) := box17503_6_gram751_run0Rows.map Grid.ofRows
private theorem box17503_6_gram751_run0_eq : (box17503_6_gram750_left.bind (run row17503Orientation.signs 8 0x504354a354a14381408184a1a0818031)) = box17503_6_gram751_run0 := by decide +kernel

private theorem box17503_6_gram751_run : box17503_6_gram750_left.bind (run row17503Orientation.signs 8 0x504354a354a14381408184a1a0818031) = box17503_6_gram751_run0 :=
  box17503_6_gram751_run0_eq

private def box17503_6_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram751_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram751_left : Option (Grid 11) := box17503_6_gram751_leftRows.map Grid.ofRows
private theorem box17503_6_gram751_left_eq : splitChild? row17503Orientation.signs box17503_6_gram751_run0 0 0 1 10 (184507073086180) false = box17503_6_gram751_left := by decide +kernel

private def box17503_6_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram751_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram751_right : Option (Grid 11) := box17503_6_gram751_rightRows.map Grid.ofRows
private theorem box17503_6_gram751_right_eq : splitChild? row17503Orientation.signs box17503_6_gram751_run0 0 0 1 10 (184507073086180) true = box17503_6_gram751_right := by decide +kernel

private def box17503_6_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram751_left.bind (run row17503Orientation.signs 6 0x605250a891a484a1a981a031))).map Grid.toRows)
private def box17503_6_gram752_run0 : Option (Grid 11) := box17503_6_gram752_run0Rows.map Grid.ofRows
private theorem box17503_6_gram752_run0_eq : (box17503_6_gram751_left.bind (run row17503Orientation.signs 6 0x605250a891a484a1a981a031)) = box17503_6_gram752_run0 := by decide +kernel

private theorem box17503_6_gram752_run : box17503_6_gram751_left.bind (run row17503Orientation.signs 6 0x605250a891a484a1a981a031) = box17503_6_gram752_run0 :=
  box17503_6_gram752_run0_eq

private def box17503_6_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram752_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram752_left : Option (Grid 11) := box17503_6_gram752_leftRows.map Grid.ofRows
private theorem box17503_6_gram752_left_eq : splitChild? row17503Orientation.signs box17503_6_gram752_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram752_left := by decide +kernel

private def box17503_6_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram752_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram752_right : Option (Grid 11) := box17503_6_gram752_rightRows.map Grid.ofRows
private theorem box17503_6_gram752_right_eq : splitChild? row17503Orientation.signs box17503_6_gram752_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram752_right := by decide +kernel

private def box17503_6_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram752_left.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_6_gram753_run0 : Option (Grid 11) := box17503_6_gram753_run0Rows.map Grid.ofRows
private theorem box17503_6_gram753_run0_eq : (box17503_6_gram752_left.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a886a791a4718387a184a140a1a981a081)) = box17503_6_gram753_run0 := by decide +kernel

private def box17503_6_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram753_run0.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a8))).map Grid.toRows)
private def box17503_6_gram753_run8 : Option (Grid 11) := box17503_6_gram753_run8Rows.map Grid.ofRows
private theorem box17503_6_gram753_run8_eq : (box17503_6_gram753_run0.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a8)) = box17503_6_gram753_run8 := by decide +kernel

private def box17503_6_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram753_run8.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a36052))).map Grid.toRows)
private def box17503_6_gram753_run16 : Option (Grid 11) := box17503_6_gram753_run16Rows.map Grid.ofRows
private theorem box17503_6_gram753_run16_eq : (box17503_6_gram753_run8.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a36052)) = box17503_6_gram753_run16 := by decide +kernel

private def box17503_6_gram753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram753_run16.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671))).map Grid.toRows)
private def box17503_6_gram753_run24 : Option (Grid 11) := box17503_6_gram753_run24Rows.map Grid.ofRows
private theorem box17503_6_gram753_run24_eq : (box17503_6_gram753_run16.bind (run row17503Orientation.signs 8 0x8190918091a4906290819271a94192312150519891a460848671)) = box17503_6_gram753_run24 := by decide +kernel

private def box17503_6_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram753_run24.bind (run row17503Orientation.signs 5 0x8190918091a490629081))).map Grid.toRows)
private def box17503_6_gram753_run32 : Option (Grid 11) := box17503_6_gram753_run32Rows.map Grid.ofRows
private theorem box17503_6_gram753_run32_eq : (box17503_6_gram753_run24.bind (run row17503Orientation.signs 5 0x8190918091a490629081)) = box17503_6_gram753_run32 := by decide +kernel

private theorem box17503_6_gram753_run : box17503_6_gram752_left.bind (run row17503Orientation.signs 37 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a886a791a4718387a184a140a1a981a081) = box17503_6_gram753_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a886a791a4718387a184a140a1a981a081 box17503_6_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a8 box17503_6_gram753_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a36052 box17503_6_gram753_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8190918091a4906290819271a94192312150519891a460848671 box17503_6_gram753_run24_eq (box17503_6_gram753_run32_eq))))

def box17503_6_gram753 : Tree 11 := .close 37 0x8190918091a4906290819271a94192312150519891a460848671a941612091a8a98591a4619495a3605297819381a371a941648091a851a850a886a791a4718387a184a140a1a981a081
private theorem box17503_6_gram753_checked : box17503_6_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram752_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram753_run (by decide +kernel)

private def box17503_6_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram752_right.bind (run row17503Orientation.signs 2 0x53a891a8))).map Grid.toRows)
private def box17503_6_gram754_run0 : Option (Grid 11) := box17503_6_gram754_run0Rows.map Grid.ofRows
private theorem box17503_6_gram754_run0_eq : (box17503_6_gram752_right.bind (run row17503Orientation.signs 2 0x53a891a8)) = box17503_6_gram754_run0 := by decide +kernel

private theorem box17503_6_gram754_run : box17503_6_gram752_right.bind (run row17503Orientation.signs 2 0x53a891a8) = box17503_6_gram754_run0 :=
  box17503_6_gram754_run0_eq

private def box17503_6_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram754_run0 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram754_left : Option (Grid 11) := box17503_6_gram754_leftRows.map Grid.ofRows
private theorem box17503_6_gram754_left_eq : splitChild? row17503Orientation.signs box17503_6_gram754_run0 0 0 1 8 (110973928951480) false = box17503_6_gram754_left := by decide +kernel

private def box17503_6_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram754_run0 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram754_right : Option (Grid 11) := box17503_6_gram754_rightRows.map Grid.ofRows
private theorem box17503_6_gram754_right_eq : splitChild? row17503Orientation.signs box17503_6_gram754_run0 0 0 1 8 (110973928951480) true = box17503_6_gram754_right := by decide +kernel

private def box17503_6_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram754_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a98595a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram755_run0 : Option (Grid 11) := box17503_6_gram755_run0Rows.map Grid.ofRows
private theorem box17503_6_gram755_run0_eq : (box17503_6_gram754_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a98595a3a94384a1a38193814381a0818031)) = box17503_6_gram755_run0 := by decide +kernel

private def box17503_6_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram755_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a985))).map Grid.toRows)
private def box17503_6_gram755_run8 : Option (Grid 11) := box17503_6_gram755_run8Rows.map Grid.ofRows
private theorem box17503_6_gram755_run8_eq : (box17503_6_gram755_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a985)) = box17503_6_gram755_run8 := by decide +kernel

private def box17503_6_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram755_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a9434381))).map Grid.toRows)
private def box17503_6_gram755_run16 : Option (Grid 11) := box17503_6_gram755_run16Rows.map Grid.ofRows
private theorem box17503_6_gram755_run16_eq : (box17503_6_gram755_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a9434381)) = box17503_6_gram755_run16 := by decide +kernel

private theorem box17503_6_gram755_run : box17503_6_gram754_left.bind (run row17503Orientation.signs 23 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a98595a3a94384a1a38193814381a0818031) = box17503_6_gram755_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a98595a3a94384a1a38193814381a0818031 box17503_6_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a985 box17503_6_gram755_run8_eq (box17503_6_gram755_run16_eq))

def box17503_6_gram755 : Tree 11 := .close 23 0x321032a921a9a28591a4a943438182a02180a250215093a851a850a8a98595a3a94384a1a38193814381a0818031
private theorem box17503_6_gram755_checked : box17503_6_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram754_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram755_run (by decide +kernel)

private def box17503_6_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram754_right.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a495a384a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram756_run0 : Option (Grid 11) := box17503_6_gram756_run0Rows.map Grid.ofRows
private theorem box17503_6_gram756_run0_eq : (box17503_6_gram754_right.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a495a384a3a943a38193814381a0818031)) = box17503_6_gram756_run0 := by decide +kernel

private def box17503_6_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram756_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a4))).map Grid.toRows)
private def box17503_6_gram756_run8 : Option (Grid 11) := box17503_6_gram756_run8Rows.map Grid.ofRows
private theorem box17503_6_gram756_run8_eq : (box17503_6_gram756_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a4)) = box17503_6_gram756_run8 := by decide +kernel

private def box17503_6_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram756_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a253a94393814381a251))).map Grid.toRows)
private def box17503_6_gram756_run16 : Option (Grid 11) := box17503_6_gram756_run16Rows.map Grid.ofRows
private theorem box17503_6_gram756_run16_eq : (box17503_6_gram756_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a253a94393814381a251)) = box17503_6_gram756_run16 := by decide +kernel

private def box17503_6_gram756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram756_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_6_gram756_run24 : Option (Grid 11) := box17503_6_gram756_run24Rows.map Grid.ofRows
private theorem box17503_6_gram756_run24_eq : (box17503_6_gram756_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_6_gram756_run24 := by decide +kernel

private theorem box17503_6_gram756_run : box17503_6_gram754_right.bind (run row17503Orientation.signs 26 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a495a384a3a943a38193814381a0818031) = box17503_6_gram756_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a495a384a3a943a38193814381a0818031 box17503_6_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a4 box17503_6_gram756_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a991a492a3a253a94393814381a251 box17503_6_gram756_run16_eq (box17503_6_gram756_run24_eq)))

def box17503_6_gram756 : Tree 11 := .close 26 0x312032a921a991a492a3a253a94393814381a251215053a891a851a850a85198a98591a495a384a3a943a38193814381a0818031
private theorem box17503_6_gram756_checked : box17503_6_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram754_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram756_run (by decide +kernel)

def box17503_6_gram754 : Tree 11 := .split 2 0x53a891a8 1 8 (110973928951480) box17503_6_gram755 box17503_6_gram756
private theorem box17503_6_gram754_checked : box17503_6_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram752_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram754_run box17503_6_gram754_left_eq box17503_6_gram754_right_eq box17503_6_gram755_checked box17503_6_gram756_checked

def box17503_6_gram752 : Tree 11 := .split 6 0x605250a891a484a1a981a031 8 10 (-108188775249351) box17503_6_gram753 box17503_6_gram754
private theorem box17503_6_gram752_checked : box17503_6_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram751_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram752_run box17503_6_gram752_left_eq box17503_6_gram752_right_eq box17503_6_gram753_checked box17503_6_gram754_checked

private def box17503_6_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram751_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a850a886a7718387a184a140a1a081a031))).map Grid.toRows)
private def box17503_6_gram757_run0 : Option (Grid 11) := box17503_6_gram757_run0Rows.map Grid.ofRows
private theorem box17503_6_gram757_run0_eq : (box17503_6_gram751_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a850a886a7718387a184a140a1a081a031)) = box17503_6_gram757_run0 := by decide +kernel

private def box17503_6_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram757_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a8))).map Grid.toRows)
private def box17503_6_gram757_run8 : Option (Grid 11) := box17503_6_gram757_run8Rows.map Grid.ofRows
private theorem box17503_6_gram757_run8_eq : (box17503_6_gram757_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a8)) = box17503_6_gram757_run8 := by decide +kernel

private def box17503_6_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram757_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a46084))).map Grid.toRows)
private def box17503_6_gram757_run16 : Option (Grid 11) := box17503_6_gram757_run16Rows.map Grid.ofRows
private theorem box17503_6_gram757_run16_eq : (box17503_6_gram757_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a46084)) = box17503_6_gram757_run16 := by decide +kernel

private def box17503_6_gram757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram757_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381))).map Grid.toRows)
private def box17503_6_gram757_run24 : Option (Grid 11) := box17503_6_gram757_run24Rows.map Grid.ofRows
private theorem box17503_6_gram757_run24_eq : (box17503_6_gram757_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390629381)) = box17503_6_gram757_run24 := by decide +kernel

private def box17503_6_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram757_run24.bind (run row17503Orientation.signs 2 0x54205098))).map Grid.toRows)
private def box17503_6_gram757_run32 : Option (Grid 11) := box17503_6_gram757_run32Rows.map Grid.ofRows
private theorem box17503_6_gram757_run32_eq : (box17503_6_gram757_run24.bind (run row17503Orientation.signs 2 0x54205098)) = box17503_6_gram757_run32 := by decide +kernel

private theorem box17503_6_gram757_run : box17503_6_gram751_right.bind (run row17503Orientation.signs 34 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a850a886a7718387a184a140a1a081a031) = box17503_6_gram757_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a850a886a7718387a184a140a1a081a031 box17503_6_gram757_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a8 box17503_6_gram757_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a46084 box17503_6_gram757_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5420509842964096609495a354a3a94390629381 box17503_6_gram757_run24_eq (box17503_6_gram757_run32_eq))))

def box17503_6_gram757 : Tree 11 := .close 34 0x5420509842964096609495a354a3a94390629381908192716480215053a8519891a4608495a3a9436052978193814381a37191a850a886a7718387a184a140a1a081a031
private theorem box17503_6_gram757_checked : box17503_6_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram751_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram757_run (by decide +kernel)

def box17503_6_gram751 : Tree 11 := .split 8 0x504354a354a14381408184a1a0818031 1 10 (184507073086180) box17503_6_gram752 box17503_6_gram757
private theorem box17503_6_gram751_checked : box17503_6_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram750_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram751_run box17503_6_gram751_left_eq box17503_6_gram751_right_eq box17503_6_gram752_checked box17503_6_gram757_checked

private def box17503_6_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram750_right.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a3718387a184a154a140a1a9814381a0818031))).map Grid.toRows)
private def box17503_6_gram758_run0 : Option (Grid 11) := box17503_6_gram758_run0Rows.map Grid.ofRows
private theorem box17503_6_gram758_run0_eq : (box17503_6_gram750_right.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a3718387a184a154a140a1a9814381a0818031)) = box17503_6_gram758_run0 := by decide +kernel

private def box17503_6_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram758_run0.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a37183))).map Grid.toRows)
private def box17503_6_gram758_run8 : Option (Grid 11) := box17503_6_gram758_run8Rows.map Grid.ofRows
private theorem box17503_6_gram758_run8_eq : (box17503_6_gram758_run0.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a37183)) = box17503_6_gram758_run8 := by decide +kernel

private def box17503_6_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram758_run8.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381))).map Grid.toRows)
private def box17503_6_gram758_run16 : Option (Grid 11) := box17503_6_gram758_run16Rows.map Grid.ofRows
private theorem box17503_6_gram758_run16_eq : (box17503_6_gram758_run8.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381)) = box17503_6_gram758_run16 := by decide +kernel

private def box17503_6_gram758_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram758_run16.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a8))).map Grid.toRows)
private def box17503_6_gram758_run24 : Option (Grid 11) := box17503_6_gram758_run24Rows.map Grid.ofRows
private theorem box17503_6_gram758_run24_eq : (box17503_6_gram758_run16.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a8)) = box17503_6_gram758_run24 := by decide +kernel

private def box17503_6_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram758_run24.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a460846052))).map Grid.toRows)
private def box17503_6_gram758_run32 : Option (Grid 11) := box17503_6_gram758_run32Rows.map Grid.ofRows
private theorem box17503_6_gram758_run32_eq : (box17503_6_gram758_run24.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062438192716480215091a451a460846052)) = box17503_6_gram758_run32 := by decide +kernel

private def box17503_6_gram758_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram758_run32.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062))).map Grid.toRows)
private def box17503_6_gram758_run40 : Option (Grid 11) := box17503_6_gram758_run40Rows.map Grid.ofRows
private theorem box17503_6_gram758_run40_eq : (box17503_6_gram758_run32.bind (run row17503Orientation.signs 8 0xa0855043405250425098429695a354a39062)) = box17503_6_gram758_run40 := by decide +kernel

private def box17503_6_gram758_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram758_run40.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_6_gram758_run48 : Option (Grid 11) := box17503_6_gram758_run48Rows.map Grid.ofRows
private theorem box17503_6_gram758_run48_eq : (box17503_6_gram758_run40.bind (run row17503Orientation.signs 1 0xa085)) = box17503_6_gram758_run48 := by decide +kernel

private theorem box17503_6_gram758_run : box17503_6_gram750_right.bind (run row17503Orientation.signs 49 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a3718387a184a154a140a1a9814381a0818031) = box17503_6_gram758_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a3718387a184a154a140a1a9814381a0818031 box17503_6_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a37183 box17503_6_gram758_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381 box17503_6_gram758_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a8 box17503_6_gram758_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa0855043405250425098429695a354a39062438192716480215091a451a460846052 box17503_6_gram758_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa0855043405250425098429695a354a39062 box17503_6_gram758_run40_eq (box17503_6_gram758_run48_eq))))))

def box17503_6_gram758 : Tree 11 := .close 49 0xa0855043405250425098429695a354a39062438192716480215091a451a46084605284919781938186714251a941903153a850a8519891a4619495a354a350434381a371a941648091a886a791a454a3718387a184a154a140a1a9814381a0818031
private theorem box17503_6_gram758_checked : box17503_6_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram750_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram758_run (by decide +kernel)

def box17503_6_gram750 : Tree 11 := .split 12 0x51a454a1903151a454a1938153a891a851a891a451a4a981 1 8 (123295766157314) box17503_6_gram751 box17503_6_gram758
private theorem box17503_6_gram750_checked : box17503_6_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram746_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram750_run box17503_6_gram750_left_eq box17503_6_gram750_right_eq box17503_6_gram751_checked box17503_6_gram758_checked

def box17503_6_gram746 : Tree 11 := .split 6 0xa37191a4718387a184a1a031 8 10 (-120908491555489) box17503_6_gram747 box17503_6_gram750
theorem box17503_6_gram746_checked : box17503_6_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram704_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram746_run box17503_6_gram746_left_eq box17503_6_gram746_right_eq box17503_6_gram747_checked box17503_6_gram750_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
