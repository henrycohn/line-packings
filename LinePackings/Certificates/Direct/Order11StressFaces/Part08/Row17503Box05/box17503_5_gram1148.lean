module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram1148_run : box17503_5_gram1147_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1147_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1147_left

private def box17503_5_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1147_left 0 0 8 10 (-18046266511060) false).map Grid.toRows)
private def box17503_5_gram1148_left : Option (Grid 11) := box17503_5_gram1148_leftRows.map Grid.ofRows
private theorem box17503_5_gram1148_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1147_left 0 0 8 10 (-18046266511060) false = box17503_5_gram1148_left := by decide +kernel

private def box17503_5_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1147_left 0 0 8 10 (-18046266511060) true).map Grid.toRows)
private def box17503_5_gram1148_right : Option (Grid 11) := box17503_5_gram1148_rightRows.map Grid.ofRows
private theorem box17503_5_gram1148_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1147_left 0 0 8 10 (-18046266511060) true = box17503_5_gram1148_right := by decide +kernel

private theorem box17503_5_gram1149_run : box17503_5_gram1148_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1148_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1148_left

private def box17503_5_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1148_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1149_left : Option (Grid 11) := box17503_5_gram1149_leftRows.map Grid.ofRows
private theorem box17503_5_gram1149_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1148_left 0 0 1 8 (122614586246532) false = box17503_5_gram1149_left := by decide +kernel

private def box17503_5_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1148_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1149_right : Option (Grid 11) := box17503_5_gram1149_rightRows.map Grid.ofRows
private theorem box17503_5_gram1149_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1148_left 0 0 1 8 (122614586246532) true = box17503_5_gram1149_right := by decide +kernel

private def box17503_5_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1149_left.bind (run row17503Orientation.signs 8 0x9342938142a0324043104298a2859285403182a042a095804310a285918490844381904184a082a0a25050a891a440a1a0818031))).map Grid.toRows)
private def box17503_5_gram1150_run0 : Option (Grid 11) := box17503_5_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1150_run0_eq : (box17503_5_gram1149_left.bind (run row17503Orientation.signs 8 0x9342938142a0324043104298a2859285403182a042a095804310a285918490844381904184a082a0a25050a891a440a1a0818031)) = box17503_5_gram1150_run0 := by decide +kernel

private def box17503_5_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1150_run0.bind (run row17503Orientation.signs 8 0x9342938142a0324043104298a2859285403182a042a095804310a2859184908443819041))).map Grid.toRows)
private def box17503_5_gram1150_run8 : Option (Grid 11) := box17503_5_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1150_run8_eq : (box17503_5_gram1150_run0.bind (run row17503Orientation.signs 8 0x9342938142a0324043104298a2859285403182a042a095804310a2859184908443819041)) = box17503_5_gram1150_run8 := by decide +kernel

private def box17503_5_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1150_run8.bind (run row17503Orientation.signs 8 0x9342938142a0324043104298a2859285403182a0))).map Grid.toRows)
private def box17503_5_gram1150_run16 : Option (Grid 11) := box17503_5_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1150_run16_eq : (box17503_5_gram1150_run8.bind (run row17503Orientation.signs 8 0x9342938142a0324043104298a2859285403182a0)) = box17503_5_gram1150_run16 := by decide +kernel

private def box17503_5_gram1150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1150_run16.bind (run row17503Orientation.signs 2 0x93429381))).map Grid.toRows)
private def box17503_5_gram1150_run24 : Option (Grid 11) := box17503_5_gram1150_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1150_run24_eq : (box17503_5_gram1150_run16.bind (run row17503Orientation.signs 2 0x93429381)) = box17503_5_gram1150_run24 := by decide +kernel

private theorem box17503_5_gram1150_run : box17503_5_gram1149_left.bind (run row17503Orientation.signs 26 0x9342938142a0324043104298a2859285403182a042a095804310a285918490844381904184a082a0a25050a891a440a1a0818031) = box17503_5_gram1150_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9342938142a0324043104298a2859285403182a042a095804310a285918490844381904184a082a0a25050a891a440a1a0818031 box17503_5_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9342938142a0324043104298a2859285403182a042a095804310a2859184908443819041 box17503_5_gram1150_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9342938142a0324043104298a2859285403182a0 box17503_5_gram1150_run16_eq (box17503_5_gram1150_run24_eq)))

def box17503_5_gram1150 : Tree 11 := .close 26 0x9342938142a0324043104298a2859285403182a042a095804310a285918490844381904184a082a0a25050a891a440a1a0818031
private theorem box17503_5_gram1150_checked : box17503_5_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1149_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1150_run (by decide +kernel)

private def box17503_5_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1149_right.bind (run row17503Orientation.signs 8 0x903151a493819184518384a1a0818031))).map Grid.toRows)
private def box17503_5_gram1151_run0 : Option (Grid 11) := box17503_5_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1151_run0_eq : (box17503_5_gram1149_right.bind (run row17503Orientation.signs 8 0x903151a493819184518384a1a0818031)) = box17503_5_gram1151_run0 := by decide +kernel

private theorem box17503_5_gram1151_run : box17503_5_gram1149_right.bind (run row17503Orientation.signs 8 0x903151a493819184518384a1a0818031) = box17503_5_gram1151_run0 :=
  box17503_5_gram1151_run0_eq

private def box17503_5_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1151_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1151_left : Option (Grid 11) := box17503_5_gram1151_leftRows.map Grid.ofRows
private theorem box17503_5_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1151_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1151_left := by decide +kernel

private def box17503_5_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1151_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1151_right : Option (Grid 11) := box17503_5_gram1151_rightRows.map Grid.ofRows
private theorem box17503_5_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1151_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1151_right := by decide +kernel

private def box17503_5_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1151_left.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a09580918490844381a25151a850a884a140a1a081))).map Grid.toRows)
private def box17503_5_gram1152_run0 : Option (Grid 11) := box17503_5_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1152_run0_eq : (box17503_5_gram1151_left.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a09580918490844381a25151a850a884a140a1a081)) = box17503_5_gram1152_run0 := by decide +kernel

private def box17503_5_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1152_run0.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a095809184))).map Grid.toRows)
private def box17503_5_gram1152_run8 : Option (Grid 11) := box17503_5_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1152_run8_eq : (box17503_5_gram1152_run0.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a095809184)) = box17503_5_gram1152_run8 := by decide +kernel

private def box17503_5_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1152_run8.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a285))).map Grid.toRows)
private def box17503_5_gram1152_run16 : Option (Grid 11) := box17503_5_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1152_run16_eq : (box17503_5_gram1152_run8.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a285)) = box17503_5_gram1152_run16 := by decide +kernel

private def box17503_5_gram1152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1152_run16.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a0))).map Grid.toRows)
private def box17503_5_gram1152_run24 : Option (Grid 11) := box17503_5_gram1152_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1152_run24_eq : (box17503_5_gram1152_run16.bind (run row17503Orientation.signs 8 0x9062603232919381908192312130321091a421a4a982923182a0)) = box17503_5_gram1152_run24 := by decide +kernel

private def box17503_5_gram1152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1152_run24.bind (run row17503Orientation.signs 5 0x90626032329193819081))).map Grid.toRows)
private def box17503_5_gram1152_run32 : Option (Grid 11) := box17503_5_gram1152_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1152_run32_eq : (box17503_5_gram1152_run24.bind (run row17503Orientation.signs 5 0x90626032329193819081)) = box17503_5_gram1152_run32 := by decide +kernel

private theorem box17503_5_gram1152_run : box17503_5_gram1151_left.bind (run row17503Orientation.signs 37 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a09580918490844381a25151a850a884a140a1a081) = box17503_5_gram1152_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a09580918490844381a25151a850a884a140a1a081 box17503_5_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a095809184 box17503_5_gram1152_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a285 box17503_5_gram1152_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9062603232919381908192312130321091a421a4a982923182a0 box17503_5_gram1152_run24_eq (box17503_5_gram1152_run32_eq))))

def box17503_5_gram1152 : Tree 11 := .close 37 0x9062603232919381908192312130321091a421a4a982923182a042a021a032404298a285928582a0a28582a042a0a285a981938182a09580918490844381a25151a850a884a140a1a081
private theorem box17503_5_gram1152_checked : box17503_5_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1151_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1152_run (by decide +kernel)

private def box17503_5_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1151_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a050a193814381a251431051a851a4918484a154a140a1a041))).map Grid.toRows)
private def box17503_5_gram1153_run0 : Option (Grid 11) := box17503_5_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1153_run0_eq : (box17503_5_gram1151_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a050a193814381a251431051a851a4918484a154a140a1a041)) = box17503_5_gram1153_run0 := by decide +kernel

private def box17503_5_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1153_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a050a193814381a251))).map Grid.toRows)
private def box17503_5_gram1153_run8 : Option (Grid 11) := box17503_5_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1153_run8_eq : (box17503_5_gram1153_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a050a193814381a251)) = box17503_5_gram1153_run8 := by decide +kernel

private def box17503_5_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1153_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_5_gram1153_run16 : Option (Grid 11) := box17503_5_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1153_run16_eq : (box17503_5_gram1153_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_5_gram1153_run16 := by decide +kernel

private theorem box17503_5_gram1153_run : box17503_5_gram1151_right.bind (run row17503Orientation.signs 17 0x82a0a28582a0a28582a050a193814381a251431051a851a4918484a154a140a1a041) = box17503_5_gram1153_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a0a28582a0a28582a050a193814381a251431051a851a4918484a154a140a1a041 box17503_5_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a0a28582a0a28582a050a193814381a251 box17503_5_gram1153_run8_eq (box17503_5_gram1153_run16_eq))

private def box17503_5_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1153_run16 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1153_left : Option (Grid 11) := box17503_5_gram1153_leftRows.map Grid.ofRows
private theorem box17503_5_gram1153_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1153_run16 0 0 8 10 (-30814170640722) false = box17503_5_gram1153_left := by decide +kernel

private def box17503_5_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1153_run16 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1153_right : Option (Grid 11) := box17503_5_gram1153_rightRows.map Grid.ofRows
private theorem box17503_5_gram1153_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1153_run16 0 0 8 10 (-30814170640722) true = box17503_5_gram1153_right := by decide +kernel

private def box17503_5_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1153_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a981a98091a4a98290529285954354a121a053a851a850a8a285a381))).map Grid.toRows)
private def box17503_5_gram1154_run0 : Option (Grid 11) := box17503_5_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1154_run0_eq : (box17503_5_gram1153_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a981a98091a4a98290529285954354a121a053a851a850a8a285a381)) = box17503_5_gram1154_run0 := by decide +kernel

private def box17503_5_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1154_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a981a98091a4a98290529285))).map Grid.toRows)
private def box17503_5_gram1154_run8 : Option (Grid 11) := box17503_5_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1154_run8_eq : (box17503_5_gram1154_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a981a98091a4a98290529285)) = box17503_5_gram1154_run8 := by decide +kernel

private def box17503_5_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1154_run8.bind (run row17503Orientation.signs 3 0x8094905292a1))).map Grid.toRows)
private def box17503_5_gram1154_run16 : Option (Grid 11) := box17503_5_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1154_run16_eq : (box17503_5_gram1154_run8.bind (run row17503Orientation.signs 3 0x8094905292a1)) = box17503_5_gram1154_run16 := by decide +kernel

private theorem box17503_5_gram1154_run : box17503_5_gram1153_left.bind (run row17503Orientation.signs 19 0x8094905292a1a98191a4a981a98091a4a98290529285954354a121a053a851a850a8a285a381) = box17503_5_gram1154_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292a1a98191a4a981a98091a4a98290529285954354a121a053a851a850a8a285a381 box17503_5_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a1a98191a4a981a98091a4a98290529285 box17503_5_gram1154_run8_eq (box17503_5_gram1154_run16_eq))

def box17503_5_gram1154 : Tree 11 := .close 19 0x8094905292a1a98191a4a981a98091a4a98290529285954354a121a053a851a850a8a285a381
private theorem box17503_5_gram1154_checked : box17503_5_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1153_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1154_run (by decide +kernel)

private def box17503_5_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1153_right.bind (run row17503Orientation.signs 8 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a850a8a285918484a140a1a08182a0a380))).map Grid.toRows)
private def box17503_5_gram1155_run0 : Option (Grid 11) := box17503_5_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1155_run0_eq : (box17503_5_gram1153_right.bind (run row17503Orientation.signs 8 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a850a8a285918484a140a1a08182a0a380)) = box17503_5_gram1155_run0 := by decide +kernel

private def box17503_5_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1155_run0.bind (run row17503Orientation.signs 8 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a8))).map Grid.toRows)
private def box17503_5_gram1155_run8 : Option (Grid 11) := box17503_5_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1155_run8_eq : (box17503_5_gram1155_run0.bind (run row17503Orientation.signs 8 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a8)) = box17503_5_gram1155_run8 := by decide +kernel

private def box17503_5_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1155_run8.bind (run row17503Orientation.signs 8 0x80949052923191a49543a982958254a1a981))).map Grid.toRows)
private def box17503_5_gram1155_run16 : Option (Grid 11) := box17503_5_gram1155_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1155_run16_eq : (box17503_5_gram1155_run8.bind (run row17503Orientation.signs 8 0x80949052923191a49543a982958254a1a981)) = box17503_5_gram1155_run16 := by decide +kernel

private def box17503_5_gram1155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1155_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_5_gram1155_run24 : Option (Grid 11) := box17503_5_gram1155_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1155_run24_eq : (box17503_5_gram1155_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_5_gram1155_run24 := by decide +kernel

private theorem box17503_5_gram1155_run : box17503_5_gram1153_right.bind (run row17503Orientation.signs 25 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a850a8a285918484a140a1a08182a0a380) = box17503_5_gram1155_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a850a8a285918484a140a1a08182a0a380 box17503_5_gram1155_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a8 box17503_5_gram1155_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80949052923191a49543a982958254a1a981 box17503_5_gram1155_run16_eq (box17503_5_gram1155_run24_eq)))

def box17503_5_gram1155 : Tree 11 := .close 25 0x80949052923191a49543a982958254a1a98193814381923182a021a053a832a851a850a8a285918484a140a1a08182a0a380
private theorem box17503_5_gram1155_checked : box17503_5_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1153_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1155_run (by decide +kernel)

def box17503_5_gram1153 : Tree 11 := .split 17 0x82a0a28582a0a28582a050a193814381a251431051a851a4918484a154a140a1a041 8 10 (-30814170640722) box17503_5_gram1154 box17503_5_gram1155
private theorem box17503_5_gram1153_checked : box17503_5_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1151_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1153_run box17503_5_gram1153_left_eq box17503_5_gram1153_right_eq box17503_5_gram1154_checked box17503_5_gram1155_checked

def box17503_5_gram1151 : Tree 11 := .split 8 0x903151a493819184518384a1a0818031 1 10 (158493211937338) box17503_5_gram1152 box17503_5_gram1153
private theorem box17503_5_gram1151_checked : box17503_5_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1149_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1151_run box17503_5_gram1151_left_eq box17503_5_gram1151_right_eq box17503_5_gram1152_checked box17503_5_gram1153_checked

def box17503_5_gram1149 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram1150 box17503_5_gram1151
private theorem box17503_5_gram1149_checked : box17503_5_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1148_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1149_run box17503_5_gram1149_left_eq box17503_5_gram1149_right_eq box17503_5_gram1150_checked box17503_5_gram1151_checked

private def box17503_5_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1148_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083))).map Grid.toRows)
private def box17503_5_gram1156_run0 : Option (Grid 11) := box17503_5_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1156_run0_eq : (box17503_5_gram1148_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083)) = box17503_5_gram1156_run0 := by decide +kernel

private theorem box17503_5_gram1156_run : box17503_5_gram1148_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083) = box17503_5_gram1156_run0 :=
  box17503_5_gram1156_run0_eq

private def box17503_5_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1156_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1156_left : Option (Grid 11) := box17503_5_gram1156_leftRows.map Grid.ofRows
private theorem box17503_5_gram1156_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1156_run0 0 0 1 8 (122614586246532) false = box17503_5_gram1156_left := by decide +kernel

private def box17503_5_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1156_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1156_right : Option (Grid 11) := box17503_5_gram1156_rightRows.map Grid.ofRows
private theorem box17503_5_gram1156_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1156_run0 0 0 1 8 (122614586246532) true = box17503_5_gram1156_right := by decide +kernel

private def box17503_5_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1156_left.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0a180431050a8a9814381a08140818031))).map Grid.toRows)
private def box17503_5_gram1157_run0 : Option (Grid 11) := box17503_5_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1157_run0_eq : (box17503_5_gram1156_left.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0a180431050a8a9814381a08140818031)) = box17503_5_gram1157_run0 := by decide +kernel

private def box17503_5_gram1157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1157_run0.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0))).map Grid.toRows)
private def box17503_5_gram1157_run8 : Option (Grid 11) := box17503_5_gram1157_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1157_run8_eq : (box17503_5_gram1157_run0.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0)) = box17503_5_gram1157_run8 := by decide +kernel

private def box17503_5_gram1157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1157_run8.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4))).map Grid.toRows)
private def box17503_5_gram1157_run16 : Option (Grid 11) := box17503_5_gram1157_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1157_run16_eq : (box17503_5_gram1157_run8.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4)) = box17503_5_gram1157_run16 := by decide +kernel

private def box17503_5_gram1157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1157_run16.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0))).map Grid.toRows)
private def box17503_5_gram1157_run24 : Option (Grid 11) := box17503_5_gram1157_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1157_run24_eq : (box17503_5_gram1157_run16.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0)) = box17503_5_gram1157_run24 := by decide +kernel

private def box17503_5_gram1157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1157_run24.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041))).map Grid.toRows)
private def box17503_5_gram1157_run32 : Option (Grid 11) := box17503_5_gram1157_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1157_run32_eq : (box17503_5_gram1157_run24.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041)) = box17503_5_gram1157_run32 := by decide +kernel

private def box17503_5_gram1157_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1157_run32.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a84298))).map Grid.toRows)
private def box17503_5_gram1157_run40 : Option (Grid 11) := box17503_5_gram1157_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1157_run40_eq : (box17503_5_gram1157_run32.bind (run row17503Orientation.signs 8 0x90626032329121a0a290a180a940324021304310321093a84298)) = box17503_5_gram1157_run40 := by decide +kernel

private def box17503_5_gram1157_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1157_run40.bind (run row17503Orientation.signs 5 0x90626032329121a0a290))).map Grid.toRows)
private def box17503_5_gram1157_run48 : Option (Grid 11) := box17503_5_gram1157_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1157_run48_eq : (box17503_5_gram1157_run40.bind (run row17503Orientation.signs 5 0x90626032329121a0a290)) = box17503_5_gram1157_run48 := by decide +kernel

private theorem box17503_5_gram1157_run : box17503_5_gram1156_left.bind (run row17503Orientation.signs 53 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0a180431050a8a9814381a08140818031) = box17503_5_gram1157_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0a180431050a8a9814381a08140818031 box17503_5_gram1157_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0 box17503_5_gram1157_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4 box17503_5_gram1157_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0 box17503_5_gram1157_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041 box17503_5_gram1157_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x90626032329121a0a290a180a940324021304310321093a84298 box17503_5_gram1157_run40_eq (box17503_5_gram1157_run48_eq))))))

def box17503_5_gram1157 : Tree 11 := .close 53 0x90626032329121a0a290a180a940324021304310321093a8429891849084a94390624251a941a341a041904180419231403184a054a082a021a0a180a84021304310a210321051a851a4938491844381a041403184a054a021a0a180431050a8a9814381a08140818031
private theorem box17503_5_gram1157_checked : box17503_5_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1156_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1157_run (by decide +kernel)

private def box17503_5_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1156_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_5_gram1158_run0 : Option (Grid 11) := box17503_5_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1158_run0_eq : (box17503_5_gram1156_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_5_gram1158_run0 := by decide +kernel

private theorem box17503_5_gram1158_run : box17503_5_gram1156_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_5_gram1158_run0 :=
  box17503_5_gram1158_run0_eq

private def box17503_5_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1158_run0 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram1158_left : Option (Grid 11) := box17503_5_gram1158_leftRows.map Grid.ofRows
private theorem box17503_5_gram1158_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1158_run0 0 0 8 10 (-5278362381398) false = box17503_5_gram1158_left := by decide +kernel

private def box17503_5_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1158_run0 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram1158_right : Option (Grid 11) := box17503_5_gram1158_rightRows.map Grid.ofRows
private theorem box17503_5_gram1158_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1158_run0 0 0 8 10 (-5278362381398) true = box17503_5_gram1158_right := by decide +kernel

private def box17503_5_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1158_left.bind (run row17503Orientation.signs 6 0x51a4903154a8a28591849381))).map Grid.toRows)
private def box17503_5_gram1159_run0 : Option (Grid 11) := box17503_5_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1159_run0_eq : (box17503_5_gram1158_left.bind (run row17503Orientation.signs 6 0x51a4903154a8a28591849381)) = box17503_5_gram1159_run0 := by decide +kernel

private theorem box17503_5_gram1159_run : box17503_5_gram1158_left.bind (run row17503Orientation.signs 6 0x51a4903154a8a28591849381) = box17503_5_gram1159_run0 :=
  box17503_5_gram1159_run0_eq

private def box17503_5_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1159_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1159_left : Option (Grid 11) := box17503_5_gram1159_leftRows.map Grid.ofRows
private theorem box17503_5_gram1159_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1159_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1159_left := by decide +kernel

private def box17503_5_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1159_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1159_right : Option (Grid 11) := box17503_5_gram1159_rightRows.map Grid.ofRows
private theorem box17503_5_gram1159_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1159_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1159_right := by decide +kernel

private def box17503_5_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1159_left.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251425184a054a0431051a850a840a1a081))).map Grid.toRows)
private def box17503_5_gram1160_run0 : Option (Grid 11) := box17503_5_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1160_run0_eq : (box17503_5_gram1159_left.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251425184a054a0431051a850a840a1a081)) = box17503_5_gram1160_run0 := by decide +kernel

private def box17503_5_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1160_run0.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251))).map Grid.toRows)
private def box17503_5_gram1160_run8 : Option (Grid 11) := box17503_5_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1160_run8_eq : (box17503_5_gram1160_run0.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251)) = box17503_5_gram1160_run8 := by decide +kernel

private def box17503_5_gram1160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1160_run8.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580))).map Grid.toRows)
private def box17503_5_gram1160_run16 : Option (Grid 11) := box17503_5_gram1160_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1160_run16_eq : (box17503_5_gram1160_run8.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580)) = box17503_5_gram1160_run16 := by decide +kernel

private def box17503_5_gram1160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1160_run16.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a03240))).map Grid.toRows)
private def box17503_5_gram1160_run24 : Option (Grid 11) := box17503_5_gram1160_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1160_run24_eq : (box17503_5_gram1160_run16.bind (run row17503Orientation.signs 8 0x4210409821a4429390626032923142a021a03240)) = box17503_5_gram1160_run24 := by decide +kernel

private def box17503_5_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1160_run24.bind (run row17503Orientation.signs 2 0x42104098))).map Grid.toRows)
private def box17503_5_gram1160_run32 : Option (Grid 11) := box17503_5_gram1160_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1160_run32_eq : (box17503_5_gram1160_run24.bind (run row17503Orientation.signs 2 0x42104098)) = box17503_5_gram1160_run32 := by decide +kernel

private theorem box17503_5_gram1160_run : box17503_5_gram1159_left.bind (run row17503Orientation.signs 34 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251425184a054a0431051a850a840a1a081) = box17503_5_gram1160_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251425184a054a0431051a850a840a1a081 box17503_5_gram1160_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251 box17503_5_gram1160_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580 box17503_5_gram1160_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4210409821a4429390626032923142a021a03240 box17503_5_gram1160_run24_eq (box17503_5_gram1160_run32_eq))))

def box17503_5_gram1160 : Tree 11 := .close 34 0x4210409821a4429390626032923142a021a0324043104298a28592859381403182a09580425050a89184908454a150a14381a251425184a054a0431051a850a840a1a081
private theorem box17503_5_gram1160_checked : box17503_5_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1159_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1160_run (by decide +kernel)

private def box17503_5_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1159_right.bind (run row17503Orientation.signs 8 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1438184a0a380431051a851a440a1a041))).map Grid.toRows)
private def box17503_5_gram1161_run0 : Option (Grid 11) := box17503_5_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1161_run0_eq : (box17503_5_gram1159_right.bind (run row17503Orientation.signs 8 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1438184a0a380431051a851a440a1a041)) = box17503_5_gram1161_run0 := by decide +kernel

private def box17503_5_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1161_run0.bind (run row17503Orientation.signs 8 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1))).map Grid.toRows)
private def box17503_5_gram1161_run8 : Option (Grid 11) := box17503_5_gram1161_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1161_run8_eq : (box17503_5_gram1161_run0.bind (run row17503Orientation.signs 8 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1)) = box17503_5_gram1161_run8 := by decide +kernel

private def box17503_5_gram1161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1161_run8.bind (run row17503Orientation.signs 8 0x84308410431040989052923121a0324032a84298a2859285954393814251))).map Grid.toRows)
private def box17503_5_gram1161_run16 : Option (Grid 11) := box17503_5_gram1161_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1161_run16_eq : (box17503_5_gram1161_run8.bind (run row17503Orientation.signs 8 0x84308410431040989052923121a0324032a84298a2859285954393814251)) = box17503_5_gram1161_run16 := by decide +kernel

private def box17503_5_gram1161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1161_run16.bind (run row17503Orientation.signs 7 0x84308410431040989052923121a0))).map Grid.toRows)
private def box17503_5_gram1161_run24 : Option (Grid 11) := box17503_5_gram1161_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1161_run24_eq : (box17503_5_gram1161_run16.bind (run row17503Orientation.signs 7 0x84308410431040989052923121a0)) = box17503_5_gram1161_run24 := by decide +kernel

private theorem box17503_5_gram1161_run : box17503_5_gram1159_right.bind (run row17503Orientation.signs 31 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1438184a0a380431051a851a440a1a041) = box17503_5_gram1161_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1438184a0a380431051a851a440a1a041 box17503_5_gram1161_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1 box17503_5_gram1161_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x84308410431040989052923121a0324032a84298a2859285954393814251 box17503_5_gram1161_run16_eq (box17503_5_gram1161_run24_eq)))

def box17503_5_gram1161 : Tree 11 := .close 31 0x84308410431040989052923121a0324032a84298a285928595439381425182a0a250215053a850a8918454a150a1438184a0a380431051a851a440a1a041
private theorem box17503_5_gram1161_checked : box17503_5_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1159_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1161_run (by decide +kernel)

def box17503_5_gram1159 : Tree 11 := .split 6 0x51a4903154a8a28591849381 1 10 (158493211937338) box17503_5_gram1160 box17503_5_gram1161
private theorem box17503_5_gram1159_checked : box17503_5_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1158_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1159_run box17503_5_gram1159_left_eq box17503_5_gram1159_right_eq box17503_5_gram1160_checked box17503_5_gram1161_checked

private def box17503_5_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1158_right.bind (run row17503Orientation.signs 8 0x91844031431054a84398403184a043104398403184a0a285a9814381a08184a0a380))).map Grid.toRows)
private def box17503_5_gram1162_run0 : Option (Grid 11) := box17503_5_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1162_run0_eq : (box17503_5_gram1158_right.bind (run row17503Orientation.signs 8 0x91844031431054a84398403184a043104398403184a0a285a9814381a08184a0a380)) = box17503_5_gram1162_run0 := by decide +kernel

private def box17503_5_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1162_run0.bind (run row17503Orientation.signs 8 0x91844031431054a84398403184a043104398))).map Grid.toRows)
private def box17503_5_gram1162_run8 : Option (Grid 11) := box17503_5_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1162_run8_eq : (box17503_5_gram1162_run0.bind (run row17503Orientation.signs 8 0x91844031431054a84398403184a043104398)) = box17503_5_gram1162_run8 := by decide +kernel

private def box17503_5_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1162_run8.bind (run row17503Orientation.signs 1 0x9184))).map Grid.toRows)
private def box17503_5_gram1162_run16 : Option (Grid 11) := box17503_5_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1162_run16_eq : (box17503_5_gram1162_run8.bind (run row17503Orientation.signs 1 0x9184)) = box17503_5_gram1162_run16 := by decide +kernel

private theorem box17503_5_gram1162_run : box17503_5_gram1158_right.bind (run row17503Orientation.signs 17 0x91844031431054a84398403184a043104398403184a0a285a9814381a08184a0a380) = box17503_5_gram1162_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91844031431054a84398403184a043104398403184a0a285a9814381a08184a0a380 box17503_5_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91844031431054a84398403184a043104398 box17503_5_gram1162_run8_eq (box17503_5_gram1162_run16_eq))

private def box17503_5_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1162_run16 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1162_left : Option (Grid 11) := box17503_5_gram1162_leftRows.map Grid.ofRows
private theorem box17503_5_gram1162_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1162_run16 0 0 1 10 (158493211937338) false = box17503_5_gram1162_left := by decide +kernel

private def box17503_5_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1162_run16 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1162_right : Option (Grid 11) := box17503_5_gram1162_rightRows.map Grid.ofRows
private theorem box17503_5_gram1162_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1162_run16 0 0 1 10 (158493211937338) true = box17503_5_gram1162_right := by decide +kernel

private def box17503_5_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1162_left.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3a943a9819381a081a941a34140314310))).map Grid.toRows)
private def box17503_5_gram1163_run0 : Option (Grid 11) := box17503_5_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1163_run0_eq : (box17503_5_gram1162_left.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3a943a9819381a081a941a34140314310)) = box17503_5_gram1163_run0 := by decide +kernel

private def box17503_5_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1163_run0.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3))).map Grid.toRows)
private def box17503_5_gram1163_run8 : Option (Grid 11) := box17503_5_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1163_run8_eq : (box17503_5_gram1163_run0.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3)) = box17503_5_gram1163_run8 := by decide +kernel

private def box17503_5_gram1163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1163_run8.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0))).map Grid.toRows)
private def box17503_5_gram1163_run16 : Option (Grid 11) := box17503_5_gram1163_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1163_run16_eq : (box17503_5_gram1163_run8.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0)) = box17503_5_gram1163_run16 := by decide +kernel

private def box17503_5_gram1163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1163_run16.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296))).map Grid.toRows)
private def box17503_5_gram1163_run24 : Option (Grid 11) := box17503_5_gram1163_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1163_run24_eq : (box17503_5_gram1163_run16.bind (run row17503Orientation.signs 8 0x609260729062729192319031972132a02130321093a870a87296)) = box17503_5_gram1163_run24 := by decide +kernel

private def box17503_5_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1163_run24.bind (run row17503Orientation.signs 5 0x60926072906272919231))).map Grid.toRows)
private def box17503_5_gram1163_run32 : Option (Grid 11) := box17503_5_gram1163_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1163_run32_eq : (box17503_5_gram1163_run24.bind (run row17503Orientation.signs 5 0x60926072906272919231)) = box17503_5_gram1163_run32 := by decide +kernel

private theorem box17503_5_gram1163_run : box17503_5_gram1162_left.bind (run row17503Orientation.signs 37 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3a943a9819381a081a941a34140314310) = box17503_5_gram1163_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3a943a9819381a081a941a34140314310 box17503_5_gram1163_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3 box17503_5_gram1163_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0 box17503_5_gram1163_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x609260729062729192319031972132a02130321093a870a87296 box17503_5_gram1163_run24_eq (box17503_5_gram1163_run32_eq))))

def box17503_5_gram1163 : Tree 11 := .close 37 0x609260729062729192319031972132a02130321093a870a87296918487a3a9439781a251923184a021a0a380a840a310431093a851a851a487a3a943a9819381a081a941a34140314310
private theorem box17503_5_gram1163_checked : box17503_5_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1162_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1163_run (by decide +kernel)

private def box17503_5_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1162_right.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a853a851a850a851a49381a941a341a041))).map Grid.toRows)
private def box17503_5_gram1164_run0 : Option (Grid 11) := box17503_5_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1164_run0_eq : (box17503_5_gram1162_right.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a853a851a850a851a49381a941a341a041)) = box17503_5_gram1164_run0 := by decide +kernel

private def box17503_5_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1164_run0.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a8))).map Grid.toRows)
private def box17503_5_gram1164_run8 : Option (Grid 11) := box17503_5_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1164_run8_eq : (box17503_5_gram1164_run0.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a8)) = box17503_5_gram1164_run8 := by decide +kernel

private def box17503_5_gram1164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1164_run8.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a943))).map Grid.toRows)
private def box17503_5_gram1164_run16 : Option (Grid 11) := box17503_5_gram1164_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1164_run16_eq : (box17503_5_gram1164_run8.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a943)) = box17503_5_gram1164_run16 := by decide +kernel

private def box17503_5_gram1164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1164_run16.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a8))).map Grid.toRows)
private def box17503_5_gram1164_run24 : Option (Grid 11) := box17503_5_gram1164_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1164_run24_eq : (box17503_5_gram1164_run16.bind (run row17503Orientation.signs 8 0x907660546592609250929062958192319031403154a03240213093a8)) = box17503_5_gram1164_run24 := by decide +kernel

private def box17503_5_gram1164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1164_run24.bind (run row17503Orientation.signs 6 0x907660546592609250929062))).map Grid.toRows)
private def box17503_5_gram1164_run32 : Option (Grid 11) := box17503_5_gram1164_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1164_run32_eq : (box17503_5_gram1164_run24.bind (run row17503Orientation.signs 6 0x907660546592609250929062)) = box17503_5_gram1164_run32 := by decide +kernel

private theorem box17503_5_gram1164_run : box17503_5_gram1162_right.bind (run row17503Orientation.signs 38 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a853a851a850a851a49381a941a341a041) = box17503_5_gram1164_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a853a851a850a851a49381a941a341a041 box17503_5_gram1164_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a8 box17503_5_gram1164_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a943 box17503_5_gram1164_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x907660546592609250929062958192319031403154a03240213093a8 box17503_5_gram1164_run24_eq (box17503_5_gram1164_run32_eq))))

def box17503_5_gram1164 : Tree 11 := .close 38 0x907660546592609250929062958192319031403154a03240213093a870a843984298328550a4918487a3a9434251923184a082a0a251a380431095a853a851a850a851a49381a941a341a041
private theorem box17503_5_gram1164_checked : box17503_5_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1162_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1164_run (by decide +kernel)

def box17503_5_gram1162 : Tree 11 := .split 17 0x91844031431054a84398403184a043104398403184a0a285a9814381a08184a0a380 1 10 (158493211937338) box17503_5_gram1163 box17503_5_gram1164
private theorem box17503_5_gram1162_checked : box17503_5_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1158_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1162_run box17503_5_gram1162_left_eq box17503_5_gram1162_right_eq box17503_5_gram1163_checked box17503_5_gram1164_checked

def box17503_5_gram1158 : Tree 11 := .split 2 0xa0818031 8 10 (-5278362381398) box17503_5_gram1159 box17503_5_gram1162
private theorem box17503_5_gram1158_checked : box17503_5_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1156_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1158_run box17503_5_gram1158_left_eq box17503_5_gram1158_right_eq box17503_5_gram1159_checked box17503_5_gram1162_checked

def box17503_5_gram1156 : Tree 11 := .split 5 0x84a040a1a081a285a083 1 8 (122614586246532) box17503_5_gram1157 box17503_5_gram1158
private theorem box17503_5_gram1156_checked : box17503_5_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1148_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1156_run box17503_5_gram1156_left_eq box17503_5_gram1156_right_eq box17503_5_gram1157_checked box17503_5_gram1158_checked

def box17503_5_gram1148 : Tree 11 := .split 0 0x0 8 10 (-18046266511060) box17503_5_gram1149 box17503_5_gram1156
theorem box17503_5_gram1148_checked : box17503_5_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1147_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1148_run box17503_5_gram1148_left_eq box17503_5_gram1148_right_eq box17503_5_gram1149_checked box17503_5_gram1156_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
