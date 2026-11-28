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
private def box17503_5_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram410_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram422_run0 : Option (Grid 11) := box17503_5_gram422_run0Rows.map Grid.ofRows
private theorem box17503_5_gram422_run0_eq : (box17503_5_gram410_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram422_run0 := by decide +kernel

private theorem box17503_5_gram422_run : box17503_5_gram410_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram422_run0 :=
  box17503_5_gram422_run0_eq

private def box17503_5_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram422_run0 0 0 1 10 (171261116067000) false).map Grid.toRows)
private def box17503_5_gram422_left : Option (Grid 11) := box17503_5_gram422_leftRows.map Grid.ofRows
private theorem box17503_5_gram422_left_eq : splitChild? row17503Orientation.signs box17503_5_gram422_run0 0 0 1 10 (171261116067000) false = box17503_5_gram422_left := by decide +kernel

private def box17503_5_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram422_run0 0 0 1 10 (171261116067000) true).map Grid.toRows)
private def box17503_5_gram422_right : Option (Grid 11) := box17503_5_gram422_rightRows.map Grid.ofRows
private theorem box17503_5_gram422_right_eq : splitChild? row17503Orientation.signs box17503_5_gram422_run0 0 0 1 10 (171261116067000) true = box17503_5_gram422_right := by decide +kernel

private def box17503_5_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram422_left.bind (run row17503Orientation.signs 3 0x51a454a151a4))).map Grid.toRows)
private def box17503_5_gram423_run0 : Option (Grid 11) := box17503_5_gram423_run0Rows.map Grid.ofRows
private theorem box17503_5_gram423_run0_eq : (box17503_5_gram422_left.bind (run row17503Orientation.signs 3 0x51a454a151a4)) = box17503_5_gram423_run0 := by decide +kernel

private theorem box17503_5_gram423_run : box17503_5_gram422_left.bind (run row17503Orientation.signs 3 0x51a454a151a4) = box17503_5_gram423_run0 :=
  box17503_5_gram423_run0_eq

private def box17503_5_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram423_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram423_left : Option (Grid 11) := box17503_5_gram423_leftRows.map Grid.ofRows
private theorem box17503_5_gram423_left_eq : splitChild? row17503Orientation.signs box17503_5_gram423_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram423_left := by decide +kernel

private def box17503_5_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram423_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram423_right : Option (Grid 11) := box17503_5_gram423_rightRows.map Grid.ofRows
private theorem box17503_5_gram423_right_eq : splitChild? row17503Orientation.signs box17503_5_gram423_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram423_right := by decide +kernel

private def box17503_5_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram423_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1))).map Grid.toRows)
private def box17503_5_gram424_run0 : Option (Grid 11) := box17503_5_gram424_run0Rows.map Grid.ofRows
private theorem box17503_5_gram424_run0_eq : (box17503_5_gram423_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1)) = box17503_5_gram424_run0 := by decide +kernel

private theorem box17503_5_gram424_run : box17503_5_gram423_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1) = box17503_5_gram424_run0 :=
  box17503_5_gram424_run0_eq

private def box17503_5_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram424_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram424_left : Option (Grid 11) := box17503_5_gram424_leftRows.map Grid.ofRows
private theorem box17503_5_gram424_left_eq : splitChild? row17503Orientation.signs box17503_5_gram424_run0 0 0 1 8 (73159694193337) false = box17503_5_gram424_left := by decide +kernel

private def box17503_5_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram424_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram424_right : Option (Grid 11) := box17503_5_gram424_rightRows.map Grid.ofRows
private theorem box17503_5_gram424_right_eq : splitChild? row17503Orientation.signs box17503_5_gram424_run0 0 0 1 8 (73159694193337) true = box17503_5_gram424_right := by decide +kernel

private def box17503_5_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram424_left.bind (run row17503Orientation.signs 8 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8a081a04142104081218084a190418031))).map Grid.toRows)
private def box17503_5_gram425_run0 : Option (Grid 11) := box17503_5_gram425_run0Rows.map Grid.ofRows
private theorem box17503_5_gram425_run0_eq : (box17503_5_gram424_left.bind (run row17503Orientation.signs 8 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8a081a04142104081218084a190418031)) = box17503_5_gram425_run0 := by decide +kernel

private def box17503_5_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram425_run0.bind (run row17503Orientation.signs 8 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8))).map Grid.toRows)
private def box17503_5_gram425_run8 : Option (Grid 11) := box17503_5_gram425_run8Rows.map Grid.ofRows
private theorem box17503_5_gram425_run8_eq : (box17503_5_gram425_run0.bind (run row17503Orientation.signs 8 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8)) = box17503_5_gram425_run8 := by decide +kernel

private def box17503_5_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram425_run8.bind (run row17503Orientation.signs 8 0x642042966094608486929052928182a09580648042806420a28592a4))).map Grid.toRows)
private def box17503_5_gram425_run16 : Option (Grid 11) := box17503_5_gram425_run16Rows.map Grid.ofRows
private theorem box17503_5_gram425_run16_eq : (box17503_5_gram425_run8.bind (run row17503Orientation.signs 8 0x642042966094608486929052928182a09580648042806420a28592a4)) = box17503_5_gram425_run16 := by decide +kernel

private def box17503_5_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram425_run16.bind (run row17503Orientation.signs 6 0x642042966094608486929052))).map Grid.toRows)
private def box17503_5_gram425_run24 : Option (Grid 11) := box17503_5_gram425_run24Rows.map Grid.ofRows
private theorem box17503_5_gram425_run24_eq : (box17503_5_gram425_run16.bind (run row17503Orientation.signs 6 0x642042966094608486929052)) = box17503_5_gram425_run24 := by decide +kernel

private theorem box17503_5_gram425_run : box17503_5_gram424_left.bind (run row17503Orientation.signs 30 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8a081a04142104081218084a190418031) = box17503_5_gram425_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8a081a04142104081218084a190418031 box17503_5_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8 box17503_5_gram425_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x642042966094608486929052928182a09580648042806420a28592a4 box17503_5_gram425_run16_eq (box17503_5_gram425_run24_eq)))

def box17503_5_gram425 : Tree 11 := .close 30 0x642042966094608486929052928182a09580648042806420a28592a48254605242819081408184a0a98050a8a081a04142104081218084a190418031
private theorem box17503_5_gram425_checked : box17503_5_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram424_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram425_run (by decide +kernel)

private def box17503_5_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram424_right.bind (run row17503Orientation.signs 8 0x823132102180a2858231321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_5_gram426_run0 : Option (Grid 11) := box17503_5_gram426_run0Rows.map Grid.ofRows
private theorem box17503_5_gram426_run0_eq : (box17503_5_gram424_right.bind (run row17503Orientation.signs 8 0x823132102180a2858231321040819041218091a484a1a98140818031)) = box17503_5_gram426_run0 := by decide +kernel

private def box17503_5_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram426_run0.bind (run row17503Orientation.signs 6 0x823132102180a28582313210))).map Grid.toRows)
private def box17503_5_gram426_run8 : Option (Grid 11) := box17503_5_gram426_run8Rows.map Grid.ofRows
private theorem box17503_5_gram426_run8_eq : (box17503_5_gram426_run0.bind (run row17503Orientation.signs 6 0x823132102180a28582313210)) = box17503_5_gram426_run8 := by decide +kernel

private theorem box17503_5_gram426_run : box17503_5_gram424_right.bind (run row17503Orientation.signs 14 0x823132102180a2858231321040819041218091a484a1a98140818031) = box17503_5_gram426_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x823132102180a2858231321040819041218091a484a1a98140818031 box17503_5_gram426_run0_eq (box17503_5_gram426_run8_eq)

private def box17503_5_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram426_run8 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram426_left : Option (Grid 11) := box17503_5_gram426_leftRows.map Grid.ofRows
private theorem box17503_5_gram426_left_eq : splitChild? row17503Orientation.signs box17503_5_gram426_run8 0 0 1 10 (158493211937338) false = box17503_5_gram426_left := by decide +kernel

private def box17503_5_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram426_run8 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram426_right : Option (Grid 11) := box17503_5_gram426_rightRows.map Grid.ofRows
private theorem box17503_5_gram426_right_eq : splitChild? row17503Orientation.signs box17503_5_gram426_run8 0 0 1 10 (158493211937338) true = box17503_5_gram426_right := by decide +kernel

private def box17503_5_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram426_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859052928182a0958050a892a1a0819081a041))).map Grid.toRows)
private def box17503_5_gram427_run0 : Option (Grid 11) := box17503_5_gram427_run0Rows.map Grid.ofRows
private theorem box17503_5_gram427_run0_eq : (box17503_5_gram426_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859052928182a0958050a892a1a0819081a041)) = box17503_5_gram427_run0 := by decide +kernel

private def box17503_5_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram427_run0.bind (run row17503Orientation.signs 7 0xa92191802180a940a920a2859052))).map Grid.toRows)
private def box17503_5_gram427_run8 : Option (Grid 11) := box17503_5_gram427_run8Rows.map Grid.ofRows
private theorem box17503_5_gram427_run8_eq : (box17503_5_gram427_run0.bind (run row17503Orientation.signs 7 0xa92191802180a940a920a2859052)) = box17503_5_gram427_run8 := by decide +kernel

private theorem box17503_5_gram427_run : box17503_5_gram426_left.bind (run row17503Orientation.signs 15 0xa92191802180a940a920a2859052928182a0958050a892a1a0819081a041) = box17503_5_gram427_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa92191802180a940a920a2859052928182a0958050a892a1a0819081a041 box17503_5_gram427_run0_eq (box17503_5_gram427_run8_eq)

def box17503_5_gram427 : Tree 11 := .close 15 0xa92191802180a940a920a2859052928182a0958050a892a1a0819081a041
private theorem box17503_5_gram427_checked : box17503_5_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram426_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram427_run (by decide +kernel)

private def box17503_5_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram426_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a28551a484a154a19081a0418231a3212180))).map Grid.toRows)
private def box17503_5_gram428_run0 : Option (Grid 11) := box17503_5_gram428_run0Rows.map Grid.ofRows
private theorem box17503_5_gram428_run0_eq : (box17503_5_gram426_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a28551a484a154a19081a0418231a3212180)) = box17503_5_gram428_run0 := by decide +kernel

private def box17503_5_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram428_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a285))).map Grid.toRows)
private def box17503_5_gram428_run8 : Option (Grid 11) := box17503_5_gram428_run8Rows.map Grid.ofRows
private theorem box17503_5_gram428_run8_eq : (box17503_5_gram428_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a285)) = box17503_5_gram428_run8 := by decide +kernel

private def box17503_5_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram428_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231))).map Grid.toRows)
private def box17503_5_gram428_run16 : Option (Grid 11) := box17503_5_gram428_run16Rows.map Grid.ofRows
private theorem box17503_5_gram428_run16_eq : (box17503_5_gram428_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231)) = box17503_5_gram428_run16 := by decide +kernel

private def box17503_5_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram428_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a285))).map Grid.toRows)
private def box17503_5_gram428_run24 : Option (Grid 11) := box17503_5_gram428_run24Rows.map Grid.ofRows
private theorem box17503_5_gram428_run24_eq : (box17503_5_gram428_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a285)) = box17503_5_gram428_run24 := by decide +kernel

private def box17503_5_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram428_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a9418231918021803210))).map Grid.toRows)
private def box17503_5_gram428_run32 : Option (Grid 11) := box17503_5_gram428_run32Rows.map Grid.ofRows
private theorem box17503_5_gram428_run32_eq : (box17503_5_gram428_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a9418231918021803210)) = box17503_5_gram428_run32 := by decide +kernel

private def box17503_5_gram428_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram428_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a321918021803210))).map Grid.toRows)
private def box17503_5_gram428_run40 : Option (Grid 11) := box17503_5_gram428_run40Rows.map Grid.ofRows
private theorem box17503_5_gram428_run40_eq : (box17503_5_gram428_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231a321918021803210)) = box17503_5_gram428_run40 := by decide +kernel

private def box17503_5_gram428_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram428_run40.bind (run row17503Orientation.signs 4 0x312032a921a9a285))).map Grid.toRows)
private def box17503_5_gram428_run48 : Option (Grid 11) := box17503_5_gram428_run48Rows.map Grid.ofRows
private theorem box17503_5_gram428_run48_eq : (box17503_5_gram428_run40.bind (run row17503Orientation.signs 4 0x312032a921a9a285)) = box17503_5_gram428_run48 := by decide +kernel

private theorem box17503_5_gram428_run : box17503_5_gram426_right.bind (run row17503Orientation.signs 52 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a28551a484a154a19081a0418231a3212180) = box17503_5_gram428_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a28551a484a154a19081a0418231a3212180 box17503_5_gram428_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a285 box17503_5_gram428_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231 box17503_5_gram428_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a285 box17503_5_gram428_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a9418231918021803210 box17503_5_gram428_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a28591a49381a9418231a321918021803210 box17503_5_gram428_run40_eq (box17503_5_gram428_run48_eq))))))

def box17503_5_gram428 : Tree 11 := .close 52 0x312032a921a9a28591a49381a9418231a32191802180321091a4905292a1a941823191802180321050a895a3905292a19381a04150a8a28591a495a3504354a19381438140818231a321a9802180321053a891a851a8a28551a484a154a19081a0418231a3212180
private theorem box17503_5_gram428_checked : box17503_5_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram426_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram428_run (by decide +kernel)

def box17503_5_gram426 : Tree 11 := .split 14 0x823132102180a2858231321040819041218091a484a1a98140818031 1 10 (158493211937338) box17503_5_gram427 box17503_5_gram428
private theorem box17503_5_gram426_checked : box17503_5_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram424_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram426_run box17503_5_gram426_left_eq box17503_5_gram426_right_eq box17503_5_gram427_checked box17503_5_gram428_checked

def box17503_5_gram424 : Tree 11 := .split 6 0x91a4a981408182a591a484a1 1 8 (73159694193337) box17503_5_gram425 box17503_5_gram426
private theorem box17503_5_gram424_checked : box17503_5_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram423_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram424_run box17503_5_gram424_left_eq box17503_5_gram424_right_eq box17503_5_gram425_checked box17503_5_gram426_checked

private theorem box17503_5_gram429_run : box17503_5_gram423_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram423_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram423_right

private def box17503_5_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram423_right 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram429_left : Option (Grid 11) := box17503_5_gram429_leftRows.map Grid.ofRows
private theorem box17503_5_gram429_left_eq : splitChild? row17503Orientation.signs box17503_5_gram423_right 0 0 1 8 (73159694193337) false = box17503_5_gram429_left := by decide +kernel

private def box17503_5_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram423_right 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram429_right : Option (Grid 11) := box17503_5_gram429_rightRows.map Grid.ofRows
private theorem box17503_5_gram429_right_eq : splitChild? row17503Orientation.signs box17503_5_gram423_right 0 0 1 8 (73159694193337) true = box17503_5_gram429_right := by decide +kernel

private def box17503_5_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram429_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250431050a891a440a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram430_run0 : Option (Grid 11) := box17503_5_gram430_run0Rows.map Grid.ofRows
private theorem box17503_5_gram430_run0_eq : (box17503_5_gram429_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250431050a891a440a1a381a0818031)) = box17503_5_gram430_run0 := by decide +kernel

private def box17503_5_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram430_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0))).map Grid.toRows)
private def box17503_5_gram430_run8 : Option (Grid 11) := box17503_5_gram430_run8Rows.map Grid.ofRows
private theorem box17503_5_gram430_run8_eq : (box17503_5_gram430_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0)) = box17503_5_gram430_run8 := by decide +kernel

private def box17503_5_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram430_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285))).map Grid.toRows)
private def box17503_5_gram430_run16 : Option (Grid 11) := box17503_5_gram430_run16Rows.map Grid.ofRows
private theorem box17503_5_gram430_run16_eq : (box17503_5_gram430_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285)) = box17503_5_gram430_run16 := by decide +kernel

private def box17503_5_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram430_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram430_run24 : Option (Grid 11) := box17503_5_gram430_run24Rows.map Grid.ofRows
private theorem box17503_5_gram430_run24_eq : (box17503_5_gram430_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram430_run24 := by decide +kernel

private theorem box17503_5_gram430_run : box17503_5_gram429_left.bind (run row17503Orientation.signs 25 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250431050a891a440a1a381a0818031) = box17503_5_gram430_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250431050a891a440a1a381a0818031 box17503_5_gram430_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0 box17503_5_gram430_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292819081923182a032a021a09580a285 box17503_5_gram430_run16_eq (box17503_5_gram430_run24_eq)))

def box17503_5_gram430 : Tree 11 := .close 25 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250431050a891a440a1a381a0818031
private theorem box17503_5_gram430_checked : box17503_5_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram429_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram430_run (by decide +kernel)

private def box17503_5_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram429_right.bind (run row17503Orientation.signs 5 0x9041408191a484a18031))).map Grid.toRows)
private def box17503_5_gram431_run0 : Option (Grid 11) := box17503_5_gram431_run0Rows.map Grid.ofRows
private theorem box17503_5_gram431_run0_eq : (box17503_5_gram429_right.bind (run row17503Orientation.signs 5 0x9041408191a484a18031)) = box17503_5_gram431_run0 := by decide +kernel

private theorem box17503_5_gram431_run : box17503_5_gram429_right.bind (run row17503Orientation.signs 5 0x9041408191a484a18031) = box17503_5_gram431_run0 :=
  box17503_5_gram431_run0_eq

private def box17503_5_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram431_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram431_left : Option (Grid 11) := box17503_5_gram431_leftRows.map Grid.ofRows
private theorem box17503_5_gram431_left_eq : splitChild? row17503Orientation.signs box17503_5_gram431_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram431_left := by decide +kernel

private def box17503_5_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram431_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram431_right : Option (Grid 11) := box17503_5_gram431_rightRows.map Grid.ofRows
private theorem box17503_5_gram431_right_eq : splitChild? row17503Orientation.signs box17503_5_gram431_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram431_right := by decide +kernel

private def box17503_5_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram431_left.bind (run row17503Orientation.signs 8 0x93819081918484a06052408184a050a8a081a0414081904182a591a484a1a981))).map Grid.toRows)
private def box17503_5_gram432_run0 : Option (Grid 11) := box17503_5_gram432_run0Rows.map Grid.ofRows
private theorem box17503_5_gram432_run0_eq : (box17503_5_gram431_left.bind (run row17503Orientation.signs 8 0x93819081918484a06052408184a050a8a081a0414081904182a591a484a1a981)) = box17503_5_gram432_run0 := by decide +kernel

private def box17503_5_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram432_run0.bind (run row17503Orientation.signs 8 0x93819081918484a06052408184a050a8))).map Grid.toRows)
private def box17503_5_gram432_run8 : Option (Grid 11) := box17503_5_gram432_run8Rows.map Grid.ofRows
private theorem box17503_5_gram432_run8_eq : (box17503_5_gram432_run0.bind (run row17503Orientation.signs 8 0x93819081918484a06052408184a050a8)) = box17503_5_gram432_run8 := by decide +kernel

private theorem box17503_5_gram432_run : box17503_5_gram431_left.bind (run row17503Orientation.signs 16 0x93819081918484a06052408184a050a8a081a0414081904182a591a484a1a981) = box17503_5_gram432_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93819081918484a06052408184a050a8a081a0414081904182a591a484a1a981 box17503_5_gram432_run0_eq (box17503_5_gram432_run8_eq)

private def box17503_5_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram432_run8 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram432_left : Option (Grid 11) := box17503_5_gram432_leftRows.map Grid.ofRows
private theorem box17503_5_gram432_left_eq : splitChild? row17503Orientation.signs box17503_5_gram432_run8 0 0 1 10 (158493211937338) false = box17503_5_gram432_left := by decide +kernel

private def box17503_5_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram432_run8 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram432_right : Option (Grid 11) := box17503_5_gram432_rightRows.map Grid.ofRows
private theorem box17503_5_gram432_right_eq : splitChild? row17503Orientation.signs box17503_5_gram432_run8 0 0 1 10 (158493211937338) true = box17503_5_gram432_right := by decide +kernel

private def box17503_5_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram432_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a082a0a9802180a250215051a850a8a081))).map Grid.toRows)
private def box17503_5_gram433_run0 : Option (Grid 11) := box17503_5_gram433_run0Rows.map Grid.ofRows
private theorem box17503_5_gram433_run0_eq : (box17503_5_gram432_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a082a0a9802180a250215051a850a8a081)) = box17503_5_gram433_run0 := by decide +kernel

private def box17503_5_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram433_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a0))).map Grid.toRows)
private def box17503_5_gram433_run8 : Option (Grid 11) := box17503_5_gram433_run8Rows.map Grid.ofRows
private theorem box17503_5_gram433_run8_eq : (box17503_5_gram433_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a0)) = box17503_5_gram433_run8 := by decide +kernel

private def box17503_5_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram433_run8.bind (run row17503Orientation.signs 6 0x92a1a291a9212180a9408210))).map Grid.toRows)
private def box17503_5_gram433_run16 : Option (Grid 11) := box17503_5_gram433_run16Rows.map Grid.ofRows
private theorem box17503_5_gram433_run16_eq : (box17503_5_gram433_run8.bind (run row17503Orientation.signs 6 0x92a1a291a9212180a9408210)) = box17503_5_gram433_run16 := by decide +kernel

private theorem box17503_5_gram433_run : box17503_5_gram432_left.bind (run row17503Orientation.signs 22 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a082a0a9802180a250215051a850a8a081) = box17503_5_gram433_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a082a0a9802180a250215051a850a8a081 box17503_5_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a0 box17503_5_gram433_run8_eq (box17503_5_gram433_run16_eq))

def box17503_5_gram433 : Tree 11 := .close 22 0x92a1a291a9212180a940821021a9a28591849084906292a1408184a082a0a9802180a250215051a850a8a081
private theorem box17503_5_gram433_checked : box17503_5_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram433_run (by decide +kernel)

private def box17503_5_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram432_right.bind (run row17503Orientation.signs 8 0x809490a2905292812180a2859285954354a1438184a082a0a980a250215053a851a850a8a381a041))).map Grid.toRows)
private def box17503_5_gram434_run0 : Option (Grid 11) := box17503_5_gram434_run0Rows.map Grid.ofRows
private theorem box17503_5_gram434_run0_eq : (box17503_5_gram432_right.bind (run row17503Orientation.signs 8 0x809490a2905292812180a2859285954354a1438184a082a0a980a250215053a851a850a8a381a041)) = box17503_5_gram434_run0 := by decide +kernel

private def box17503_5_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram434_run0.bind (run row17503Orientation.signs 8 0x809490a2905292812180a2859285954354a1438184a082a0))).map Grid.toRows)
private def box17503_5_gram434_run8 : Option (Grid 11) := box17503_5_gram434_run8Rows.map Grid.ofRows
private theorem box17503_5_gram434_run8_eq : (box17503_5_gram434_run0.bind (run row17503Orientation.signs 8 0x809490a2905292812180a2859285954354a1438184a082a0)) = box17503_5_gram434_run8 := by decide +kernel

private def box17503_5_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram434_run8.bind (run row17503Orientation.signs 4 0x809490a290529281))).map Grid.toRows)
private def box17503_5_gram434_run16 : Option (Grid 11) := box17503_5_gram434_run16Rows.map Grid.ofRows
private theorem box17503_5_gram434_run16_eq : (box17503_5_gram434_run8.bind (run row17503Orientation.signs 4 0x809490a290529281)) = box17503_5_gram434_run16 := by decide +kernel

private theorem box17503_5_gram434_run : box17503_5_gram432_right.bind (run row17503Orientation.signs 20 0x809490a2905292812180a2859285954354a1438184a082a0a980a250215053a851a850a8a381a041) = box17503_5_gram434_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292812180a2859285954354a1438184a082a0a980a250215053a851a850a8a381a041 box17503_5_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292812180a2859285954354a1438184a082a0 box17503_5_gram434_run8_eq (box17503_5_gram434_run16_eq))

def box17503_5_gram434 : Tree 11 := .close 20 0x809490a2905292812180a2859285954354a1438184a082a0a980a250215053a851a850a8a381a041
private theorem box17503_5_gram434_checked : box17503_5_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram434_run (by decide +kernel)

def box17503_5_gram432 : Tree 11 := .split 16 0x93819081918484a06052408184a050a8a081a0414081904182a591a484a1a981 1 10 (158493211937338) box17503_5_gram433 box17503_5_gram434
private theorem box17503_5_gram432_checked : box17503_5_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram432_run box17503_5_gram432_left_eq box17503_5_gram432_right_eq box17503_5_gram433_checked box17503_5_gram434_checked

private def box17503_5_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram431_right.bind (run row17503Orientation.signs 8 0xa98093814310918490846052408184a050a8a081))).map Grid.toRows)
private def box17503_5_gram435_run0 : Option (Grid 11) := box17503_5_gram435_run0Rows.map Grid.ofRows
private theorem box17503_5_gram435_run0_eq : (box17503_5_gram431_right.bind (run row17503Orientation.signs 8 0xa98093814310918490846052408184a050a8a081)) = box17503_5_gram435_run0 := by decide +kernel

private def box17503_5_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram435_run0.bind (run row17503Orientation.signs 2 0xa9809381))).map Grid.toRows)
private def box17503_5_gram435_run8 : Option (Grid 11) := box17503_5_gram435_run8Rows.map Grid.ofRows
private theorem box17503_5_gram435_run8_eq : (box17503_5_gram435_run0.bind (run row17503Orientation.signs 2 0xa9809381)) = box17503_5_gram435_run8 := by decide +kernel

private theorem box17503_5_gram435_run : box17503_5_gram431_right.bind (run row17503Orientation.signs 10 0xa98093814310918490846052408184a050a8a081) = box17503_5_gram435_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa98093814310918490846052408184a050a8a081 box17503_5_gram435_run0_eq (box17503_5_gram435_run8_eq)

private def box17503_5_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram435_run8 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram435_left : Option (Grid 11) := box17503_5_gram435_leftRows.map Grid.ofRows
private theorem box17503_5_gram435_left_eq : splitChild? row17503Orientation.signs box17503_5_gram435_run8 0 0 1 10 (158493211937338) false = box17503_5_gram435_left := by decide +kernel

private def box17503_5_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram435_run8 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram435_right : Option (Grid 11) := box17503_5_gram435_rightRows.map Grid.ofRows
private theorem box17503_5_gram435_right_eq : splitChild? row17503Orientation.signs box17503_5_gram435_run8 0 0 1 10 (158493211937338) true = box17503_5_gram435_right := by decide +kernel

private def box17503_5_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram435_left.bind (run row17503Orientation.signs 8 0xa92121a0a94021a9a28591849062408184a082a0a250a081))).map Grid.toRows)
private def box17503_5_gram436_run0 : Option (Grid 11) := box17503_5_gram436_run0Rows.map Grid.ofRows
private theorem box17503_5_gram436_run0_eq : (box17503_5_gram435_left.bind (run row17503Orientation.signs 8 0xa92121a0a94021a9a28591849062408184a082a0a250a081)) = box17503_5_gram436_run0 := by decide +kernel

private def box17503_5_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram436_run0.bind (run row17503Orientation.signs 4 0xa92121a0a94021a9))).map Grid.toRows)
private def box17503_5_gram436_run8 : Option (Grid 11) := box17503_5_gram436_run8Rows.map Grid.ofRows
private theorem box17503_5_gram436_run8_eq : (box17503_5_gram436_run0.bind (run row17503Orientation.signs 4 0xa92121a0a94021a9)) = box17503_5_gram436_run8 := by decide +kernel

private theorem box17503_5_gram436_run : box17503_5_gram435_left.bind (run row17503Orientation.signs 12 0xa92121a0a94021a9a28591849062408184a082a0a250a081) = box17503_5_gram436_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa92121a0a94021a9a28591849062408184a082a0a250a081 box17503_5_gram436_run0_eq (box17503_5_gram436_run8_eq)

def box17503_5_gram436 : Tree 11 := .close 12 0xa92121a0a94021a9a28591849062408184a082a0a250a081
private theorem box17503_5_gram436_checked : box17503_5_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram435_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram436_run (by decide +kernel)

private def box17503_5_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram435_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954354a1438184a082a042a0a25053a851a850a8a381a041))).map Grid.toRows)
private def box17503_5_gram437_run0 : Option (Grid 11) := box17503_5_gram437_run0Rows.map Grid.ofRows
private theorem box17503_5_gram437_run0_eq : (box17503_5_gram435_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954354a1438184a082a042a0a25053a851a850a8a381a041)) = box17503_5_gram437_run0 := by decide +kernel

private def box17503_5_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram437_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954354a1438184a0))).map Grid.toRows)
private def box17503_5_gram437_run8 : Option (Grid 11) := box17503_5_gram437_run8Rows.map Grid.ofRows
private theorem box17503_5_gram437_run8_eq : (box17503_5_gram437_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954354a1438184a0)) = box17503_5_gram437_run8 := by decide +kernel

private def box17503_5_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram437_run8.bind (run row17503Orientation.signs 2 0xa14221a0))).map Grid.toRows)
private def box17503_5_gram437_run16 : Option (Grid 11) := box17503_5_gram437_run16Rows.map Grid.ofRows
private theorem box17503_5_gram437_run16_eq : (box17503_5_gram437_run8.bind (run row17503Orientation.signs 2 0xa14221a0)) = box17503_5_gram437_run16 := by decide +kernel

private theorem box17503_5_gram437_run : box17503_5_gram435_right.bind (run row17503Orientation.signs 18 0xa14221a0a2404298a2859285954354a1438184a082a042a0a25053a851a850a8a381a041) = box17503_5_gram437_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa14221a0a2404298a2859285954354a1438184a082a042a0a25053a851a850a8a381a041 box17503_5_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa14221a0a2404298a2859285954354a1438184a0 box17503_5_gram437_run8_eq (box17503_5_gram437_run16_eq))

def box17503_5_gram437 : Tree 11 := .close 18 0xa14221a0a2404298a2859285954354a1438184a082a042a0a25053a851a850a8a381a041
private theorem box17503_5_gram437_checked : box17503_5_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram435_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram437_run (by decide +kernel)

def box17503_5_gram435 : Tree 11 := .split 10 0xa98093814310918490846052408184a050a8a081 1 10 (158493211937338) box17503_5_gram436 box17503_5_gram437
private theorem box17503_5_gram435_checked : box17503_5_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram431_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram435_run box17503_5_gram435_left_eq box17503_5_gram435_right_eq box17503_5_gram436_checked box17503_5_gram437_checked

def box17503_5_gram431 : Tree 11 := .split 5 0x9041408191a484a18031 8 10 (-107421595418692) box17503_5_gram432 box17503_5_gram435
private theorem box17503_5_gram431_checked : box17503_5_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram431_run box17503_5_gram431_left_eq box17503_5_gram431_right_eq box17503_5_gram432_checked box17503_5_gram435_checked

def box17503_5_gram429 : Tree 11 := .split 0 0x0 1 8 (73159694193337) box17503_5_gram430 box17503_5_gram431
private theorem box17503_5_gram429_checked : box17503_5_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram423_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram429_run box17503_5_gram429_left_eq box17503_5_gram429_right_eq box17503_5_gram430_checked box17503_5_gram431_checked

def box17503_5_gram423 : Tree 11 := .split 3 0x51a454a151a4 8 10 (-120189499548354) box17503_5_gram424 box17503_5_gram429
private theorem box17503_5_gram423_checked : box17503_5_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram422_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram423_run box17503_5_gram423_left_eq box17503_5_gram423_right_eq box17503_5_gram424_checked box17503_5_gram429_checked

private def box17503_5_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram422_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram438_run0 : Option (Grid 11) := box17503_5_gram438_run0Rows.map Grid.ofRows
private theorem box17503_5_gram438_run0_eq : (box17503_5_gram422_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram438_run0 := by decide +kernel

private theorem box17503_5_gram438_run : box17503_5_gram422_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram438_run0 :=
  box17503_5_gram438_run0_eq

private def box17503_5_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram438_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram438_left : Option (Grid 11) := box17503_5_gram438_leftRows.map Grid.ofRows
private theorem box17503_5_gram438_left_eq : splitChild? row17503Orientation.signs box17503_5_gram438_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram438_left := by decide +kernel

private def box17503_5_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram438_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram438_right : Option (Grid 11) := box17503_5_gram438_rightRows.map Grid.ofRows
private theorem box17503_5_gram438_right_eq : splitChild? row17503Orientation.signs box17503_5_gram438_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram438_right := by decide +kernel

private def box17503_5_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram438_left.bind (run row17503Orientation.signs 8 0x91a4a981408182a5a28591a484a1a981))).map Grid.toRows)
private def box17503_5_gram439_run0 : Option (Grid 11) := box17503_5_gram439_run0Rows.map Grid.ofRows
private theorem box17503_5_gram439_run0_eq : (box17503_5_gram438_left.bind (run row17503Orientation.signs 8 0x91a4a981408182a5a28591a484a1a981)) = box17503_5_gram439_run0 := by decide +kernel

private theorem box17503_5_gram439_run : box17503_5_gram438_left.bind (run row17503Orientation.signs 8 0x91a4a981408182a5a28591a484a1a981) = box17503_5_gram439_run0 :=
  box17503_5_gram439_run0_eq

private def box17503_5_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram439_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram439_left : Option (Grid 11) := box17503_5_gram439_leftRows.map Grid.ofRows
private theorem box17503_5_gram439_left_eq : splitChild? row17503Orientation.signs box17503_5_gram439_run0 0 0 1 8 (73159694193337) false = box17503_5_gram439_left := by decide +kernel

private def box17503_5_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram439_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram439_right : Option (Grid 11) := box17503_5_gram439_rightRows.map Grid.ofRows
private theorem box17503_5_gram439_right_eq : splitChild? row17503Orientation.signs box17503_5_gram439_run0 0 0 1 8 (73159694193337) true = box17503_5_gram439_right := by decide +kernel

private def box17503_5_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram439_left.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a891a484a1a981a3817081904180312180))).map Grid.toRows)
private def box17503_5_gram440_run0 : Option (Grid 11) := box17503_5_gram440_run0Rows.map Grid.ofRows
private theorem box17503_5_gram440_run0_eq : (box17503_5_gram439_left.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a891a484a1a981a3817081904180312180)) = box17503_5_gram440_run0 := by decide +kernel

private def box17503_5_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run0.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a8))).map Grid.toRows)
private def box17503_5_gram440_run8 : Option (Grid 11) := box17503_5_gram440_run8Rows.map Grid.ofRows
private theorem box17503_5_gram440_run8_eq : (box17503_5_gram440_run0.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a8)) = box17503_5_gram440_run8 := by decide +kernel

private def box17503_5_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run8.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3))).map Grid.toRows)
private def box17503_5_gram440_run16 : Option (Grid 11) := box17503_5_gram440_run16Rows.map Grid.ofRows
private theorem box17503_5_gram440_run16_eq : (box17503_5_gram440_run8.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3)) = box17503_5_gram440_run16 := by decide +kernel

private def box17503_5_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run16.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a253))).map Grid.toRows)
private def box17503_5_gram440_run24 : Option (Grid 11) := box17503_5_gram440_run24Rows.map Grid.ofRows
private theorem box17503_5_gram440_run24_eq : (box17503_5_gram440_run16.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a253)) = box17503_5_gram440_run24 := by decide +kernel

private def box17503_5_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run24.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a3))).map Grid.toRows)
private def box17503_5_gram440_run32 : Option (Grid 11) := box17503_5_gram440_run32Rows.map Grid.ofRows
private theorem box17503_5_gram440_run32_eq : (box17503_5_gram440_run24.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a3)) = box17503_5_gram440_run32 := by decide +kernel

private def box17503_5_gram440_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run32.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a390526052))).map Grid.toRows)
private def box17503_5_gram440_run40 : Option (Grid 11) := box17503_5_gram440_run40Rows.map Grid.ofRows
private theorem box17503_5_gram440_run40_eq : (box17503_5_gram440_run32.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a390526052)) = box17503_5_gram440_run40 := by decide +kernel

private def box17503_5_gram440_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run40.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941))).map Grid.toRows)
private def box17503_5_gram440_run48 : Option (Grid 11) := box17503_5_gram440_run48Rows.map Grid.ofRows
private theorem box17503_5_gram440_run48_eq : (box17503_5_gram440_run40.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941)) = box17503_5_gram440_run48 := by decide +kernel

private def box17503_5_gram440_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run48.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120))).map Grid.toRows)
private def box17503_5_gram440_run56 : Option (Grid 11) := box17503_5_gram440_run56Rows.map Grid.ofRows
private theorem box17503_5_gram440_run56_eq : (box17503_5_gram440_run48.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120)) = box17503_5_gram440_run56 := by decide +kernel

private def box17503_5_gram440_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run56.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4))).map Grid.toRows)
private def box17503_5_gram440_run64 : Option (Grid 11) := box17503_5_gram440_run64Rows.map Grid.ofRows
private theorem box17503_5_gram440_run64_eq : (box17503_5_gram440_run56.bind (run row17503Orientation.signs 8 0x312032a92198a28591a49381928182717261a941918091a4)) = box17503_5_gram440_run64 := by decide +kernel

private def box17503_5_gram440_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram440_run64.bind (run row17503Orientation.signs 4 0x312032a92198a285))).map Grid.toRows)
private def box17503_5_gram440_run72 : Option (Grid 11) := box17503_5_gram440_run72Rows.map Grid.ofRows
private theorem box17503_5_gram440_run72_eq : (box17503_5_gram440_run64.bind (run row17503Orientation.signs 4 0x312032a92198a285)) = box17503_5_gram440_run72 := by decide +kernel

private theorem box17503_5_gram440_run : box17503_5_gram439_left.bind (run row17503Orientation.signs 76 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a891a484a1a981a3817081904180312180) = box17503_5_gram440_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a891a484a1a981a3817081904180312180 box17503_5_gram440_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a8 box17503_5_gram440_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3 box17503_5_gram440_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a253 box17503_5_gram440_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a3 box17503_5_gram440_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a390526052 box17503_5_gram440_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941 box17503_5_gram440_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120 box17503_5_gram440_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a92198a28591a49381928182717261a941918091a4 box17503_5_gram440_run64_eq (box17503_5_gram440_run72_eq)))))))))

def box17503_5_gram440 : Tree 11 := .close 76 0x312032a92198a28591a49381928182717261a941918091a4619490529281a9419180218064206120729691a482a39052928142814081a941a321849091802180a28582a3905260529281a3212180321050a8a28591a495a382a350832180321053a8a28582a3a25392a19381a321a98021804210321082a3a25390814081a071a3212180321053a891a484a1a981a3817081904180312180
private theorem box17503_5_gram440_checked : box17503_5_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram439_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram440_run (by decide +kernel)

private def box17503_5_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram439_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a4938143819081a321218091a884a1a98190418031))).map Grid.toRows)
private def box17503_5_gram441_run0 : Option (Grid 11) := box17503_5_gram441_run0Rows.map Grid.ofRows
private theorem box17503_5_gram441_run0_eq : (box17503_5_gram439_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a4938143819081a321218091a884a1a98190418031)) = box17503_5_gram441_run0 := by decide +kernel

private def box17503_5_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a493814381))).map Grid.toRows)
private def box17503_5_gram441_run8 : Option (Grid 11) := box17503_5_gram441_run8Rows.map Grid.ofRows
private theorem box17503_5_gram441_run8_eq : (box17503_5_gram441_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a493814381)) = box17503_5_gram441_run8 := by decide +kernel

private def box17503_5_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a253))).map Grid.toRows)
private def box17503_5_gram441_run16 : Option (Grid 11) := box17503_5_gram441_run16Rows.map Grid.ofRows
private theorem box17503_5_gram441_run16_eq : (box17503_5_gram441_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a253)) = box17503_5_gram441_run16 := by decide +kernel

private def box17503_5_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a253))).map Grid.toRows)
private def box17503_5_gram441_run24 : Option (Grid 11) := box17503_5_gram441_run24Rows.map Grid.ofRows
private theorem box17503_5_gram441_run24_eq : (box17503_5_gram441_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a253)) = box17503_5_gram441_run24 := by decide +kernel

private def box17503_5_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a980))).map Grid.toRows)
private def box17503_5_gram441_run32 : Option (Grid 11) := box17503_5_gram441_run32Rows.map Grid.ofRows
private theorem box17503_5_gram441_run32_eq : (box17503_5_gram441_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a980)) = box17503_5_gram441_run32 := by decide +kernel

private def box17503_5_gram441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210))).map Grid.toRows)
private def box17503_5_gram441_run40 : Option (Grid 11) := box17503_5_gram441_run40Rows.map Grid.ofRows
private theorem box17503_5_gram441_run40_eq : (box17503_5_gram441_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210)) = box17503_5_gram441_run40 := by decide +kernel

private def box17503_5_gram441_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180))).map Grid.toRows)
private def box17503_5_gram441_run48 : Option (Grid 11) := box17503_5_gram441_run48Rows.map Grid.ofRows
private theorem box17503_5_gram441_run48_eq : (box17503_5_gram441_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180)) = box17503_5_gram441_run48 := by decide +kernel

private def box17503_5_gram441_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210))).map Grid.toRows)
private def box17503_5_gram441_run56 : Option (Grid 11) := box17503_5_gram441_run56Rows.map Grid.ofRows
private theorem box17503_5_gram441_run56_eq : (box17503_5_gram441_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210)) = box17503_5_gram441_run56 := by decide +kernel

private def box17503_5_gram441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run56.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a4))).map Grid.toRows)
private def box17503_5_gram441_run64 : Option (Grid 11) := box17503_5_gram441_run64Rows.map Grid.ofRows
private theorem box17503_5_gram441_run64_eq : (box17503_5_gram441_run56.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a4)) = box17503_5_gram441_run64 := by decide +kernel

private def box17503_5_gram441_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run64.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9))).map Grid.toRows)
private def box17503_5_gram441_run72 : Option (Grid 11) := box17503_5_gram441_run72Rows.map Grid.ofRows
private theorem box17503_5_gram441_run72_eq : (box17503_5_gram441_run64.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a32191802130321032a9)) = box17503_5_gram441_run72 := by decide +kernel

private def box17503_5_gram441_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram441_run72.bind (run row17503Orientation.signs 5 0x312032a921a9a28591a4))).map Grid.toRows)
private def box17503_5_gram441_run80 : Option (Grid 11) := box17503_5_gram441_run80Rows.map Grid.ofRows
private theorem box17503_5_gram441_run80_eq : (box17503_5_gram441_run72.bind (run row17503Orientation.signs 5 0x312032a921a9a28591a4)) = box17503_5_gram441_run80 := by decide +kernel

private theorem box17503_5_gram441_run : box17503_5_gram439_right.bind (run row17503Orientation.signs 85 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a4938143819081a321218091a884a1a98190418031) = box17503_5_gram441_run80 :=
  run_from_eq row17503Orientation.signs 8 77 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a4938143819081a321218091a884a1a98190418031 box17503_5_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 69 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a493814381 box17503_5_gram441_run8_eq (run_from_eq row17503Orientation.signs 8 61 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a253 box17503_5_gram441_run16_eq (run_from_eq row17503Orientation.signs 8 53 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a253 box17503_5_gram441_run24_eq (run_from_eq row17503Orientation.signs 8 45 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a980 box17503_5_gram441_run32_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210 box17503_5_gram441_run40_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180 box17503_5_gram441_run48_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210 box17503_5_gram441_run56_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a4 box17503_5_gram441_run64_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a9a28591a482a39381a941a32191802130321032a9 box17503_5_gram441_run72_eq (box17503_5_gram441_run80_eq))))))))))

def box17503_5_gram441 : Tree 11 := .close 85 0x312032a921a9a28591a482a39381a941a32191802130321032a9a28591a482a390529381a941a28591a492a382a39381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a482a3504321803210a28554a382a3a25354a19081a321a9802180321053a8519891a495a382a3a25393819081a321a980218091a482a3a25390819231a980321053a891a4938143819081a321218091a884a1a98190418031
private theorem box17503_5_gram441_checked : box17503_5_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram439_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram441_run (by decide +kernel)

def box17503_5_gram439 : Tree 11 := .split 8 0x91a4a981408182a5a28591a484a1a981 1 8 (73159694193337) box17503_5_gram440 box17503_5_gram441
private theorem box17503_5_gram439_checked : box17503_5_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram438_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram439_run box17503_5_gram439_left_eq box17503_5_gram439_right_eq box17503_5_gram440_checked box17503_5_gram441_checked

private theorem box17503_5_gram442_run : box17503_5_gram438_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram438_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram438_right

private def box17503_5_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram438_right 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram442_left : Option (Grid 11) := box17503_5_gram442_leftRows.map Grid.ofRows
private theorem box17503_5_gram442_left_eq : splitChild? row17503Orientation.signs box17503_5_gram438_right 0 0 1 8 (73159694193337) false = box17503_5_gram442_left := by decide +kernel

private def box17503_5_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram438_right 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram442_right : Option (Grid 11) := box17503_5_gram442_rightRows.map Grid.ofRows
private theorem box17503_5_gram442_right_eq : splitChild? row17503Orientation.signs box17503_5_gram438_right 0 0 1 8 (73159694193337) true = box17503_5_gram442_right := by decide +kernel

private def box17503_5_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram442_left.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0a98050a8a081a0719041708140818031))).map Grid.toRows)
private def box17503_5_gram443_run0 : Option (Grid 11) := box17503_5_gram443_run0Rows.map Grid.ofRows
private theorem box17503_5_gram443_run0_eq : (box17503_5_gram442_left.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0a98050a8a081a0719041708140818031)) = box17503_5_gram443_run0 := by decide +kernel

private def box17503_5_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram443_run0.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0))).map Grid.toRows)
private def box17503_5_gram443_run8 : Option (Grid 11) := box17503_5_gram443_run8Rows.map Grid.ofRows
private theorem box17503_5_gram443_run8_eq : (box17503_5_gram443_run0.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0)) = box17503_5_gram443_run8 := by decide +kernel

private def box17503_5_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram443_run8.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a0))).map Grid.toRows)
private def box17503_5_gram443_run16 : Option (Grid 11) := box17503_5_gram443_run16Rows.map Grid.ofRows
private theorem box17503_5_gram443_run16_eq : (box17503_5_gram443_run8.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a0)) = box17503_5_gram443_run16 := by decide +kernel

private def box17503_5_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram443_run16.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a3418431))).map Grid.toRows)
private def box17503_5_gram443_run24 : Option (Grid 11) := box17503_5_gram443_run24Rows.map Grid.ofRows
private theorem box17503_5_gram443_run24_eq : (box17503_5_gram443_run16.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a3418431)) = box17503_5_gram443_run24 := by decide +kernel

private def box17503_5_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram443_run24.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580))).map Grid.toRows)
private def box17503_5_gram443_run32 : Option (Grid 11) := box17503_5_gram443_run32Rows.map Grid.ofRows
private theorem box17503_5_gram443_run32_eq : (box17503_5_gram443_run24.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580)) = box17503_5_gram443_run32 := by decide +kernel

private def box17503_5_gram443_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram443_run32.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2))).map Grid.toRows)
private def box17503_5_gram443_run40 : Option (Grid 11) := box17503_5_gram443_run40Rows.map Grid.ofRows
private theorem box17503_5_gram443_run40_eq : (box17503_5_gram443_run32.bind (run row17503Orientation.signs 8 0x809490a29052a0429281408184a021808240429621a4924393a2)) = box17503_5_gram443_run40 := by decide +kernel

private def box17503_5_gram443_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram443_run40.bind (run row17503Orientation.signs 5 0x809490a29052a0429281))).map Grid.toRows)
private def box17503_5_gram443_run48 : Option (Grid 11) := box17503_5_gram443_run48Rows.map Grid.ofRows
private theorem box17503_5_gram443_run48_eq : (box17503_5_gram443_run40.bind (run row17503Orientation.signs 5 0x809490a29052a0429281)) = box17503_5_gram443_run48 := by decide +kernel

private theorem box17503_5_gram443_run : box17503_5_gram442_left.bind (run row17503Orientation.signs 53 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0a98050a8a081a0719041708140818031) = box17503_5_gram443_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0a98050a8a081a0719041708140818031 box17503_5_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0 box17503_5_gram443_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a0 box17503_5_gram443_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a3418431 box17503_5_gram443_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580 box17503_5_gram443_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052a0429281408184a021808240429621a4924393a2 box17503_5_gram443_run40_eq (box17503_5_gram443_run48_eq))))))

def box17503_5_gram443 : Tree 11 := .close 53 0x809490a29052a0429281408184a021808240429621a4924393a2a04293813240429692a491a4a9809580642043103210438190814081a341843142a021804310a28591a4408184a082a021a0a980a28590a46052408184a082a0a98050a8a081a0719041708140818031
private theorem box17503_5_gram443_checked : box17503_5_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram442_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram443_run (by decide +kernel)

private def box17503_5_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram442_right.bind (run row17503Orientation.signs 6 0x91a4508353a8a981a3818031))).map Grid.toRows)
private def box17503_5_gram444_run0 : Option (Grid 11) := box17503_5_gram444_run0Rows.map Grid.ofRows
private theorem box17503_5_gram444_run0_eq : (box17503_5_gram442_right.bind (run row17503Orientation.signs 6 0x91a4508353a8a981a3818031)) = box17503_5_gram444_run0 := by decide +kernel

private theorem box17503_5_gram444_run : box17503_5_gram442_right.bind (run row17503Orientation.signs 6 0x91a4508353a8a981a3818031) = box17503_5_gram444_run0 :=
  box17503_5_gram444_run0_eq

private def box17503_5_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram444_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram444_left : Option (Grid 11) := box17503_5_gram444_leftRows.map Grid.ofRows
private theorem box17503_5_gram444_left_eq : splitChild? row17503Orientation.signs box17503_5_gram444_run0 0 0 1 10 (184029020196662) false = box17503_5_gram444_left := by decide +kernel

private def box17503_5_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram444_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram444_right : Option (Grid 11) := box17503_5_gram444_rightRows.map Grid.ofRows
private theorem box17503_5_gram444_right_eq : splitChild? row17503Orientation.signs box17503_5_gram444_run0 0 0 1 10 (184029020196662) true = box17503_5_gram444_right := by decide +kernel

private def box17503_5_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram444_left.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0a25050a891a484a140a1a981a081a031))).map Grid.toRows)
private def box17503_5_gram445_run0 : Option (Grid 11) := box17503_5_gram445_run0Rows.map Grid.ofRows
private theorem box17503_5_gram445_run0_eq : (box17503_5_gram444_left.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0a25050a891a484a140a1a981a081a031)) = box17503_5_gram445_run0 := by decide +kernel

private def box17503_5_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram445_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0))).map Grid.toRows)
private def box17503_5_gram445_run8 : Option (Grid 11) := box17503_5_gram445_run8Rows.map Grid.ofRows
private theorem box17503_5_gram445_run8_eq : (box17503_5_gram445_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0)) = box17503_5_gram445_run8 := by decide +kernel

private def box17503_5_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram445_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a4))).map Grid.toRows)
private def box17503_5_gram445_run16 : Option (Grid 11) := box17503_5_gram445_run16Rows.map Grid.ofRows
private theorem box17503_5_gram445_run16_eq : (box17503_5_gram445_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a4)) = box17503_5_gram445_run16 := by decide +kernel

private def box17503_5_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram445_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a49062))).map Grid.toRows)
private def box17503_5_gram445_run24 : Option (Grid 11) := box17503_5_gram445_run24Rows.map Grid.ofRows
private theorem box17503_5_gram445_run24_eq : (box17503_5_gram445_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a49062)) = box17503_5_gram445_run24 := by decide +kernel

private def box17503_5_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram445_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a94191809052))).map Grid.toRows)
private def box17503_5_gram445_run32 : Option (Grid 11) := box17503_5_gram445_run32Rows.map Grid.ofRows
private theorem box17503_5_gram445_run32_eq : (box17503_5_gram445_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a94192a084909180a940905292a1a94191809052)) = box17503_5_gram445_run32 := by decide +kernel

private def box17503_5_gram445_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram445_run32.bind (run row17503Orientation.signs 6 0x809490a290524081a94192a0))).map Grid.toRows)
private def box17503_5_gram445_run40 : Option (Grid 11) := box17503_5_gram445_run40Rows.map Grid.ofRows
private theorem box17503_5_gram445_run40_eq : (box17503_5_gram445_run32.bind (run row17503Orientation.signs 6 0x809490a290524081a94192a0)) = box17503_5_gram445_run40 := by decide +kernel

private theorem box17503_5_gram445_run : box17503_5_gram444_left.bind (run row17503Orientation.signs 46 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0a25050a891a484a140a1a981a081a031) = box17503_5_gram445_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0a25050a891a484a140a1a981a081a031 box17503_5_gram445_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0 box17503_5_gram445_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a4 box17503_5_gram445_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a49062 box17503_5_gram445_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a290524081a94192a084909180a940905292a1a94191809052 box17503_5_gram445_run32_eq (box17503_5_gram445_run40_eq)))))

def box17503_5_gram445 : Tree 11 := .close 46 0x809490a290524081a94192a084909180a940905292a1a9419180905292a1a9809180905292a1918091a4906292a1a98095802180908121a0a28591a482a0a980a285605290814081904182a0a25050a891a484a140a1a981a081a031
private theorem box17503_5_gram445_checked : box17503_5_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram444_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram445_run (by decide +kernel)

private def box17503_5_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram444_right.bind (run row17503Orientation.signs 8 0x605254a1a981904150a891a451a440a1a981a041a031))).map Grid.toRows)
private def box17503_5_gram446_run0 : Option (Grid 11) := box17503_5_gram446_run0Rows.map Grid.ofRows
private theorem box17503_5_gram446_run0_eq : (box17503_5_gram444_right.bind (run row17503Orientation.signs 8 0x605254a1a981904150a891a451a440a1a981a041a031)) = box17503_5_gram446_run0 := by decide +kernel

private def box17503_5_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram446_run0.bind (run row17503Orientation.signs 3 0x605254a1a981))).map Grid.toRows)
private def box17503_5_gram446_run8 : Option (Grid 11) := box17503_5_gram446_run8Rows.map Grid.ofRows
private theorem box17503_5_gram446_run8_eq : (box17503_5_gram446_run0.bind (run row17503Orientation.signs 3 0x605254a1a981)) = box17503_5_gram446_run8 := by decide +kernel

private theorem box17503_5_gram446_run : box17503_5_gram444_right.bind (run row17503Orientation.signs 11 0x605254a1a981904150a891a451a440a1a981a041a031) = box17503_5_gram446_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x605254a1a981904150a891a451a440a1a981a041a031 box17503_5_gram446_run0_eq (box17503_5_gram446_run8_eq)

private def box17503_5_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram446_run8 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram446_left : Option (Grid 11) := box17503_5_gram446_leftRows.map Grid.ofRows
private theorem box17503_5_gram446_left_eq : splitChild? row17503Orientation.signs box17503_5_gram446_run8 0 0 8 10 (-107421595418692) false = box17503_5_gram446_left := by decide +kernel

private def box17503_5_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram446_run8 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram446_right : Option (Grid 11) := box17503_5_gram446_rightRows.map Grid.ofRows
private theorem box17503_5_gram446_right_eq : splitChild? row17503Orientation.signs box17503_5_gram446_run8 0 0 8 10 (-107421595418692) true = box17503_5_gram446_right := by decide +kernel

private def box17503_5_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram446_left.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a850a886a7a28591a4718387a184a1a381))).map Grid.toRows)
private def box17503_5_gram447_run0 : Option (Grid 11) := box17503_5_gram447_run0Rows.map Grid.ofRows
private theorem box17503_5_gram447_run0_eq : (box17503_5_gram446_left.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a850a886a7a28591a4718387a184a1a381)) = box17503_5_gram447_run0 := by decide +kernel

private def box17503_5_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram447_run0.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a8))).map Grid.toRows)
private def box17503_5_gram447_run8 : Option (Grid 11) := box17503_5_gram447_run8Rows.map Grid.ofRows
private theorem box17503_5_gram447_run8_eq : (box17503_5_gram447_run0.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a8)) = box17503_5_gram447_run8 := by decide +kernel

private def box17503_5_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram447_run8.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052))).map Grid.toRows)
private def box17503_5_gram447_run16 : Option (Grid 11) := box17503_5_gram447_run16Rows.map Grid.ofRows
private theorem box17503_5_gram447_run16_eq : (box17503_5_gram447_run8.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052)) = box17503_5_gram447_run16 := by decide +kernel

private def box17503_5_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram447_run16.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671))).map Grid.toRows)
private def box17503_5_gram447_run24 : Option (Grid 11) := box17503_5_gram447_run24Rows.map Grid.ofRows
private theorem box17503_5_gram447_run24_eq : (box17503_5_gram447_run16.bind (run row17503Orientation.signs 8 0x504242a0429692a3a2539381a9806480321091a490818671)) = box17503_5_gram447_run24 := by decide +kernel

private def box17503_5_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram447_run24.bind (run row17503Orientation.signs 4 0x504242a0429692a3))).map Grid.toRows)
private def box17503_5_gram447_run32 : Option (Grid 11) := box17503_5_gram447_run32Rows.map Grid.ofRows
private theorem box17503_5_gram447_run32_eq : (box17503_5_gram447_run24.bind (run row17503Orientation.signs 4 0x504242a0429692a3)) = box17503_5_gram447_run32 := by decide +kernel

private theorem box17503_5_gram447_run : box17503_5_gram446_left.bind (run row17503Orientation.signs 36 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a850a886a7a28591a4718387a184a1a381) = box17503_5_gram447_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a850a886a7a28591a4718387a184a1a381 box17503_5_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a8 box17503_5_gram447_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052 box17503_5_gram447_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x504242a0429692a3a2539381a9806480321091a490818671 box17503_5_gram447_run24_eq (box17503_5_gram447_run32_eq))))

def box17503_5_gram447 : Tree 11 := .close 36 0x504242a0429692a3a2539381a9806480321091a490818671a9802150612091a451a4619454a36052a981438190814081648053a891a851a850a886a7a28591a4718387a184a1a381
private theorem box17503_5_gram447_checked : box17503_5_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram446_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram447_run (by decide +kernel)

private def box17503_5_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram446_right.bind (run row17503Orientation.signs 8 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052908182a0a25050a891a484a1a381a081))).map Grid.toRows)
private def box17503_5_gram448_run0 : Option (Grid 11) := box17503_5_gram448_run0Rows.map Grid.ofRows
private theorem box17503_5_gram448_run0_eq : (box17503_5_gram446_right.bind (run row17503Orientation.signs 8 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052908182a0a25050a891a484a1a381a081)) = box17503_5_gram448_run0 := by decide +kernel

private def box17503_5_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram448_run0.bind (run row17503Orientation.signs 8 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052))).map Grid.toRows)
private def box17503_5_gram448_run8 : Option (Grid 11) := box17503_5_gram448_run8Rows.map Grid.ofRows
private theorem box17503_5_gram448_run8_eq : (box17503_5_gram448_run0.bind (run row17503Orientation.signs 8 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052)) = box17503_5_gram448_run8 := by decide +kernel

private def box17503_5_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram448_run8.bind (run row17503Orientation.signs 7 0x91a4906292a39381a98032109062))).map Grid.toRows)
private def box17503_5_gram448_run16 : Option (Grid 11) := box17503_5_gram448_run16Rows.map Grid.ofRows
private theorem box17503_5_gram448_run16_eq : (box17503_5_gram448_run8.bind (run row17503Orientation.signs 7 0x91a4906292a39381a98032109062)) = box17503_5_gram448_run16 := by decide +kernel

private theorem box17503_5_gram448_run : box17503_5_gram446_right.bind (run row17503Orientation.signs 23 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052908182a0a25050a891a484a1a381a081) = box17503_5_gram448_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052908182a0a25050a891a484a1a381a081 box17503_5_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052 box17503_5_gram448_run8_eq (box17503_5_gram448_run16_eq))

private def box17503_5_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram448_run16 0 0 1 8 (85523417206636) false).map Grid.toRows)
private def box17503_5_gram448_left : Option (Grid 11) := box17503_5_gram448_leftRows.map Grid.ofRows
private theorem box17503_5_gram448_left_eq : splitChild? row17503Orientation.signs box17503_5_gram448_run16 0 0 1 8 (85523417206636) false = box17503_5_gram448_left := by decide +kernel

private def box17503_5_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram448_run16 0 0 1 8 (85523417206636) true).map Grid.toRows)
private def box17503_5_gram448_right : Option (Grid 11) := box17503_5_gram448_rightRows.map Grid.ofRows
private theorem box17503_5_gram448_right_eq : splitChild? row17503Orientation.signs box17503_5_gram448_run16 0 0 1 8 (85523417206636) true = box17503_5_gram448_right := by decide +kernel

private def box17503_5_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram448_left.bind (run row17503Orientation.signs 8 0x90a29052a94192a0918090529281a081908180319580))).map Grid.toRows)
private def box17503_5_gram449_run0 : Option (Grid 11) := box17503_5_gram449_run0Rows.map Grid.ofRows
private theorem box17503_5_gram449_run0_eq : (box17503_5_gram448_left.bind (run row17503Orientation.signs 8 0x90a29052a94192a0918090529281a081908180319580)) = box17503_5_gram449_run0 := by decide +kernel

private def box17503_5_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram449_run0.bind (run row17503Orientation.signs 3 0x90a29052a941))).map Grid.toRows)
private def box17503_5_gram449_run8 : Option (Grid 11) := box17503_5_gram449_run8Rows.map Grid.ofRows
private theorem box17503_5_gram449_run8_eq : (box17503_5_gram449_run0.bind (run row17503Orientation.signs 3 0x90a29052a941)) = box17503_5_gram449_run8 := by decide +kernel

private theorem box17503_5_gram449_run : box17503_5_gram448_left.bind (run row17503Orientation.signs 11 0x90a29052a94192a0918090529281a081908180319580) = box17503_5_gram449_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90a29052a94192a0918090529281a081908180319580 box17503_5_gram449_run0_eq (box17503_5_gram449_run8_eq)

def box17503_5_gram449 : Tree 11 := .close 11 0x90a29052a94192a0918090529281a081908180319580
private theorem box17503_5_gram449_checked : box17503_5_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram448_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram449_run (by decide +kernel)

private def box17503_5_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram448_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a38193814381928190818031958091802180))).map Grid.toRows)
private def box17503_5_gram450_run0 : Option (Grid 11) := box17503_5_gram450_run0Rows.map Grid.ofRows
private theorem box17503_5_gram450_run0_eq : (box17503_5_gram448_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a38193814381928190818031958091802180)) = box17503_5_gram450_run0 := by decide +kernel

private def box17503_5_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram450_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a381))).map Grid.toRows)
private def box17503_5_gram450_run8 : Option (Grid 11) := box17503_5_gram450_run8Rows.map Grid.ofRows
private theorem box17503_5_gram450_run8_eq : (box17503_5_gram450_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a381)) = box17503_5_gram450_run8 := by decide +kernel

private def box17503_5_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram450_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a92198a285))).map Grid.toRows)
private def box17503_5_gram450_run16 : Option (Grid 11) := box17503_5_gram450_run16Rows.map Grid.ofRows
private theorem box17503_5_gram450_run16_eq : (box17503_5_gram450_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a92198a285)) = box17503_5_gram450_run16 := by decide +kernel

private def box17503_5_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram450_run16.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_5_gram450_run24 : Option (Grid 11) := box17503_5_gram450_run24Rows.map Grid.ofRows
private theorem box17503_5_gram450_run24_eq : (box17503_5_gram450_run16.bind (run row17503Orientation.signs 1 0xa941)) = box17503_5_gram450_run24 := by decide +kernel

private theorem box17503_5_gram450_run : box17503_5_gram448_right.bind (run row17503Orientation.signs 25 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a38193814381928190818031958091802180) = box17503_5_gram450_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a38193814381928190818031958091802180 box17503_5_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a381 box17503_5_gram450_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a92191802130a920321032a92198a285 box17503_5_gram450_run16_eq (box17503_5_gram450_run24_eq)))

def box17503_5_gram450 : Tree 11 := .close 25 0xa941a92191802130a920321032a92198a28591a492a382a3a94393a29052a981a38193814381928190818031958091802180
private theorem box17503_5_gram450_checked : box17503_5_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram448_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram450_run (by decide +kernel)

def box17503_5_gram448 : Tree 11 := .split 23 0x91a4906292a39381a9803210906292a19081218091a421a0a980a2856052908182a0a25050a891a484a1a381a081 1 8 (85523417206636) box17503_5_gram449 box17503_5_gram450
private theorem box17503_5_gram448_checked : box17503_5_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram446_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram448_run box17503_5_gram448_left_eq box17503_5_gram448_right_eq box17503_5_gram449_checked box17503_5_gram450_checked

def box17503_5_gram446 : Tree 11 := .split 11 0x605254a1a981904150a891a451a440a1a981a041a031 8 10 (-107421595418692) box17503_5_gram447 box17503_5_gram448
private theorem box17503_5_gram446_checked : box17503_5_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram444_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram446_run box17503_5_gram446_left_eq box17503_5_gram446_right_eq box17503_5_gram447_checked box17503_5_gram448_checked

def box17503_5_gram444 : Tree 11 := .split 6 0x91a4508353a8a981a3818031 1 10 (184029020196662) box17503_5_gram445 box17503_5_gram446
private theorem box17503_5_gram444_checked : box17503_5_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram442_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram444_run box17503_5_gram444_left_eq box17503_5_gram444_right_eq box17503_5_gram445_checked box17503_5_gram446_checked

def box17503_5_gram442 : Tree 11 := .split 0 0x0 1 8 (73159694193337) box17503_5_gram443 box17503_5_gram444
private theorem box17503_5_gram442_checked : box17503_5_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram438_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram442_run box17503_5_gram442_left_eq box17503_5_gram442_right_eq box17503_5_gram443_checked box17503_5_gram444_checked

def box17503_5_gram438 : Tree 11 := .split 1 0xa041 8 10 (-120189499548354) box17503_5_gram439 box17503_5_gram442
private theorem box17503_5_gram438_checked : box17503_5_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram422_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram438_run box17503_5_gram438_left_eq box17503_5_gram438_right_eq box17503_5_gram439_checked box17503_5_gram442_checked

def box17503_5_gram422 : Tree 11 := .split 1 0x8031 1 10 (171261116067000) box17503_5_gram423 box17503_5_gram438
theorem box17503_5_gram422_checked : box17503_5_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram410_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram422_run box17503_5_gram422_left_eq box17503_5_gram422_right_eq box17503_5_gram423_checked box17503_5_gram438_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
