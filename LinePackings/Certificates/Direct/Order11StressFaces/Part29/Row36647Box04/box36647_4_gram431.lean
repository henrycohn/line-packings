module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram391_right.bind (run row36647Orientation.signs 7 0x21509541504140515041a4514051))).map Grid.toRows)
private def box36647_4_gram431_run0 : Option (Grid 11) := box36647_4_gram431_run0Rows.map Grid.ofRows
private theorem box36647_4_gram431_run0_eq : (box36647_4_gram391_right.bind (run row36647Orientation.signs 7 0x21509541504140515041a4514051)) = box36647_4_gram431_run0 := by decide +kernel

private theorem box36647_4_gram431_run : box36647_4_gram391_right.bind (run row36647Orientation.signs 7 0x21509541504140515041a4514051) = box36647_4_gram431_run0 :=
  box36647_4_gram431_run0_eq

private def box36647_4_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram431_run0 0 0 4 6 (-145103347932144) false).map Grid.toRows)
private def box36647_4_gram431_left : Option (Grid 11) := box36647_4_gram431_leftRows.map Grid.ofRows
private theorem box36647_4_gram431_left_eq : splitChild? row36647Orientation.signs box36647_4_gram431_run0 0 0 4 6 (-145103347932144) false = box36647_4_gram431_left := by decide +kernel

private def box36647_4_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram431_run0 0 0 4 6 (-145103347932144) true).map Grid.toRows)
private def box36647_4_gram431_right : Option (Grid 11) := box36647_4_gram431_rightRows.map Grid.ofRows
private theorem box36647_4_gram431_right_eq : splitChild? row36647Orientation.signs box36647_4_gram431_run0 0 0 4 6 (-145103347932144) true = box36647_4_gram431_right := by decide +kernel

private def box36647_4_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram431_left.bind (run row36647Orientation.signs 3 0xa49698648654))).map Grid.toRows)
private def box36647_4_gram432_run0 : Option (Grid 11) := box36647_4_gram432_run0Rows.map Grid.ofRows
private theorem box36647_4_gram432_run0_eq : (box36647_4_gram431_left.bind (run row36647Orientation.signs 3 0xa49698648654)) = box36647_4_gram432_run0 := by decide +kernel

private theorem box36647_4_gram432_run : box36647_4_gram431_left.bind (run row36647Orientation.signs 3 0xa49698648654) = box36647_4_gram432_run0 :=
  box36647_4_gram432_run0_eq

private def box36647_4_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram432_run0 0 0 5 6 (142097496212166) false).map Grid.toRows)
private def box36647_4_gram432_left : Option (Grid 11) := box36647_4_gram432_leftRows.map Grid.ofRows
private theorem box36647_4_gram432_left_eq : splitChild? row36647Orientation.signs box36647_4_gram432_run0 0 0 5 6 (142097496212166) false = box36647_4_gram432_left := by decide +kernel

private def box36647_4_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram432_run0 0 0 5 6 (142097496212166) true).map Grid.toRows)
private def box36647_4_gram432_right : Option (Grid 11) := box36647_4_gram432_rightRows.map Grid.ofRows
private theorem box36647_4_gram432_right_eq : splitChild? row36647Orientation.signs box36647_4_gram432_run0 0 0 5 6 (142097496212166) true = box36647_4_gram432_right := by decide +kernel

private def box36647_4_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram432_left.bind (run row36647Orientation.signs 3 0x7465a2656152))).map Grid.toRows)
private def box36647_4_gram433_run0 : Option (Grid 11) := box36647_4_gram433_run0Rows.map Grid.ofRows
private theorem box36647_4_gram433_run0_eq : (box36647_4_gram432_left.bind (run row36647Orientation.signs 3 0x7465a2656152)) = box36647_4_gram433_run0 := by decide +kernel

private theorem box36647_4_gram433_run : box36647_4_gram432_left.bind (run row36647Orientation.signs 3 0x7465a2656152) = box36647_4_gram433_run0 :=
  box36647_4_gram433_run0_eq

private def box36647_4_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram433_run0 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram433_left : Option (Grid 11) := box36647_4_gram433_leftRows.map Grid.ofRows
private theorem box36647_4_gram433_left_eq : splitChild? row36647Orientation.signs box36647_4_gram433_run0 0 0 4 5 (170735203596235) false = box36647_4_gram433_left := by decide +kernel

private def box36647_4_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram433_run0 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram433_right : Option (Grid 11) := box36647_4_gram433_rightRows.map Grid.ofRows
private theorem box36647_4_gram433_right_eq : splitChild? row36647Orientation.signs box36647_4_gram433_run0 0 0 4 5 (170735203596235) true = box36647_4_gram433_right := by decide +kernel

private def box36647_4_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram433_left.bind (run row36647Orientation.signs 2 0x91547154))).map Grid.toRows)
private def box36647_4_gram434_run0 : Option (Grid 11) := box36647_4_gram434_run0Rows.map Grid.ofRows
private theorem box36647_4_gram434_run0_eq : (box36647_4_gram433_left.bind (run row36647Orientation.signs 2 0x91547154)) = box36647_4_gram434_run0 := by decide +kernel

private theorem box36647_4_gram434_run : box36647_4_gram433_left.bind (run row36647Orientation.signs 2 0x91547154) = box36647_4_gram434_run0 :=
  box36647_4_gram434_run0_eq

private def box36647_4_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram434_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram434_left : Option (Grid 11) := box36647_4_gram434_leftRows.map Grid.ofRows
private theorem box36647_4_gram434_left_eq : splitChild? row36647Orientation.signs box36647_4_gram434_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram434_left := by decide +kernel

private def box36647_4_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram434_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram434_right : Option (Grid 11) := box36647_4_gram434_rightRows.map Grid.ofRows
private theorem box36647_4_gram434_right_eq : splitChild? row36647Orientation.signs box36647_4_gram434_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram434_right := by decide +kernel

private def box36647_4_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram434_left.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a49674969276746591a47694a964986495648654))).map Grid.toRows)
private def box36647_4_gram435_run0 : Option (Grid 11) := box36647_4_gram435_run0Rows.map Grid.ofRows
private theorem box36647_4_gram435_run0_eq : (box36647_4_gram434_left.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a49674969276746591a47694a964986495648654)) = box36647_4_gram435_run0 := by decide +kernel

private def box36647_4_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram435_run0.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a4967496))).map Grid.toRows)
private def box36647_4_gram435_run8 : Option (Grid 11) := box36647_4_gram435_run8Rows.map Grid.ofRows
private theorem box36647_4_gram435_run8_eq : (box36647_4_gram435_run0.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a4967496)) = box36647_4_gram435_run8 := by decide +kernel

private def box36647_4_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram435_run8.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a96491547154))).map Grid.toRows)
private def box36647_4_gram435_run16 : Option (Grid 11) := box36647_4_gram435_run16Rows.map Grid.ofRows
private theorem box36647_4_gram435_run16_eq : (box36647_4_gram435_run8.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a96491547154)) = box36647_4_gram435_run16 := by decide +kernel

private def box36647_4_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram435_run16.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a9))).map Grid.toRows)
private def box36647_4_gram435_run24 : Option (Grid 11) := box36647_4_gram435_run24Rows.map Grid.ofRows
private theorem box36647_4_gram435_run24_eq : (box36647_4_gram435_run16.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a9)) = box36647_4_gram435_run24 := by decide +kernel

private def box36647_4_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram435_run24.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a254))).map Grid.toRows)
private def box36647_4_gram435_run32 : Option (Grid 11) := box36647_4_gram435_run32Rows.map Grid.ofRows
private theorem box36647_4_gram435_run32_eq : (box36647_4_gram435_run24.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a254)) = box36647_4_gram435_run32 := by decide +kernel

private def box36647_4_gram435_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram435_run32.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a6))).map Grid.toRows)
private def box36647_4_gram435_run40 : Option (Grid 11) := box36647_4_gram435_run40Rows.map Grid.ofRows
private theorem box36647_4_gram435_run40_eq : (box36647_4_gram435_run32.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a6)) = box36647_4_gram435_run40 := by decide +kernel

private def box36647_4_gram435_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram435_run40.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574))).map Grid.toRows)
private def box36647_4_gram435_run48 : Option (Grid 11) := box36647_4_gram435_run48Rows.map Grid.ofRows
private theorem box36647_4_gram435_run48_eq : (box36647_4_gram435_run40.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a5a265769465949574)) = box36647_4_gram435_run48 := by decide +kernel

private def box36647_4_gram435_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram435_run48.bind (run row36647Orientation.signs 3 0x312032103287))).map Grid.toRows)
private def box36647_4_gram435_run56 : Option (Grid 11) := box36647_4_gram435_run56Rows.map Grid.ofRows
private theorem box36647_4_gram435_run56_eq : (box36647_4_gram435_run48.bind (run row36647Orientation.signs 3 0x312032103287)) = box36647_4_gram435_run56 := by decide +kernel

private theorem box36647_4_gram435_run : box36647_4_gram434_left.bind (run row36647Orientation.signs 59 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a49674969276746591a47694a964986495648654) = box36647_4_gram435_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a49674969276746591a47694a964986495648654 box36647_4_gram435_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a4967496 box36647_4_gram435_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a96491547154 box36647_4_gram435_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a9 box36647_4_gram435_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a254 box36647_4_gram435_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a6 box36647_4_gram435_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x31203210328782a63176217672a5a265769465949574 box36647_4_gram435_run48_eq (box36647_4_gram435_run56_eq)))))))

def box36647_4_gram435 : Tree 11 := .close 59 0x31203210328782a63176217672a5a265769465949574a254715463728742a761425163a882a67496217672a542a5a47576946184a25471546152a342a791a961425181a921a97496927642a576946184a9649154715443726152954181a921a942a6a49674969276746591a47694a964986495648654
private theorem box36647_4_gram435_checked : box36647_4_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram434_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram435_run (by decide +kernel)

private def box36647_4_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram434_right.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184615281a921a9927691a47694a9649864))).map Grid.toRows)
private def box36647_4_gram436_run0 : Option (Grid 11) := box36647_4_gram436_run0Rows.map Grid.ofRows
private theorem box36647_4_gram436_run0_eq : (box36647_4_gram434_right.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184615281a921a9927691a47694a9649864)) = box36647_4_gram436_run0 := by decide +kernel

private def box36647_4_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run0.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184))).map Grid.toRows)
private def box36647_4_gram436_run8 : Option (Grid 11) := box36647_4_gram436_run8Rows.map Grid.ofRows
private theorem box36647_4_gram436_run8_eq : (box36647_4_gram436_run0.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184)) = box36647_4_gram436_run8 := by decide +kernel

private def box36647_4_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run8.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a9749642969276))).map Grid.toRows)
private def box36647_4_gram436_run16 : Option (Grid 11) := box36647_4_gram436_run16Rows.map Grid.ofRows
private theorem box36647_4_gram436_run16_eq : (box36647_4_gram436_run8.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a9749642969276)) = box36647_4_gram436_run16 := by decide +kernel

private def box36647_4_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run16.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691))).map Grid.toRows)
private def box36647_4_gram436_run24 : Option (Grid 11) := box36647_4_gram436_run24Rows.map Grid.ofRows
private theorem box36647_4_gram436_run24_eq : (box36647_4_gram436_run16.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691)) = box36647_4_gram436_run24 := by decide +kernel

private def box36647_4_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run24.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276))).map Grid.toRows)
private def box36647_4_gram436_run32 : Option (Grid 11) := box36647_4_gram436_run32Rows.map Grid.ofRows
private theorem box36647_4_gram436_run32_eq : (box36647_4_gram436_run24.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276)) = box36647_4_gram436_run32 := by decide +kernel

private def box36647_4_gram436_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run32.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a4614251))).map Grid.toRows)
private def box36647_4_gram436_run40 : Option (Grid 11) := box36647_4_gram436_run40Rows.map Grid.ofRows
private theorem box36647_4_gram436_run40_eq : (box36647_4_gram436_run32.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a4614251)) = box36647_4_gram436_run40 := by decide +kernel

private def box36647_4_gram436_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run40.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6))).map Grid.toRows)
private def box36647_4_gram436_run48 : Option (Grid 11) := box36647_4_gram436_run48Rows.map Grid.ofRows
private theorem box36647_4_gram436_run48_eq : (box36647_4_gram436_run40.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6)) = box36647_4_gram436_run48 := by decide +kernel

private def box36647_4_gram436_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run48.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a791))).map Grid.toRows)
private def box36647_4_gram436_run56 : Option (Grid 11) := box36647_4_gram436_run56Rows.map Grid.ofRows
private theorem box36647_4_gram436_run56_eq : (box36647_4_gram436_run48.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a791)) = box36647_4_gram436_run56 := by decide +kernel

private def box36647_4_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run56.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a87496429692763176))).map Grid.toRows)
private def box36647_4_gram436_run64 : Option (Grid 11) := box36647_4_gram436_run64Rows.map Grid.ofRows
private theorem box36647_4_gram436_run64_eq : (box36647_4_gram436_run56.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a87496429692763176)) = box36647_4_gram436_run64 := by decide +kernel

private def box36647_4_gram436_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run64.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742))).map Grid.toRows)
private def box36647_4_gram436_run72 : Option (Grid 11) := box36647_4_gram436_run72Rows.map Grid.ofRows
private theorem box36647_4_gram436_run72_eq : (box36647_4_gram436_run64.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5769471548273a243748243826372437261528742)) = box36647_4_gram436_run72 := by decide +kernel

private def box36647_4_gram436_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram436_run72.bind (run row36647Orientation.signs 7 0x3210328782a6317672a576947154))).map Grid.toRows)
private def box36647_4_gram436_run80 : Option (Grid 11) := box36647_4_gram436_run80Rows.map Grid.ofRows
private theorem box36647_4_gram436_run80_eq : (box36647_4_gram436_run72.bind (run row36647Orientation.signs 7 0x3210328782a6317672a576947154)) = box36647_4_gram436_run80 := by decide +kernel

private theorem box36647_4_gram436_run : box36647_4_gram434_right.bind (run row36647Orientation.signs 87 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184615281a921a9927691a47694a9649864) = box36647_4_gram436_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184615281a921a9927691a47694a9649864 box36647_4_gram436_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184 box36647_4_gram436_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a9749642969276 box36647_4_gram436_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691 box36647_4_gram436_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276 box36647_4_gram436_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a4614251 box36647_4_gram436_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6 box36647_4_gram436_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a791 box36647_4_gram436_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a87496429692763176 box36647_4_gram436_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x3210328782a6317672a5769471548273a243748243826372437261528742 box36647_4_gram436_run72_eq (box36647_4_gram436_run80_eq))))))))))

def box36647_4_gram436 : Tree 11 := .close 87 0x3210328782a6317672a5769471548273a243748243826372437261528742a3428732321063a8749642969276317672a592a421848254715463724372a7917691a39142513270312021a963a882a6749691a47154a34270427691a461425140518641321081a921a9749642969276916471544372a4526152504292a17691a96142513120321021a97496429692769164615292a17691a961312021656184615281a921a9927691a47694a9649864
private theorem box36647_4_gram436_checked : box36647_4_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram434_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram436_run (by decide +kernel)

def box36647_4_gram434 : Tree 11 := .split 2 0x91547154 4 6 (-170735203596236) box36647_4_gram435 box36647_4_gram436
private theorem box36647_4_gram434_checked : box36647_4_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram433_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram434_run box36647_4_gram434_left_eq box36647_4_gram434_right_eq box36647_4_gram435_checked box36647_4_gram436_checked

private def box36647_4_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram433_right.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175746591a4a9648654765491547154a451))).map Grid.toRows)
private def box36647_4_gram437_run0 : Option (Grid 11) := box36647_4_gram437_run0Rows.map Grid.ofRows
private theorem box36647_4_gram437_run0_eq : (box36647_4_gram433_right.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175746591a4a9648654765491547154a451)) = box36647_4_gram437_run0 := by decide +kernel

private def box36647_4_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram437_run0.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175))).map Grid.toRows)
private def box36647_4_gram437_run8 : Option (Grid 11) := box36647_4_gram437_run8Rows.map Grid.ofRows
private theorem box36647_4_gram437_run8_eq : (box36647_4_gram437_run0.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175)) = box36647_4_gram437_run8 := by decide +kernel

private def box36647_4_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram437_run8.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a961))).map Grid.toRows)
private def box36647_4_gram437_run16 : Option (Grid 11) := box36647_4_gram437_run16Rows.map Grid.ofRows
private theorem box36647_4_gram437_run16_eq : (box36647_4_gram437_run8.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a961)) = box36647_4_gram437_run16 := by decide +kernel

private def box36647_4_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram437_run16.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986))).map Grid.toRows)
private def box36647_4_gram437_run24 : Option (Grid 11) := box36647_4_gram437_run24Rows.map Grid.ofRows
private theorem box36647_4_gram437_run24_eq : (box36647_4_gram437_run16.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986)) = box36647_4_gram437_run24 := by decide +kernel

private def box36647_4_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram437_run24.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961))).map Grid.toRows)
private def box36647_4_gram437_run32 : Option (Grid 11) := box36647_4_gram437_run32Rows.map Grid.ofRows
private theorem box36647_4_gram437_run32_eq : (box36647_4_gram437_run24.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961)) = box36647_4_gram437_run32 := by decide +kernel

private def box36647_4_gram437_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram437_run32.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a93176))).map Grid.toRows)
private def box36647_4_gram437_run40 : Option (Grid 11) := box36647_4_gram437_run40Rows.map Grid.ofRows
private theorem box36647_4_gram437_run40_eq : (box36647_4_gram437_run32.bind (run row36647Orientation.signs 8 0x3120321021a9927632a491a431a443824251321021a93176)) = box36647_4_gram437_run40 := by decide +kernel

private def box36647_4_gram437_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram437_run40.bind (run row36647Orientation.signs 4 0x3120321021a99276))).map Grid.toRows)
private def box36647_4_gram437_run48 : Option (Grid 11) := box36647_4_gram437_run48Rows.map Grid.ofRows
private theorem box36647_4_gram437_run48_eq : (box36647_4_gram437_run40.bind (run row36647Orientation.signs 4 0x3120321021a99276)) = box36647_4_gram437_run48 := by decide +kernel

private theorem box36647_4_gram437_run : box36647_4_gram433_right.bind (run row36647Orientation.signs 52 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175746591a4a9648654765491547154a451) = box36647_4_gram437_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175746591a4a9648654765491547154a451 box36647_4_gram437_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175 box36647_4_gram437_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a961 box36647_4_gram437_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986 box36647_4_gram437_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961 box36647_4_gram437_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x3120321021a9927632a491a431a443824251321021a93176 box36647_4_gram437_run40_eq (box36647_4_gram437_run48_eq))))))

def box36647_4_gram437 : Tree 11 := .close 52 0x3120321021a9927632a491a431a443824251321021a9317663854285a475a2656184a7917691a961312081a921a965a863a885a682a6a986a385a26591a46184715481526152a96121a965a898a685a682a6829692766175746591a4a9648654765491547154a451
private theorem box36647_4_gram437_checked : box36647_4_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram433_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram437_run (by decide +kernel)

def box36647_4_gram433 : Tree 11 := .split 3 0x7465a2656152 4 5 (170735203596235) box36647_4_gram434 box36647_4_gram437
private theorem box36647_4_gram433_checked : box36647_4_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram432_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram433_run box36647_4_gram433_left_eq box36647_4_gram433_right_eq box36647_4_gram434_checked box36647_4_gram437_checked

private def box36647_4_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram432_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_4_gram438_run0 : Option (Grid 11) := box36647_4_gram438_run0Rows.map Grid.ofRows
private theorem box36647_4_gram438_run0_eq : (box36647_4_gram432_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_4_gram438_run0 := by decide +kernel

private theorem box36647_4_gram438_run : box36647_4_gram432_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_4_gram438_run0 :=
  box36647_4_gram438_run0_eq

def box36647_4_gram438 : Tree 11 := .close 1 0x6054
private theorem box36647_4_gram438_checked : box36647_4_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram432_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram438_run (by decide +kernel)

def box36647_4_gram432 : Tree 11 := .split 3 0xa49698648654 5 6 (142097496212166) box36647_4_gram433 box36647_4_gram438
private theorem box36647_4_gram432_checked : box36647_4_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram431_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram432_run box36647_4_gram432_left_eq box36647_4_gram432_right_eq box36647_4_gram433_checked box36647_4_gram438_checked

private def box36647_4_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram431_right.bind (run row36647Orientation.signs 2 0xa9649864))).map Grid.toRows)
private def box36647_4_gram439_run0 : Option (Grid 11) := box36647_4_gram439_run0Rows.map Grid.ofRows
private theorem box36647_4_gram439_run0_eq : (box36647_4_gram431_right.bind (run row36647Orientation.signs 2 0xa9649864)) = box36647_4_gram439_run0 := by decide +kernel

private theorem box36647_4_gram439_run : box36647_4_gram431_right.bind (run row36647Orientation.signs 2 0xa9649864) = box36647_4_gram439_run0 :=
  box36647_4_gram439_run0_eq

private def box36647_4_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram439_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram439_left : Option (Grid 11) := box36647_4_gram439_leftRows.map Grid.ofRows
private theorem box36647_4_gram439_left_eq : splitChild? row36647Orientation.signs box36647_4_gram439_run0 0 0 5 6 (145103347932143) false = box36647_4_gram439_left := by decide +kernel

private def box36647_4_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram439_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram439_right : Option (Grid 11) := box36647_4_gram439_rightRows.map Grid.ofRows
private theorem box36647_4_gram439_right_eq : splitChild? row36647Orientation.signs box36647_4_gram439_run0 0 0 5 6 (145103347932143) true = box36647_4_gram439_right := by decide +kernel

private def box36647_4_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram439_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_4_gram440_run0 : Option (Grid 11) := box36647_4_gram440_run0Rows.map Grid.ofRows
private theorem box36647_4_gram440_run0_eq : (box36647_4_gram439_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_4_gram440_run0 := by decide +kernel

private theorem box36647_4_gram440_run : box36647_4_gram439_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_4_gram440_run0 :=
  box36647_4_gram440_run0_eq

private def box36647_4_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram440_run0 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram440_left : Option (Grid 11) := box36647_4_gram440_leftRows.map Grid.ofRows
private theorem box36647_4_gram440_left_eq : splitChild? row36647Orientation.signs box36647_4_gram440_run0 0 0 4 5 (170735203596235) false = box36647_4_gram440_left := by decide +kernel

private def box36647_4_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram440_run0 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram440_right : Option (Grid 11) := box36647_4_gram440_rightRows.map Grid.ofRows
private theorem box36647_4_gram440_right_eq : splitChild? row36647Orientation.signs box36647_4_gram440_run0 0 0 4 5 (170735203596235) true = box36647_4_gram440_right := by decide +kernel

private def box36647_4_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram440_left.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a4769461946152a9617451215091a4619491545041))).map Grid.toRows)
private def box36647_4_gram441_run0 : Option (Grid 11) := box36647_4_gram441_run0Rows.map Grid.ofRows
private theorem box36647_4_gram441_run0_eq : (box36647_4_gram440_left.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a4769461946152a9617451215091a4619491545041)) = box36647_4_gram441_run0 := by decide +kernel

private def box36647_4_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run0.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a476946194))).map Grid.toRows)
private def box36647_4_gram441_run8 : Option (Grid 11) := box36647_4_gram441_run8Rows.map Grid.ofRows
private theorem box36647_4_gram441_run8_eq : (box36647_4_gram441_run0.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a476946194)) = box36647_4_gram441_run8 := by decide +kernel

private def box36647_4_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run8.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a461947154))).map Grid.toRows)
private def box36647_4_gram441_run16 : Option (Grid 11) := box36647_4_gram441_run16Rows.map Grid.ofRows
private theorem box36647_4_gram441_run16_eq : (box36647_4_gram441_run8.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a461947154)) = box36647_4_gram441_run16 := by decide +kernel

private def box36647_4_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run16.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a961))).map Grid.toRows)
private def box36647_4_gram441_run24 : Option (Grid 11) := box36647_4_gram441_run24Rows.map Grid.ofRows
private theorem box36647_4_gram441_run24_eq : (box36647_4_gram441_run16.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a961)) = box36647_4_gram441_run24 := by decide +kernel

private def box36647_4_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run24.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a9))).map Grid.toRows)
private def box36647_4_gram441_run32 : Option (Grid 11) := box36647_4_gram441_run32Rows.map Grid.ofRows
private theorem box36647_4_gram441_run32_eq : (box36647_4_gram441_run24.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a9)) = box36647_4_gram441_run32 := by decide +kernel

private def box36647_4_gram441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run32.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a46184))).map Grid.toRows)
private def box36647_4_gram441_run40 : Option (Grid 11) := box36647_4_gram441_run40Rows.map Grid.ofRows
private theorem box36647_4_gram441_run40_eq : (box36647_4_gram441_run32.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a46184)) = box36647_4_gram441_run40 := by decide +kernel

private def box36647_4_gram441_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run40.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a452))).map Grid.toRows)
private def box36647_4_gram441_run48 : Option (Grid 11) := box36647_4_gram441_run48Rows.map Grid.ofRows
private theorem box36647_4_gram441_run48_eq : (box36647_4_gram441_run40.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a452)) = box36647_4_gram441_run48 := by decide +kernel

private def box36647_4_gram441_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run48.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296))).map Grid.toRows)
private def box36647_4_gram441_run56 : Option (Grid 11) := box36647_4_gram441_run56Rows.map Grid.ofRows
private theorem box36647_4_gram441_run56_eq : (box36647_4_gram441_run48.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296)) = box36647_4_gram441_run56 := by decide +kernel

private def box36647_4_gram441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run56.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a461948254715421544372))).map Grid.toRows)
private def box36647_4_gram441_run64 : Option (Grid 11) := box36647_4_gram441_run64Rows.map Grid.ofRows
private theorem box36647_4_gram441_run64_eq : (box36647_4_gram441_run56.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a461948254715421544372)) = box36647_4_gram441_run64 := by decide +kernel

private def box36647_4_gram441_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run64.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296))).map Grid.toRows)
private def box36647_4_gram441_run72 : Option (Grid 11) := box36647_4_gram441_run72Rows.map Grid.ofRows
private theorem box36647_4_gram441_run72_eq : (box36647_4_gram441_run64.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296)) = box36647_4_gram441_run72 := by decide +kernel

private def box36647_4_gram441_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run72.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691))).map Grid.toRows)
private def box36647_4_gram441_run80 : Option (Grid 11) := box36647_4_gram441_run80Rows.map Grid.ofRows
private theorem box36647_4_gram441_run80_eq : (box36647_4_gram441_run72.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691)) = box36647_4_gram441_run80 := by decide +kernel

private def box36647_4_gram441_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run80.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a26482548672))).map Grid.toRows)
private def box36647_4_gram441_run88 : Option (Grid 11) := box36647_4_gram441_run88Rows.map Grid.ofRows
private theorem box36647_4_gram441_run88_eq : (box36647_4_gram441_run80.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a26482548672)) = box36647_4_gram441_run88 := by decide +kernel

private def box36647_4_gram441_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run88.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296))).map Grid.toRows)
private def box36647_4_gram441_run96 : Option (Grid 11) := box36647_4_gram441_run96Rows.map Grid.ofRows
private theorem box36647_4_gram441_run96_eq : (box36647_4_gram441_run88.bind (run row36647Orientation.signs 8 0xa0434382a342a042a461425140515021324021a982a64296)) = box36647_4_gram441_run96 := by decide +kernel

private def box36647_4_gram441_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram441_run96.bind (run row36647Orientation.signs 4 0xa0434382a342a042))).map Grid.toRows)
private def box36647_4_gram441_run104 : Option (Grid 11) := box36647_4_gram441_run104Rows.map Grid.ofRows
private theorem box36647_4_gram441_run104_eq : (box36647_4_gram441_run96.bind (run row36647Orientation.signs 4 0xa0434382a342a042)) = box36647_4_gram441_run104 := by decide +kernel

private theorem box36647_4_gram441_run : box36647_4_gram440_left.bind (run row36647Orientation.signs 108 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a4769461946152a9617451215091a4619491545041) = box36647_4_gram441_run104 :=
  run_from_eq row36647Orientation.signs 8 100 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a4769461946152a9617451215091a4619491545041 box36647_4_gram441_run0_eq (run_from_eq row36647Orientation.signs 8 92 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a476946194 box36647_4_gram441_run8_eq (run_from_eq row36647Orientation.signs 8 84 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a461947154 box36647_4_gram441_run16_eq (run_from_eq row36647Orientation.signs 8 76 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a961 box36647_4_gram441_run24_eq (run_from_eq row36647Orientation.signs 8 68 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a9 box36647_4_gram441_run32_eq (run_from_eq row36647Orientation.signs 8 60 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a46184 box36647_4_gram441_run40_eq (run_from_eq row36647Orientation.signs 8 52 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a452 box36647_4_gram441_run48_eq (run_from_eq row36647Orientation.signs 8 44 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296 box36647_4_gram441_run56_eq (run_from_eq row36647Orientation.signs 8 36 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a461948254715421544372 box36647_4_gram441_run64_eq (run_from_eq row36647Orientation.signs 8 28 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296 box36647_4_gram441_run72_eq (run_from_eq row36647Orientation.signs 8 20 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691 box36647_4_gram441_run80_eq (run_from_eq row36647Orientation.signs 8 12 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a26482548672 box36647_4_gram441_run88_eq (run_from_eq row36647Orientation.signs 8 4 0xa0434382a342a042a461425140515021324021a982a64296 box36647_4_gram441_run96_eq (box36647_4_gram441_run104_eq)))))))))))))

def box36647_4_gram441 : Tree 11 := .close 108 0xa0434382a342a042a461425140515021324021a982a64296927692a491a461a46194a2648254867243727462a45261528742764250427691a9614251405150413240321082a64296927692a491a46194825471542154437274628652a45250427691425140514296927692a491a48254715421547462a4525042769142513120429692a491a4618421548652a45261524251854181a921a94296927682a58254715492a17691a96174514251854181a921a991a4619471546152a052a96121a9927691a4769461946152a9617451215091a4619491545041
private theorem box36647_4_gram441_checked : box36647_4_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram440_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram441_run (by decide +kernel)

private def box36647_4_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram440_right.bind (run row36647Orientation.signs 8 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a46194615221a991a47694a96491547154a4517451))).map Grid.toRows)
private def box36647_4_gram442_run0 : Option (Grid 11) := box36647_4_gram442_run0Rows.map Grid.ofRows
private theorem box36647_4_gram442_run0_eq : (box36647_4_gram440_right.bind (run row36647Orientation.signs 8 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a46194615221a991a47694a96491547154a4517451)) = box36647_4_gram442_run0 := by decide +kernel

private def box36647_4_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram442_run0.bind (run row36647Orientation.signs 8 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a461946152))).map Grid.toRows)
private def box36647_4_gram442_run8 : Option (Grid 11) := box36647_4_gram442_run8Rows.map Grid.ofRows
private theorem box36647_4_gram442_run8_eq : (box36647_4_gram442_run0.bind (run row36647Orientation.signs 8 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a461946152)) = box36647_4_gram442_run8 := by decide +kernel

private def box36647_4_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram442_run8.bind (run row36647Orientation.signs 8 0x32103297319772a5719593a1a791a291a96195619541312021969276))).map Grid.toRows)
private def box36647_4_gram442_run16 : Option (Grid 11) := box36647_4_gram442_run16Rows.map Grid.ofRows
private theorem box36647_4_gram442_run16_eq : (box36647_4_gram442_run8.bind (run row36647Orientation.signs 8 0x32103297319772a5719593a1a791a291a96195619541312021969276)) = box36647_4_gram442_run16 := by decide +kernel

private def box36647_4_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram442_run16.bind (run row36647Orientation.signs 6 0x32103297319772a5719593a1))).map Grid.toRows)
private def box36647_4_gram442_run24 : Option (Grid 11) := box36647_4_gram442_run24Rows.map Grid.ofRows
private theorem box36647_4_gram442_run24_eq : (box36647_4_gram442_run16.bind (run row36647Orientation.signs 6 0x32103297319772a5719593a1)) = box36647_4_gram442_run24 := by decide +kernel

private theorem box36647_4_gram442_run : box36647_4_gram440_right.bind (run row36647Orientation.signs 30 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a46194615221a991a47694a96491547154a4517451) = box36647_4_gram442_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a46194615221a991a47694a96491547154a4517451 box36647_4_gram442_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a461946152 box36647_4_gram442_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x32103297319772a5719593a1a791a291a96195619541312021969276 box36647_4_gram442_run16_eq (box36647_4_gram442_run24_eq)))

def box36647_4_gram442 : Tree 11 := .close 30 0x32103297319772a5719593a1a791a291a9619561954131202196927692a491a4a961a461425161a46194615221a991a47694a96491547154a4517451
private theorem box36647_4_gram442_checked : box36647_4_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram440_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram442_run (by decide +kernel)

def box36647_4_gram440 : Tree 11 := .split 2 0xa2656152 4 5 (170735203596235) box36647_4_gram441 box36647_4_gram442
private theorem box36647_4_gram440_checked : box36647_4_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram439_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram440_run box36647_4_gram440_left_eq box36647_4_gram440_right_eq box36647_4_gram441_checked box36647_4_gram442_checked

private def box36647_4_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram439_right.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9927642a57465a26591a4915495627652))).map Grid.toRows)
private def box36647_4_gram443_run0 : Option (Grid 11) := box36647_4_gram443_run0Rows.map Grid.ofRows
private theorem box36647_4_gram443_run0_eq : (box36647_4_gram439_right.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9927642a57465a26591a4915495627652)) = box36647_4_gram443_run0 := by decide +kernel

private def box36647_4_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run0.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9))).map Grid.toRows)
private def box36647_4_gram443_run8 : Option (Grid 11) := box36647_4_gram443_run8Rows.map Grid.ofRows
private theorem box36647_4_gram443_run8_eq : (box36647_4_gram443_run0.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9)) = box36647_4_gram443_run8 := by decide +kernel

private def box36647_4_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run8.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a442514296))).map Grid.toRows)
private def box36647_4_gram443_run16 : Option (Grid 11) := box36647_4_gram443_run16Rows.map Grid.ofRows
private theorem box36647_4_gram443_run16_eq : (box36647_4_gram443_run8.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a442514296)) = box36647_4_gram443_run16 := by decide +kernel

private def box36647_4_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run16.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a4))).map Grid.toRows)
private def box36647_4_gram443_run24 : Option (Grid 11) := box36647_4_gram443_run24Rows.map Grid.ofRows
private theorem box36647_4_gram443_run24_eq : (box36647_4_gram443_run16.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a4)) = box36647_4_gram443_run24 := by decide +kernel

private def box36647_4_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run24.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961))).map Grid.toRows)
private def box36647_4_gram443_run32 : Option (Grid 11) := box36647_4_gram443_run32Rows.map Grid.ofRows
private theorem box36647_4_gram443_run32_eq : (box36647_4_gram443_run24.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961)) = box36647_4_gram443_run32 := by decide +kernel

private def box36647_4_gram443_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run32.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a9614251))).map Grid.toRows)
private def box36647_4_gram443_run40 : Option (Grid 11) := box36647_4_gram443_run40Rows.map Grid.ofRows
private theorem box36647_4_gram443_run40_eq : (box36647_4_gram443_run32.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a9614251)) = box36647_4_gram443_run40 := by decide +kernel

private def box36647_4_gram443_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run40.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961))).map Grid.toRows)
private def box36647_4_gram443_run48 : Option (Grid 11) := box36647_4_gram443_run48Rows.map Grid.ofRows
private theorem box36647_4_gram443_run48_eq : (box36647_4_gram443_run40.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961)) = box36647_4_gram443_run48 := by decide +kernel

private def box36647_4_gram443_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run48.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961))).map Grid.toRows)
private def box36647_4_gram443_run56 : Option (Grid 11) := box36647_4_gram443_run56Rows.map Grid.ofRows
private theorem box36647_4_gram443_run56_eq : (box36647_4_gram443_run48.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961)) = box36647_4_gram443_run56 := by decide +kernel

private def box36647_4_gram443_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run56.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a4526152))).map Grid.toRows)
private def box36647_4_gram443_run64 : Option (Grid 11) := box36647_4_gram443_run64Rows.map Grid.ofRows
private theorem box36647_4_gram443_run64_eq : (box36647_4_gram443_run56.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a4526152)) = box36647_4_gram443_run64 := by decide +kernel

private def box36647_4_gram443_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run64.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1))).map Grid.toRows)
private def box36647_4_gram443_run72 : Option (Grid 11) := box36647_4_gram443_run72Rows.map Grid.ofRows
private theorem box36647_4_gram443_run72_eq : (box36647_4_gram443_run64.bind (run row36647Orientation.signs 8 0x21a9a2964296927676a591a4a4526152a74292a1)) = box36647_4_gram443_run72 := by decide +kernel

private def box36647_4_gram443_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_run72.bind (run row36647Orientation.signs 2 0x21a9a296))).map Grid.toRows)
private def box36647_4_gram443_run80 : Option (Grid 11) := box36647_4_gram443_run80Rows.map Grid.ofRows
private theorem box36647_4_gram443_run80_eq : (box36647_4_gram443_run72.bind (run row36647Orientation.signs 2 0x21a9a296)) = box36647_4_gram443_run80 := by decide +kernel

private theorem box36647_4_gram443_run : box36647_4_gram439_right.bind (run row36647Orientation.signs 82 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9927642a57465a26591a4915495627652) = box36647_4_gram443_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9927642a57465a26591a4915495627652 box36647_4_gram443_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9 box36647_4_gram443_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a442514296 box36647_4_gram443_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a4 box36647_4_gram443_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961 box36647_4_gram443_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a9614251 box36647_4_gram443_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961 box36647_4_gram443_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961 box36647_4_gram443_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a4526152 box36647_4_gram443_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x21a9a2964296927676a591a4a4526152a74292a1 box36647_4_gram443_run72_eq (box36647_4_gram443_run80_eq))))))))))

private def box36647_4_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram443_run80 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram443_left : Option (Grid 11) := box36647_4_gram443_leftRows.map Grid.ofRows
private theorem box36647_4_gram443_left_eq : splitChild? row36647Orientation.signs box36647_4_gram443_run80 0 0 4 5 (170735203596235) false = box36647_4_gram443_left := by decide +kernel

private def box36647_4_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram443_run80 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram443_right : Option (Grid 11) := box36647_4_gram443_rightRows.map Grid.ofRows
private theorem box36647_4_gram443_right_eq : splitChild? row36647Orientation.signs box36647_4_gram443_run80 0 0 4 5 (170735203596235) true = box36647_4_gram443_right := by decide +kernel

private def box36647_4_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_left.bind (run row36647Orientation.signs 8 0x4296927676a592a4a794a264a49264927462a452645292a1a9614251))).map Grid.toRows)
private def box36647_4_gram444_run0 : Option (Grid 11) := box36647_4_gram444_run0Rows.map Grid.ofRows
private theorem box36647_4_gram444_run0_eq : (box36647_4_gram443_left.bind (run row36647Orientation.signs 8 0x4296927676a592a4a794a264a49264927462a452645292a1a9614251)) = box36647_4_gram444_run0 := by decide +kernel

private def box36647_4_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram444_run0.bind (run row36647Orientation.signs 6 0x4296927676a592a4a794a264))).map Grid.toRows)
private def box36647_4_gram444_run8 : Option (Grid 11) := box36647_4_gram444_run8Rows.map Grid.ofRows
private theorem box36647_4_gram444_run8_eq : (box36647_4_gram444_run0.bind (run row36647Orientation.signs 6 0x4296927676a592a4a794a264)) = box36647_4_gram444_run8 := by decide +kernel

private theorem box36647_4_gram444_run : box36647_4_gram443_left.bind (run row36647Orientation.signs 14 0x4296927676a592a4a794a264a49264927462a452645292a1a9614251) = box36647_4_gram444_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x4296927676a592a4a794a264a49264927462a452645292a1a9614251 box36647_4_gram444_run0_eq (box36647_4_gram444_run8_eq)

def box36647_4_gram444 : Tree 11 := .close 14 0x4296927676a592a4a794a264a49264927462a452645292a1a9614251
private theorem box36647_4_gram444_checked : box36647_4_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram443_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram444_run (by decide +kernel)

private def box36647_4_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram443_right.bind (run row36647Orientation.signs 8 0xa28686a582a5a265859498648654a254825495626452654242a1a451))).map Grid.toRows)
private def box36647_4_gram445_run0 : Option (Grid 11) := box36647_4_gram445_run0Rows.map Grid.ofRows
private theorem box36647_4_gram445_run0_eq : (box36647_4_gram443_right.bind (run row36647Orientation.signs 8 0xa28686a582a5a265859498648654a254825495626452654242a1a451)) = box36647_4_gram445_run0 := by decide +kernel

private def box36647_4_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram445_run0.bind (run row36647Orientation.signs 6 0xa28686a582a5a26585949864))).map Grid.toRows)
private def box36647_4_gram445_run8 : Option (Grid 11) := box36647_4_gram445_run8Rows.map Grid.ofRows
private theorem box36647_4_gram445_run8_eq : (box36647_4_gram445_run0.bind (run row36647Orientation.signs 6 0xa28686a582a5a26585949864)) = box36647_4_gram445_run8 := by decide +kernel

private theorem box36647_4_gram445_run : box36647_4_gram443_right.bind (run row36647Orientation.signs 14 0xa28686a582a5a265859498648654a254825495626452654242a1a451) = box36647_4_gram445_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa28686a582a5a265859498648654a254825495626452654242a1a451 box36647_4_gram445_run0_eq (box36647_4_gram445_run8_eq)

def box36647_4_gram445 : Tree 11 := .close 14 0xa28686a582a5a265859498648654a254825495626452654242a1a451
private theorem box36647_4_gram445_checked : box36647_4_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram443_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram445_run (by decide +kernel)

def box36647_4_gram443 : Tree 11 := .split 82 0x21a9a2964296927676a591a4a4526152a74292a1a961425121a9a296429691a4a452615292a1a961425121a9a254a4526152a961425121a9429691a4a452615292a1a961425121a991a46194a4526152a961425121a9429691a46194a452615292a1a961425121a9429691a4619492a1a96191a46152a96121a46152425121a4425142969276617521a47694715492a1425121a9927642a57465a26591a4915495627652 4 5 (170735203596235) box36647_4_gram444 box36647_4_gram445
private theorem box36647_4_gram443_checked : box36647_4_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram439_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram443_run box36647_4_gram443_left_eq box36647_4_gram443_right_eq box36647_4_gram444_checked box36647_4_gram445_checked

def box36647_4_gram439 : Tree 11 := .split 2 0xa9649864 5 6 (145103347932143) box36647_4_gram440 box36647_4_gram443
private theorem box36647_4_gram439_checked : box36647_4_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram431_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram439_run box36647_4_gram439_left_eq box36647_4_gram439_right_eq box36647_4_gram440_checked box36647_4_gram443_checked

def box36647_4_gram431 : Tree 11 := .split 7 0x21509541504140515041a4514051 4 6 (-145103347932144) box36647_4_gram432 box36647_4_gram439
theorem box36647_4_gram431_checked : box36647_4_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram391_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram431_run box36647_4_gram431_left_eq box36647_4_gram431_right_eq box36647_4_gram432_checked box36647_4_gram439_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
