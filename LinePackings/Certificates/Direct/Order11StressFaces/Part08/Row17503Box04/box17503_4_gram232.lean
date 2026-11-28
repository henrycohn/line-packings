module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram206_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_4_gram232_run0 : Option (Grid 11) := box17503_4_gram232_run0Rows.map Grid.ofRows
private theorem box17503_4_gram232_run0_eq : (box17503_4_gram206_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_4_gram232_run0 := by decide +kernel

private theorem box17503_4_gram232_run : box17503_4_gram206_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_4_gram232_run0 :=
  box17503_4_gram232_run0_eq

private def box17503_4_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram232_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram232_left : Option (Grid 11) := box17503_4_gram232_leftRows.map Grid.ofRows
private theorem box17503_4_gram232_left_eq : splitChild? row17503Orientation.signs box17503_4_gram232_run0 0 0 1 8 (171556306646228) false = box17503_4_gram232_left := by decide +kernel

private def box17503_4_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram232_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram232_right : Option (Grid 11) := box17503_4_gram232_rightRows.map Grid.ofRows
private theorem box17503_4_gram232_right_eq : splitChild? row17503Orientation.signs box17503_4_gram232_run0 0 0 1 8 (171556306646228) true = box17503_4_gram232_right := by decide +kernel

private def box17503_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram232_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_4_gram233_run0 : Option (Grid 11) := box17503_4_gram233_run0Rows.map Grid.ofRows
private theorem box17503_4_gram233_run0_eq : (box17503_4_gram232_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_4_gram233_run0 := by decide +kernel

private theorem box17503_4_gram233_run : box17503_4_gram232_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_4_gram233_run0 :=
  box17503_4_gram233_run0_eq

private def box17503_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram233_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram233_left : Option (Grid 11) := box17503_4_gram233_leftRows.map Grid.ofRows
private theorem box17503_4_gram233_left_eq : splitChild? row17503Orientation.signs box17503_4_gram233_run0 0 0 1 10 (81023708771912) false = box17503_4_gram233_left := by decide +kernel

private def box17503_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram233_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram233_right : Option (Grid 11) := box17503_4_gram233_rightRows.map Grid.ofRows
private theorem box17503_4_gram233_right_eq : splitChild? row17503Orientation.signs box17503_4_gram233_run0 0 0 1 10 (81023708771912) true = box17503_4_gram233_right := by decide +kernel

private def box17503_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram233_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a8918487a384a1a381a081a371a041))).map Grid.toRows)
private def box17503_4_gram234_run0 : Option (Grid 11) := box17503_4_gram234_run0Rows.map Grid.ofRows
private theorem box17503_4_gram234_run0_eq : (box17503_4_gram233_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a8918487a384a1a381a081a371a041)) = box17503_4_gram234_run0 := by decide +kernel

private def box17503_4_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram234_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a1))).map Grid.toRows)
private def box17503_4_gram234_run8 : Option (Grid 11) := box17503_4_gram234_run8Rows.map Grid.ofRows
private theorem box17503_4_gram234_run8_eq : (box17503_4_gram234_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a1)) = box17503_4_gram234_run8 := by decide +kernel

private def box17503_4_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram234_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a1))).map Grid.toRows)
private def box17503_4_gram234_run16 : Option (Grid 11) := box17503_4_gram234_run16Rows.map Grid.ofRows
private theorem box17503_4_gram234_run16_eq : (box17503_4_gram234_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a1)) = box17503_4_gram234_run16 := by decide +kernel

private def box17503_4_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram234_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a974))).map Grid.toRows)
private def box17503_4_gram234_run24 : Option (Grid 11) := box17503_4_gram234_run24Rows.map Grid.ofRows
private theorem box17503_4_gram234_run24_eq : (box17503_4_gram234_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a974)) = box17503_4_gram234_run24 := by decide +kernel

private def box17503_4_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram234_run24.bind (run row17503Orientation.signs 6 0x976297a192a1a2517251a921))).map Grid.toRows)
private def box17503_4_gram234_run32 : Option (Grid 11) := box17503_4_gram234_run32Rows.map Grid.ofRows
private theorem box17503_4_gram234_run32_eq : (box17503_4_gram234_run24.bind (run row17503Orientation.signs 6 0x976297a192a1a2517251a921)) = box17503_4_gram234_run32 := by decide +kernel

private theorem box17503_4_gram234_run : box17503_4_gram233_left.bind (run row17503Orientation.signs 38 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a8918487a384a1a381a081a371a041) = box17503_4_gram234_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a8918487a384a1a381a081a371a041 box17503_4_gram234_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a1 box17503_4_gram234_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a1 box17503_4_gram234_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a974 box17503_4_gram234_run24_eq (box17503_4_gram234_run32_eq))))

def box17503_4_gram234 : Tree 11 := .close 38 0x976297a192a1a2517251a92121a021a951879276a28597a491a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a8918487a384a1a381a081a371a041
private theorem box17503_4_gram234_checked : box17503_4_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram233_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram234_run (by decide +kernel)

private def box17503_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram233_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371))).map Grid.toRows)
private def box17503_4_gram235_run0 : Option (Grid 11) := box17503_4_gram235_run0Rows.map Grid.ofRows
private theorem box17503_4_gram235_run0_eq : (box17503_4_gram233_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371)) = box17503_4_gram235_run0 := by decide +kernel

private theorem box17503_4_gram235_run : box17503_4_gram233_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371) = box17503_4_gram235_run0 :=
  box17503_4_gram235_run0_eq

private def box17503_4_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram235_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram235_left : Option (Grid 11) := box17503_4_gram235_leftRows.map Grid.ofRows
private theorem box17503_4_gram235_left_eq : splitChild? row17503Orientation.signs box17503_4_gram235_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram235_left := by decide +kernel

private def box17503_4_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram235_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram235_right : Option (Grid 11) := box17503_4_gram235_rightRows.map Grid.ofRows
private theorem box17503_4_gram235_right_eq : splitChild? row17503Orientation.signs box17503_4_gram235_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram235_right := by decide +kernel

private def box17503_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram235_left.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a85187938487a1438175a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram236_run0 : Option (Grid 11) := box17503_4_gram236_run0Rows.map Grid.ofRows
private theorem box17503_4_gram236_run0_eq : (box17503_4_gram235_left.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a85187938487a1438175a8918487a384a1a381a081)) = box17503_4_gram236_run0 := by decide +kernel

private def box17503_4_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram236_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a851879384))).map Grid.toRows)
private def box17503_4_gram236_run8 : Option (Grid 11) := box17503_4_gram236_run8Rows.map Grid.ofRows
private theorem box17503_4_gram236_run8_eq : (box17503_4_gram236_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a851879384)) = box17503_4_gram236_run8 := by decide +kernel

private def box17503_4_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram236_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a4))).map Grid.toRows)
private def box17503_4_gram236_run16 : Option (Grid 11) := box17503_4_gram236_run16Rows.map Grid.ofRows
private theorem box17503_4_gram236_run16_eq : (box17503_4_gram236_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a4)) = box17503_4_gram236_run16 := by decide +kernel

private def box17503_4_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram236_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a285))).map Grid.toRows)
private def box17503_4_gram236_run24 : Option (Grid 11) := box17503_4_gram236_run24Rows.map Grid.ofRows
private theorem box17503_4_gram236_run24_eq : (box17503_4_gram236_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a285)) = box17503_4_gram236_run24 := by decide +kernel

private def box17503_4_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram236_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a14251))).map Grid.toRows)
private def box17503_4_gram236_run32 : Option (Grid 11) := box17503_4_gram236_run32Rows.map Grid.ofRows
private theorem box17503_4_gram236_run32_eq : (box17503_4_gram236_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928582949543924392a142a14251)) = box17503_4_gram236_run32 := by decide +kernel

private def box17503_4_gram236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram236_run32.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_4_gram236_run40 : Option (Grid 11) := box17503_4_gram236_run40Rows.map Grid.ofRows
private theorem box17503_4_gram236_run40_eq : (box17503_4_gram236_run32.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_4_gram236_run40 := by decide +kernel

private theorem box17503_4_gram236_run : box17503_4_gram235_left.bind (run row17503Orientation.signs 42 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a85187938487a1438175a8918487a384a1a381a081) = box17503_4_gram236_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a85187938487a1438175a8918487a384a1a381a081 box17503_4_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a851879384 box17503_4_gram236_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a4 box17503_4_gram236_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a285 box17503_4_gram236_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285928582949543924392a142a14251 box17503_4_gram236_run32_eq (box17503_4_gram236_run40_eq)))))

def box17503_4_gram236 : Tree 11 := .close 42 0x21a77296a285928582949543924392a142a1425182a021a0321021a953a842989276a28597a4a97474a1725182a082a597a471a475a174a154a17481a25151a85187938487a1438175a8918487a384a1a381a081
private theorem box17503_4_gram236_checked : box17503_4_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram235_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram236_run (by decide +kernel)

private def box17503_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram235_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a17481a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram237_run0 : Option (Grid 11) := box17503_4_gram237_run0Rows.map Grid.ofRows
private theorem box17503_4_gram237_run0_eq : (box17503_4_gram235_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a17481a25151a8918487a384a1a381a081)) = box17503_4_gram237_run0 := by decide +kernel

private def box17503_4_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram237_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a1))).map Grid.toRows)
private def box17503_4_gram237_run8 : Option (Grid 11) := box17503_4_gram237_run8Rows.map Grid.ofRows
private theorem box17503_4_gram237_run8_eq : (box17503_4_gram237_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a1)) = box17503_4_gram237_run8 := by decide +kernel

private def box17503_4_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram237_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a0))).map Grid.toRows)
private def box17503_4_gram237_run16 : Option (Grid 11) := box17503_4_gram237_run16Rows.map Grid.ofRows
private theorem box17503_4_gram237_run16_eq : (box17503_4_gram237_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a0)) = box17503_4_gram237_run16 := by decide +kernel

private def box17503_4_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram237_run16.bind (run row17503Orientation.signs 5 0x92a1a251a92121a05120))).map Grid.toRows)
private def box17503_4_gram237_run24 : Option (Grid 11) := box17503_4_gram237_run24Rows.map Grid.ofRows
private theorem box17503_4_gram237_run24_eq : (box17503_4_gram237_run16.bind (run row17503Orientation.signs 5 0x92a1a251a92121a05120)) = box17503_4_gram237_run24 := by decide +kernel

private theorem box17503_4_gram237_run : box17503_4_gram235_right.bind (run row17503Orientation.signs 29 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a17481a25151a8918487a384a1a381a081) = box17503_4_gram237_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a17481a25151a8918487a384a1a381a081 box17503_4_gram237_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a1 box17503_4_gram237_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a0 box17503_4_gram237_run16_eq (box17503_4_gram237_run24_eq)))

def box17503_4_gram237 : Tree 11 := .close 29 0x92a1a251a92121a0512021a99276a285728597a4a97474a182a050a8a08782a597a471a487a175a174a17481a25151a8918487a384a1a381a081
private theorem box17503_4_gram237_checked : box17503_4_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram235_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram237_run (by decide +kernel)

def box17503_4_gram235 : Tree 11 := .split 4 0xa03151a4a381a371 8 10 (-106655564436006) box17503_4_gram236 box17503_4_gram237
private theorem box17503_4_gram235_checked : box17503_4_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram233_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram235_run box17503_4_gram235_left_eq box17503_4_gram235_right_eq box17503_4_gram236_checked box17503_4_gram237_checked

def box17503_4_gram233 : Tree 11 := .split 3 0x408184a18031 1 10 (81023708771912) box17503_4_gram234 box17503_4_gram235
private theorem box17503_4_gram233_checked : box17503_4_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram232_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram233_run box17503_4_gram233_left_eq box17503_4_gram233_right_eq box17503_4_gram234_checked box17503_4_gram235_checked

private def box17503_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram232_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_4_gram238_run0 : Option (Grid 11) := box17503_4_gram238_run0Rows.map Grid.ofRows
private theorem box17503_4_gram238_run0_eq : (box17503_4_gram232_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram238_run0 := by decide +kernel

private theorem box17503_4_gram238_run : box17503_4_gram232_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram238_run0 :=
  box17503_4_gram238_run0_eq

private def box17503_4_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram238_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram238_left : Option (Grid 11) := box17503_4_gram238_leftRows.map Grid.ofRows
private theorem box17503_4_gram238_left_eq : splitChild? row17503Orientation.signs box17503_4_gram238_run0 0 0 1 10 (81023708771912) false = box17503_4_gram238_left := by decide +kernel

private def box17503_4_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram238_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram238_right : Option (Grid 11) := box17503_4_gram238_rightRows.map Grid.ofRows
private theorem box17503_4_gram238_right_eq : splitChild? row17503Orientation.signs box17503_4_gram238_run0 0 0 1 10 (81023708771912) true = box17503_4_gram238_right := by decide +kernel

private def box17503_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram238_left.bind (run row17503Orientation.signs 3 0x75a151a8a371))).map Grid.toRows)
private def box17503_4_gram239_run0 : Option (Grid 11) := box17503_4_gram239_run0Rows.map Grid.ofRows
private theorem box17503_4_gram239_run0_eq : (box17503_4_gram238_left.bind (run row17503Orientation.signs 3 0x75a151a8a371)) = box17503_4_gram239_run0 := by decide +kernel

private theorem box17503_4_gram239_run : box17503_4_gram238_left.bind (run row17503Orientation.signs 3 0x75a151a8a371) = box17503_4_gram239_run0 :=
  box17503_4_gram239_run0_eq

private def box17503_4_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram239_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram239_left : Option (Grid 11) := box17503_4_gram239_leftRows.map Grid.ofRows
private theorem box17503_4_gram239_left_eq : splitChild? row17503Orientation.signs box17503_4_gram239_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram239_left := by decide +kernel

private def box17503_4_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram239_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram239_right : Option (Grid 11) := box17503_4_gram239_rightRows.map Grid.ofRows
private theorem box17503_4_gram239_right_eq : splitChild? row17503Orientation.signs box17503_4_gram239_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram239_right := by decide +kernel

private def box17503_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram239_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_4_gram240_run0 : Option (Grid 11) := box17503_4_gram240_run0Rows.map Grid.ofRows
private theorem box17503_4_gram240_run0_eq : (box17503_4_gram239_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_4_gram240_run0 := by decide +kernel

private theorem box17503_4_gram240_run : box17503_4_gram239_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_4_gram240_run0 :=
  box17503_4_gram240_run0_eq

private def box17503_4_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram240_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram240_left : Option (Grid 11) := box17503_4_gram240_leftRows.map Grid.ofRows
private theorem box17503_4_gram240_left_eq : splitChild? row17503Orientation.signs box17503_4_gram240_run0 0 0 1 8 (183961682953278) false = box17503_4_gram240_left := by decide +kernel

private def box17503_4_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram240_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram240_right : Option (Grid 11) := box17503_4_gram240_rightRows.map Grid.ofRows
private theorem box17503_4_gram240_right_eq : splitChild? row17503Orientation.signs box17503_4_gram240_run0 0 0 1 8 (183961682953278) true = box17503_4_gram240_right := by decide +kernel

private def box17503_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram240_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram241_run0 : Option (Grid 11) := box17503_4_gram241_run0Rows.map Grid.ofRows
private theorem box17503_4_gram241_run0_eq : (box17503_4_gram240_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031)) = box17503_4_gram241_run0 := by decide +kernel

private def box17503_4_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram241_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a8))).map Grid.toRows)
private def box17503_4_gram241_run8 : Option (Grid 11) := box17503_4_gram241_run8Rows.map Grid.ofRows
private theorem box17503_4_gram241_run8_eq : (box17503_4_gram241_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a8)) = box17503_4_gram241_run8 := by decide +kernel

private def box17503_4_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram241_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_4_gram241_run16 : Option (Grid 11) := box17503_4_gram241_run16Rows.map Grid.ofRows
private theorem box17503_4_gram241_run16_eq : (box17503_4_gram241_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_4_gram241_run16 := by decide +kernel

private theorem box17503_4_gram241_run : box17503_4_gram240_left.bind (run row17503Orientation.signs 17 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031) = box17503_4_gram241_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031 box17503_4_gram241_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a172a1a251a941215051a8 box17503_4_gram241_run8_eq (box17503_4_gram241_run16_eq))

def box17503_4_gram241 : Tree 11 := .close 17 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031
private theorem box17503_4_gram241_checked : box17503_4_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram240_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram241_run (by decide +kernel)

private def box17503_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram240_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150512053a891a851a850a884a1a0818031))).map Grid.toRows)
private def box17503_4_gram242_run0 : Option (Grid 11) := box17503_4_gram242_run0Rows.map Grid.ofRows
private theorem box17503_4_gram242_run0_eq : (box17503_4_gram240_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150512053a891a851a850a884a1a0818031)) = box17503_4_gram242_run0 := by decide +kernel

private def box17503_4_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram242_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150))).map Grid.toRows)
private def box17503_4_gram242_run8 : Option (Grid 11) := box17503_4_gram242_run8Rows.map Grid.ofRows
private theorem box17503_4_gram242_run8_eq : (box17503_4_gram242_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150)) = box17503_4_gram242_run8 := by decide +kernel

private def box17503_4_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram242_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8))).map Grid.toRows)
private def box17503_4_gram242_run16 : Option (Grid 11) := box17503_4_gram242_run16Rows.map Grid.ofRows
private theorem box17503_4_gram242_run16_eq : (box17503_4_gram242_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8)) = box17503_4_gram242_run16 := by decide +kernel

private def box17503_4_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram242_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a8))).map Grid.toRows)
private def box17503_4_gram242_run24 : Option (Grid 11) := box17503_4_gram242_run24Rows.map Grid.ofRows
private theorem box17503_4_gram242_run24_eq : (box17503_4_gram242_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a091a8)) = box17503_4_gram242_run24 := by decide +kernel

private def box17503_4_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram242_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram242_run32 : Option (Grid 11) := box17503_4_gram242_run32Rows.map Grid.ofRows
private theorem box17503_4_gram242_run32_eq : (box17503_4_gram242_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram242_run32 := by decide +kernel

private theorem box17503_4_gram242_run : box17503_4_gram240_right.bind (run row17503Orientation.signs 33 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150512053a891a851a850a884a1a0818031) = box17503_4_gram242_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150512053a891a851a850a884a1a0818031 box17503_4_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150 box17503_4_gram242_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8 box17503_4_gram242_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094409390a2905292a1a251a94121a091a8 box17503_4_gram242_run24_eq (box17503_4_gram242_run32_eq))))

def box17503_4_gram242 : Tree 11 := .close 33 0x8094409390a2905292a1a251a94121a091a89276a985954354a1a2517251403151a8938497a175a190a14381a94190412150512053a891a851a850a884a1a0818031
private theorem box17503_4_gram242_checked : box17503_4_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram240_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram242_run (by decide +kernel)

def box17503_4_gram240 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (183961682953278) box17503_4_gram241 box17503_4_gram242
private theorem box17503_4_gram240_checked : box17503_4_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram239_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram240_run box17503_4_gram240_left_eq box17503_4_gram240_right_eq box17503_4_gram241_checked box17503_4_gram242_checked

private def box17503_4_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram239_right.bind (run row17503Orientation.signs 4 0x518353a8a083a381))).map Grid.toRows)
private def box17503_4_gram243_run0 : Option (Grid 11) := box17503_4_gram243_run0Rows.map Grid.ofRows
private theorem box17503_4_gram243_run0_eq : (box17503_4_gram239_right.bind (run row17503Orientation.signs 4 0x518353a8a083a381)) = box17503_4_gram243_run0 := by decide +kernel

private theorem box17503_4_gram243_run : box17503_4_gram239_right.bind (run row17503Orientation.signs 4 0x518353a8a083a381) = box17503_4_gram243_run0 :=
  box17503_4_gram243_run0_eq

private def box17503_4_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram243_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram243_left : Option (Grid 11) := box17503_4_gram243_leftRows.map Grid.ofRows
private theorem box17503_4_gram243_left_eq : splitChild? row17503Orientation.signs box17503_4_gram243_run0 0 0 1 8 (183961682953278) false = box17503_4_gram243_left := by decide +kernel

private def box17503_4_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram243_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram243_right : Option (Grid 11) := box17503_4_gram243_rightRows.map Grid.ofRows
private theorem box17503_4_gram243_right_eq : splitChild? row17503Orientation.signs box17503_4_gram243_run0 0 0 1 8 (183961682953278) true = box17503_4_gram243_right := by decide +kernel

private def box17503_4_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram243_left.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_4_gram244_run0 : Option (Grid 11) := box17503_4_gram244_run0Rows.map Grid.ofRows
private theorem box17503_4_gram244_run0_eq : (box17503_4_gram243_left.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_4_gram244_run0 := by decide +kernel

private def box17503_4_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram244_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a981))).map Grid.toRows)
private def box17503_4_gram244_run8 : Option (Grid 11) := box17503_4_gram244_run8Rows.map Grid.ofRows
private theorem box17503_4_gram244_run8_eq : (box17503_4_gram244_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a981)) = box17503_4_gram244_run8 := by decide +kernel

private theorem box17503_4_gram244_run : box17503_4_gram243_left.bind (run row17503Orientation.signs 16 0x21a721977296927697a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_4_gram244_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a721977296927697a192a172a1a981a251215051a850a8918484a1a0818031 box17503_4_gram244_run0_eq (box17503_4_gram244_run8_eq)

def box17503_4_gram244 : Tree 11 := .close 16 0x21a721977296927697a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_4_gram244_checked : box17503_4_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram243_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram244_run (by decide +kernel)

private def box17503_4_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram243_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215091a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_4_gram245_run0 : Option (Grid 11) := box17503_4_gram245_run0Rows.map Grid.ofRows
private theorem box17503_4_gram245_run0_eq : (box17503_4_gram243_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215091a851a850a89384918484a14381a0818031)) = box17503_4_gram245_run0 := by decide +kernel

private def box17503_4_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram245_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215091a8))).map Grid.toRows)
private def box17503_4_gram245_run8 : Option (Grid 11) := box17503_4_gram245_run8Rows.map Grid.ofRows
private theorem box17503_4_gram245_run8_eq : (box17503_4_gram245_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215091a8)) = box17503_4_gram245_run8 := by decide +kernel

private def box17503_4_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram245_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543))).map Grid.toRows)
private def box17503_4_gram245_run16 : Option (Grid 11) := box17503_4_gram245_run16Rows.map Grid.ofRows
private theorem box17503_4_gram245_run16_eq : (box17503_4_gram245_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543)) = box17503_4_gram245_run16 := by decide +kernel

private theorem box17503_4_gram245_run : box17503_4_gram243_right.bind (run row17503Orientation.signs 22 0x8051512021a99276a985954397a154a172a14381a251a941215091a851a850a89384918484a14381a0818031) = box17503_4_gram245_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8051512021a99276a985954397a154a172a14381a251a941215091a851a850a89384918484a14381a0818031 box17503_4_gram245_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8051512021a99276a985954397a154a172a14381a251a941215091a8 box17503_4_gram245_run8_eq (box17503_4_gram245_run16_eq))

def box17503_4_gram245 : Tree 11 := .close 22 0x8051512021a99276a985954397a154a172a14381a251a941215091a851a850a89384918484a14381a0818031
private theorem box17503_4_gram245_checked : box17503_4_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram243_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram245_run (by decide +kernel)

def box17503_4_gram243 : Tree 11 := .split 4 0x518353a8a083a381 1 8 (183961682953278) box17503_4_gram244 box17503_4_gram245
private theorem box17503_4_gram243_checked : box17503_4_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram239_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram243_run box17503_4_gram243_left_eq box17503_4_gram243_right_eq box17503_4_gram244_checked box17503_4_gram245_checked

def box17503_4_gram239 : Tree 11 := .split 3 0x75a151a8a371 8 10 (-106655564436006) box17503_4_gram240 box17503_4_gram243
private theorem box17503_4_gram239_checked : box17503_4_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram238_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram239_run box17503_4_gram239_left_eq box17503_4_gram239_right_eq box17503_4_gram240_checked box17503_4_gram243_checked

private def box17503_4_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram238_right.bind (run row17503Orientation.signs 5 0x4031438191a451a484a1))).map Grid.toRows)
private def box17503_4_gram246_run0 : Option (Grid 11) := box17503_4_gram246_run0Rows.map Grid.ofRows
private theorem box17503_4_gram246_run0_eq : (box17503_4_gram238_right.bind (run row17503Orientation.signs 5 0x4031438191a451a484a1)) = box17503_4_gram246_run0 := by decide +kernel

private theorem box17503_4_gram246_run : box17503_4_gram238_right.bind (run row17503Orientation.signs 5 0x4031438191a451a484a1) = box17503_4_gram246_run0 :=
  box17503_4_gram246_run0_eq

private def box17503_4_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram246_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram246_left : Option (Grid 11) := box17503_4_gram246_leftRows.map Grid.ofRows
private theorem box17503_4_gram246_left_eq : splitChild? row17503Orientation.signs box17503_4_gram246_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram246_left := by decide +kernel

private def box17503_4_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram246_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram246_right : Option (Grid 11) := box17503_4_gram246_rightRows.map Grid.ofRows
private theorem box17503_4_gram246_right_eq : splitChild? row17503Orientation.signs box17503_4_gram246_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram246_right := by decide +kernel

private def box17503_4_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram246_left.bind (run row17503Orientation.signs 8 0xa341a0414031504354a1438153a851a884a1))).map Grid.toRows)
private def box17503_4_gram247_run0 : Option (Grid 11) := box17503_4_gram247_run0Rows.map Grid.ofRows
private theorem box17503_4_gram247_run0_eq : (box17503_4_gram246_left.bind (run row17503Orientation.signs 8 0xa341a0414031504354a1438153a851a884a1)) = box17503_4_gram247_run0 := by decide +kernel

private def box17503_4_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram247_run0.bind (run row17503Orientation.signs 1 0xa341))).map Grid.toRows)
private def box17503_4_gram247_run8 : Option (Grid 11) := box17503_4_gram247_run8Rows.map Grid.ofRows
private theorem box17503_4_gram247_run8_eq : (box17503_4_gram247_run0.bind (run row17503Orientation.signs 1 0xa341)) = box17503_4_gram247_run8 := by decide +kernel

private theorem box17503_4_gram247_run : box17503_4_gram246_left.bind (run row17503Orientation.signs 9 0xa341a0414031504354a1438153a851a884a1) = box17503_4_gram247_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa341a0414031504354a1438153a851a884a1 box17503_4_gram247_run0_eq (box17503_4_gram247_run8_eq)

private def box17503_4_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram247_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram247_left : Option (Grid 11) := box17503_4_gram247_leftRows.map Grid.ofRows
private theorem box17503_4_gram247_left_eq : splitChild? row17503Orientation.signs box17503_4_gram247_run8 0 0 1 8 (183961682953278) false = box17503_4_gram247_left := by decide +kernel

private def box17503_4_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram247_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram247_right : Option (Grid 11) := box17503_4_gram247_rightRows.map Grid.ofRows
private theorem box17503_4_gram247_right_eq : splitChild? row17503Orientation.signs box17503_4_gram247_run8 0 0 1 8 (183961682953278) true = box17503_4_gram247_right := by decide +kernel

private def box17503_4_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram247_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram248_run0 : Option (Grid 11) := box17503_4_gram248_run0Rows.map Grid.ofRows
private theorem box17503_4_gram248_run0_eq : (box17503_4_gram247_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031)) = box17503_4_gram248_run0 := by decide +kernel

private def box17503_4_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram248_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a8))).map Grid.toRows)
private def box17503_4_gram248_run8 : Option (Grid 11) := box17503_4_gram248_run8Rows.map Grid.ofRows
private theorem box17503_4_gram248_run8_eq : (box17503_4_gram248_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a8)) = box17503_4_gram248_run8 := by decide +kernel

private def box17503_4_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram248_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4))).map Grid.toRows)
private def box17503_4_gram248_run16 : Option (Grid 11) := box17503_4_gram248_run16Rows.map Grid.ofRows
private theorem box17503_4_gram248_run16_eq : (box17503_4_gram248_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4)) = box17503_4_gram248_run16 := by decide +kernel

private def box17503_4_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram248_run16.bind (run row17503Orientation.signs 7 0x8051512021a99276a985954354a1))).map Grid.toRows)
private def box17503_4_gram248_run24 : Option (Grid 11) := box17503_4_gram248_run24Rows.map Grid.ofRows
private theorem box17503_4_gram248_run24_eq : (box17503_4_gram248_run16.bind (run row17503Orientation.signs 7 0x8051512021a99276a985954354a1)) = box17503_4_gram248_run24 := by decide +kernel

private theorem box17503_4_gram248_run : box17503_4_gram247_left.bind (run row17503Orientation.signs 31 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031) = box17503_4_gram248_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031 box17503_4_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a8 box17503_4_gram248_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4 box17503_4_gram248_run16_eq (box17503_4_gram248_run24_eq)))

def box17503_4_gram248 : Tree 11 := .close 31 0x8051512021a99276a985954354a19781a2517251873175a891a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031
private theorem box17503_4_gram248_checked : box17503_4_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram247_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram248_run (by decide +kernel)

private def box17503_4_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram247_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a851a850a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_4_gram249_run0 : Option (Grid 11) := box17503_4_gram249_run0Rows.map Grid.ofRows
private theorem box17503_4_gram249_run0_eq : (box17503_4_gram247_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a851a850a884a1a3814381a08184318031)) = box17503_4_gram249_run0 := by decide +kernel

private def box17503_4_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram249_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a8))).map Grid.toRows)
private def box17503_4_gram249_run8 : Option (Grid 11) := box17503_4_gram249_run8Rows.map Grid.ofRows
private theorem box17503_4_gram249_run8_eq : (box17503_4_gram249_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a8)) = box17503_4_gram249_run8 := by decide +kernel

private def box17503_4_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram249_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a1))).map Grid.toRows)
private def box17503_4_gram249_run16 : Option (Grid 11) := box17503_4_gram249_run16Rows.map Grid.ofRows
private theorem box17503_4_gram249_run16_eq : (box17503_4_gram249_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a1)) = box17503_4_gram249_run16 := by decide +kernel

private def box17503_4_gram249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram249_run16.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a8))).map Grid.toRows)
private def box17503_4_gram249_run24 : Option (Grid 11) := box17503_4_gram249_run24Rows.map Grid.ofRows
private theorem box17503_4_gram249_run24_eq : (box17503_4_gram249_run16.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a8)) = box17503_4_gram249_run24 := by decide +kernel

private def box17503_4_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram249_run24.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a4))).map Grid.toRows)
private def box17503_4_gram249_run32 : Option (Grid 11) := box17503_4_gram249_run32Rows.map Grid.ofRows
private theorem box17503_4_gram249_run32_eq : (box17503_4_gram249_run24.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98591a471a4)) = box17503_4_gram249_run32 := by decide +kernel

private def box17503_4_gram249_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram249_run32.bind (run row17503Orientation.signs 5 0x927697a474a192a1a251))).map Grid.toRows)
private def box17503_4_gram249_run40 : Option (Grid 11) := box17503_4_gram249_run40Rows.map Grid.ofRows
private theorem box17503_4_gram249_run40_eq : (box17503_4_gram249_run32.bind (run row17503Orientation.signs 5 0x927697a474a192a1a251)) = box17503_4_gram249_run40 := by decide +kernel

private theorem box17503_4_gram249_run : box17503_4_gram247_right.bind (run row17503Orientation.signs 45 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a851a850a884a1a3814381a08184318031) = box17503_4_gram249_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a851a850a884a1a3814381a08184318031 box17503_4_gram249_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a8 box17503_4_gram249_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a1 box17503_4_gram249_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a8 box17503_4_gram249_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a474a192a1a2517251a94121a091a85198a98591a471a4 box17503_4_gram249_run32_eq (box17503_4_gram249_run40_eq)))))

def box17503_4_gram249 : Tree 11 := .close 45 0x927697a474a192a1a2517251a94121a091a85198a98591a471a475a174a1a251a0414031215095a891a851a850a85198a9857453954375a154a193814381a941a0414031512053a891a851a850a884a1a3814381a08184318031
private theorem box17503_4_gram249_checked : box17503_4_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram247_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram249_run (by decide +kernel)

def box17503_4_gram247 : Tree 11 := .split 9 0xa341a0414031504354a1438153a851a884a1 1 8 (183961682953278) box17503_4_gram248 box17503_4_gram249
private theorem box17503_4_gram247_checked : box17503_4_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram246_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram247_run box17503_4_gram247_left_eq box17503_4_gram247_right_eq box17503_4_gram248_checked box17503_4_gram249_checked

private def box17503_4_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram246_right.bind (run row17503Orientation.signs 2 0xa04184a1))).map Grid.toRows)
private def box17503_4_gram250_run0 : Option (Grid 11) := box17503_4_gram250_run0Rows.map Grid.ofRows
private theorem box17503_4_gram250_run0_eq : (box17503_4_gram246_right.bind (run row17503Orientation.signs 2 0xa04184a1)) = box17503_4_gram250_run0 := by decide +kernel

private theorem box17503_4_gram250_run : box17503_4_gram246_right.bind (run row17503Orientation.signs 2 0xa04184a1) = box17503_4_gram250_run0 :=
  box17503_4_gram250_run0_eq

private def box17503_4_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram250_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram250_left : Option (Grid 11) := box17503_4_gram250_leftRows.map Grid.ofRows
private theorem box17503_4_gram250_left_eq : splitChild? row17503Orientation.signs box17503_4_gram250_run0 0 0 1 8 (183961682953278) false = box17503_4_gram250_left := by decide +kernel

private def box17503_4_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram250_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram250_right : Option (Grid 11) := box17503_4_gram250_rightRows.map Grid.ofRows
private theorem box17503_4_gram250_right_eq : splitChild? row17503Orientation.signs box17503_4_gram250_run0 0 0 1 8 (183961682953278) true = box17503_4_gram250_right := by decide +kernel

private def box17503_4_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram250_left.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384918487a384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram251_run0 : Option (Grid 11) := box17503_4_gram251_run0Rows.map Grid.ofRows
private theorem box17503_4_gram251_run0_eq : (box17503_4_gram250_left.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384918487a384a140a1a3814381a0818031)) = box17503_4_gram251_run0 := by decide +kernel

private def box17503_4_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram251_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384))).map Grid.toRows)
private def box17503_4_gram251_run8 : Option (Grid 11) := box17503_4_gram251_run8Rows.map Grid.ofRows
private theorem box17503_4_gram251_run8_eq : (box17503_4_gram251_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384)) = box17503_4_gram251_run8 := by decide +kernel

private def box17503_4_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram251_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381))).map Grid.toRows)
private def box17503_4_gram251_run16 : Option (Grid 11) := box17503_4_gram251_run16Rows.map Grid.ofRows
private theorem box17503_4_gram251_run16_eq : (box17503_4_gram251_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381)) = box17503_4_gram251_run16 := by decide +kernel

private def box17503_4_gram251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram251_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a9859785))).map Grid.toRows)
private def box17503_4_gram251_run24 : Option (Grid 11) := box17503_4_gram251_run24Rows.map Grid.ofRows
private theorem box17503_4_gram251_run24_eq : (box17503_4_gram251_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a941502121a021a991a89276a9859785)) = box17503_4_gram251_run24 := by decide +kernel

private def box17503_4_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram251_run24.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_4_gram251_run32 : Option (Grid 11) := box17503_4_gram251_run32Rows.map Grid.ofRows
private theorem box17503_4_gram251_run32_eq : (box17503_4_gram251_run24.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_4_gram251_run32 := by decide +kernel

private theorem box17503_4_gram251_run : box17503_4_gram250_left.bind (run row17503Orientation.signs 35 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384918487a384a140a1a3814381a0818031) = box17503_4_gram251_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384918487a384a140a1a3814381a0818031 box17503_4_gram251_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384 box17503_4_gram251_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381 box17503_4_gram251_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a251a941502121a021a991a89276a9859785 box17503_4_gram251_run24_eq (box17503_4_gram251_run32_eq))))

def box17503_4_gram251 : Tree 11 := .close 35 0x905292a1a251a941502121a021a991a89276a98597859084954387a175a154a192a172a14381a251a9419031215053a851a850a89384918487a384a140a1a3814381a0818031
private theorem box17503_4_gram251_checked : box17503_4_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram250_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram251_run (by decide +kernel)

private def box17503_4_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram250_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_4_gram252_run0 : Option (Grid 11) := box17503_4_gram252_run0Rows.map Grid.ofRows
private theorem box17503_4_gram252_run0_eq : (box17503_4_gram250_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031)) = box17503_4_gram252_run0 := by decide +kernel

private def box17503_4_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram252_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381))).map Grid.toRows)
private def box17503_4_gram252_run8 : Option (Grid 11) := box17503_4_gram252_run8Rows.map Grid.ofRows
private theorem box17503_4_gram252_run8_eq : (box17503_4_gram252_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381)) = box17503_4_gram252_run8 := by decide +kernel

private def box17503_4_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram252_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a8a9859543))).map Grid.toRows)
private def box17503_4_gram252_run16 : Option (Grid 11) := box17503_4_gram252_run16Rows.map Grid.ofRows
private theorem box17503_4_gram252_run16_eq : (box17503_4_gram252_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a8a9859543)) = box17503_4_gram252_run16 := by decide +kernel

private def box17503_4_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram252_run16.bind (run row17503Orientation.signs 3 0x927697a474a1))).map Grid.toRows)
private def box17503_4_gram252_run24 : Option (Grid 11) := box17503_4_gram252_run24Rows.map Grid.ofRows
private theorem box17503_4_gram252_run24_eq : (box17503_4_gram252_run16.bind (run row17503Orientation.signs 3 0x927697a474a1)) = box17503_4_gram252_run24 := by decide +kernel

private theorem box17503_4_gram252_run : box17503_4_gram250_right.bind (run row17503Orientation.signs 27 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031) = box17503_4_gram252_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031 box17503_4_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381 box17503_4_gram252_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a474a192a1a2517251a94121a091a8a9859543 box17503_4_gram252_run16_eq (box17503_4_gram252_run24_eq)))

def box17503_4_gram252 : Tree 11 := .close 27 0x927697a474a192a1a2517251a94121a091a8a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031
private theorem box17503_4_gram252_checked : box17503_4_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram250_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram252_run (by decide +kernel)

def box17503_4_gram250 : Tree 11 := .split 2 0xa04184a1 1 8 (183961682953278) box17503_4_gram251 box17503_4_gram252
private theorem box17503_4_gram250_checked : box17503_4_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram246_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram250_run box17503_4_gram250_left_eq box17503_4_gram250_right_eq box17503_4_gram251_checked box17503_4_gram252_checked

def box17503_4_gram246 : Tree 11 := .split 5 0x4031438191a451a484a1 8 10 (-106655564436006) box17503_4_gram247 box17503_4_gram250
private theorem box17503_4_gram246_checked : box17503_4_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram238_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram246_run box17503_4_gram246_left_eq box17503_4_gram246_right_eq box17503_4_gram247_checked box17503_4_gram250_checked

def box17503_4_gram238 : Tree 11 := .split 1 0x8431 1 10 (81023708771912) box17503_4_gram239 box17503_4_gram246
private theorem box17503_4_gram238_checked : box17503_4_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram232_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram238_run box17503_4_gram238_left_eq box17503_4_gram238_right_eq box17503_4_gram239_checked box17503_4_gram246_checked

def box17503_4_gram232 : Tree 11 := .split 1 0x75a8 1 8 (171556306646228) box17503_4_gram233 box17503_4_gram238
theorem box17503_4_gram232_checked : box17503_4_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram206_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram232_run box17503_4_gram232_left_eq box17503_4_gram232_right_eq box17503_4_gram233_checked box17503_4_gram238_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
