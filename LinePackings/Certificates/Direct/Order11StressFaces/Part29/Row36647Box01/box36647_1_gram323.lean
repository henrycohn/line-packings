module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram283_right.bind (run row36647Orientation.signs 8 0x21505041405150419154405195415041915471544051954150419154a4517451405195415041))).map Grid.toRows)
private def box36647_1_gram323_run0 : Option (Grid 11) := box36647_1_gram323_run0Rows.map Grid.ofRows
private theorem box36647_1_gram323_run0_eq : (box36647_1_gram283_right.bind (run row36647Orientation.signs 8 0x21505041405150419154405195415041915471544051954150419154a4517451405195415041)) = box36647_1_gram323_run0 := by decide +kernel

private def box36647_1_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram323_run0.bind (run row36647Orientation.signs 8 0x21505041405150419154405195415041915471544051))).map Grid.toRows)
private def box36647_1_gram323_run8 : Option (Grid 11) := box36647_1_gram323_run8Rows.map Grid.ofRows
private theorem box36647_1_gram323_run8_eq : (box36647_1_gram323_run0.bind (run row36647Orientation.signs 8 0x21505041405150419154405195415041915471544051)) = box36647_1_gram323_run8 := by decide +kernel

private def box36647_1_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram323_run8.bind (run row36647Orientation.signs 3 0x215050414051))).map Grid.toRows)
private def box36647_1_gram323_run16 : Option (Grid 11) := box36647_1_gram323_run16Rows.map Grid.ofRows
private theorem box36647_1_gram323_run16_eq : (box36647_1_gram323_run8.bind (run row36647Orientation.signs 3 0x215050414051)) = box36647_1_gram323_run16 := by decide +kernel

private theorem box36647_1_gram323_run : box36647_1_gram283_right.bind (run row36647Orientation.signs 19 0x21505041405150419154405195415041915471544051954150419154a4517451405195415041) = box36647_1_gram323_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x21505041405150419154405195415041915471544051954150419154a4517451405195415041 box36647_1_gram323_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x21505041405150419154405195415041915471544051 box36647_1_gram323_run8_eq (box36647_1_gram323_run16_eq))

private def box36647_1_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram323_run16 0 0 4 6 (-143241407212878) false).map Grid.toRows)
private def box36647_1_gram323_left : Option (Grid 11) := box36647_1_gram323_leftRows.map Grid.ofRows
private theorem box36647_1_gram323_left_eq : splitChild? row36647Orientation.signs box36647_1_gram323_run16 0 0 4 6 (-143241407212878) false = box36647_1_gram323_left := by decide +kernel

private def box36647_1_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram323_run16 0 0 4 6 (-143241407212878) true).map Grid.toRows)
private def box36647_1_gram323_right : Option (Grid 11) := box36647_1_gram323_rightRows.map Grid.ofRows
private theorem box36647_1_gram323_right_eq : splitChild? row36647Orientation.signs box36647_1_gram323_run16 0 0 4 6 (-143241407212878) true = box36647_1_gram323_right := by decide +kernel

private def box36647_1_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram323_left.bind (run row36647Orientation.signs 3 0xa49698648654))).map Grid.toRows)
private def box36647_1_gram324_run0 : Option (Grid 11) := box36647_1_gram324_run0Rows.map Grid.ofRows
private theorem box36647_1_gram324_run0_eq : (box36647_1_gram323_left.bind (run row36647Orientation.signs 3 0xa49698648654)) = box36647_1_gram324_run0 := by decide +kernel

private theorem box36647_1_gram324_run : box36647_1_gram323_left.bind (run row36647Orientation.signs 3 0xa49698648654) = box36647_1_gram324_run0 :=
  box36647_1_gram324_run0_eq

private def box36647_1_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram324_run0 0 0 5 6 (142709829269129) false).map Grid.toRows)
private def box36647_1_gram324_left : Option (Grid 11) := box36647_1_gram324_leftRows.map Grid.ofRows
private theorem box36647_1_gram324_left_eq : splitChild? row36647Orientation.signs box36647_1_gram324_run0 0 0 5 6 (142709829269129) false = box36647_1_gram324_left := by decide +kernel

private def box36647_1_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram324_run0 0 0 5 6 (142709829269129) true).map Grid.toRows)
private def box36647_1_gram324_right : Option (Grid 11) := box36647_1_gram324_rightRows.map Grid.ofRows
private theorem box36647_1_gram324_right_eq : splitChild? row36647Orientation.signs box36647_1_gram324_run0 0 0 5 6 (142709829269129) true = box36647_1_gram324_right := by decide +kernel

private def box36647_1_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram324_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_1_gram325_run0 : Option (Grid 11) := box36647_1_gram325_run0Rows.map Grid.ofRows
private theorem box36647_1_gram325_run0_eq : (box36647_1_gram324_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_1_gram325_run0 := by decide +kernel

private theorem box36647_1_gram325_run : box36647_1_gram324_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_1_gram325_run0 :=
  box36647_1_gram325_run0_eq

private def box36647_1_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram325_run0 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram325_left : Option (Grid 11) := box36647_1_gram325_leftRows.map Grid.ofRows
private theorem box36647_1_gram325_left_eq : splitChild? row36647Orientation.signs box36647_1_gram325_run0 0 0 4 5 (169159435637610) false = box36647_1_gram325_left := by decide +kernel

private def box36647_1_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram325_run0 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram325_right : Option (Grid 11) := box36647_1_gram325_rightRows.map Grid.ofRows
private theorem box36647_1_gram325_right_eq : splitChild? row36647Orientation.signs box36647_1_gram325_run0 0 0 4 5 (169159435637610) true = box36647_1_gram325_right := by decide +kernel

private def box36647_1_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram325_left.bind (run row36647Orientation.signs 2 0x71547451))).map Grid.toRows)
private def box36647_1_gram326_run0 : Option (Grid 11) := box36647_1_gram326_run0Rows.map Grid.ofRows
private theorem box36647_1_gram326_run0_eq : (box36647_1_gram325_left.bind (run row36647Orientation.signs 2 0x71547451)) = box36647_1_gram326_run0 := by decide +kernel

private theorem box36647_1_gram326_run : box36647_1_gram325_left.bind (run row36647Orientation.signs 2 0x71547451) = box36647_1_gram326_run0 :=
  box36647_1_gram326_run0_eq

private def box36647_1_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram326_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram326_left : Option (Grid 11) := box36647_1_gram326_leftRows.map Grid.ofRows
private theorem box36647_1_gram326_left_eq : splitChild? row36647Orientation.signs box36647_1_gram326_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram326_left := by decide +kernel

private def box36647_1_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram326_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram326_right : Option (Grid 11) := box36647_1_gram326_rightRows.map Grid.ofRows
private theorem box36647_1_gram326_right_eq : splitChild? row36647Orientation.signs box36647_1_gram326_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram326_right := by decide +kernel

private def box36647_1_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram326_left.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a9749692767694a9649154a496746595648654))).map Grid.toRows)
private def box36647_1_gram327_run0 : Option (Grid 11) := box36647_1_gram327_run0Rows.map Grid.ofRows
private theorem box36647_1_gram327_run0_eq : (box36647_1_gram326_left.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a9749692767694a9649154a496746595648654)) = box36647_1_gram327_run0 := by decide +kernel

private def box36647_1_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram327_run0.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a97496))).map Grid.toRows)
private def box36647_1_gram327_run8 : Option (Grid 11) := box36647_1_gram327_run8Rows.map Grid.ofRows
private theorem box36647_1_gram327_run8_eq : (box36647_1_gram327_run0.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a97496)) = box36647_1_gram327_run8 := by decide +kernel

private def box36647_1_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram327_run8.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a674962176))).map Grid.toRows)
private def box36647_1_gram327_run16 : Option (Grid 11) := box36647_1_gram327_run16Rows.map Grid.ofRows
private theorem box36647_1_gram327_run16_eq : (box36647_1_gram327_run8.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a674962176)) = box36647_1_gram327_run16 := by decide +kernel

private def box36647_1_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram327_run16.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154))).map Grid.toRows)
private def box36647_1_gram327_run24 : Option (Grid 11) := box36647_1_gram327_run24Rows.map Grid.ofRows
private theorem box36647_1_gram327_run24_eq : (box36647_1_gram327_run16.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154)) = box36647_1_gram327_run24 := by decide +kernel

private def box36647_1_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram327_run24.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496))).map Grid.toRows)
private def box36647_1_gram327_run32 : Option (Grid 11) := box36647_1_gram327_run32Rows.map Grid.ofRows
private theorem box36647_1_gram327_run32_eq : (box36647_1_gram327_run24.bind (run row36647Orientation.signs 8 0x87323210319782a6217691a4874293a17691a961312032107496)) = box36647_1_gram327_run32 := by decide +kernel

private def box36647_1_gram327_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram327_run32.bind (run row36647Orientation.signs 5 0x87323210319782a62176))).map Grid.toRows)
private def box36647_1_gram327_run40 : Option (Grid 11) := box36647_1_gram327_run40Rows.map Grid.ofRows
private theorem box36647_1_gram327_run40_eq : (box36647_1_gram327_run32.bind (run row36647Orientation.signs 5 0x87323210319782a62176)) = box36647_1_gram327_run40 := by decide +kernel

private theorem box36647_1_gram327_run : box36647_1_gram326_left.bind (run row36647Orientation.signs 45 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a9749692767694a9649154a496746595648654) = box36647_1_gram327_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a9749692767694a9649154a496746595648654 box36647_1_gram327_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a97496 box36647_1_gram327_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a674962176 box36647_1_gram327_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154 box36647_1_gram327_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x87323210319782a6217691a4874293a17691a961312032107496 box36647_1_gram327_run32_eq (box36647_1_gram327_run40_eq)))))

def box36647_1_gram327 : Tree 11 := .close 45 0x87323210319782a6217691a4874293a17691a961312032107496217672a542a5a475a254825491547154a7917691a9614251954182a6749621767694618471546152312081a921a9749692767694a9649154a496746595648654
private theorem box36647_1_gram327_checked : box36647_1_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram326_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram327_run (by decide +kernel)

private def box36647_1_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram326_right.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184615281a921a9927691a47694a9649864))).map Grid.toRows)
private def box36647_1_gram328_run0 : Option (Grid 11) := box36647_1_gram328_run0Rows.map Grid.ofRows
private theorem box36647_1_gram328_run0_eq : (box36647_1_gram326_right.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184615281a921a9927691a47694a9649864)) = box36647_1_gram328_run0 := by decide +kernel

private def box36647_1_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram328_run0.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184))).map Grid.toRows)
private def box36647_1_gram328_run8 : Option (Grid 11) := box36647_1_gram328_run8Rows.map Grid.ofRows
private theorem box36647_1_gram328_run8_eq : (box36647_1_gram328_run0.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184)) = box36647_1_gram328_run8 := by decide +kernel

private def box36647_1_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram328_run8.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a4))).map Grid.toRows)
private def box36647_1_gram328_run16 : Option (Grid 11) := box36647_1_gram328_run16Rows.map Grid.ofRows
private theorem box36647_1_gram328_run16_eq : (box36647_1_gram328_run8.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a4)) = box36647_1_gram328_run16 := by decide +kernel

private def box36647_1_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram328_run16.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a4614251864131203210))).map Grid.toRows)
private def box36647_1_gram328_run24 : Option (Grid 11) := box36647_1_gram328_run24Rows.map Grid.ofRows
private theorem box36647_1_gram328_run24_eq : (box36647_1_gram328_run16.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a4614251864131203210)) = box36647_1_gram328_run24 := by decide +kernel

private def box36647_1_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram328_run24.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691))).map Grid.toRows)
private def box36647_1_gram328_run32 : Option (Grid 11) := box36647_1_gram328_run32Rows.map Grid.ofRows
private theorem box36647_1_gram328_run32_eq : (box36647_1_gram328_run24.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691)) = box36647_1_gram328_run32 := by decide +kernel

private def box36647_1_gram328_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram328_run32.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a4))).map Grid.toRows)
private def box36647_1_gram328_run40 : Option (Grid 11) := box36647_1_gram328_run40Rows.map Grid.ofRows
private theorem box36647_1_gram328_run40_eq : (box36647_1_gram328_run32.bind (run row36647Orientation.signs 8 0x43a14391936143513120321063a85397329731972196927672a591a4)) = box36647_1_gram328_run40 := by decide +kernel

private def box36647_1_gram328_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram328_run40.bind (run row36647Orientation.signs 6 0x43a143919361435131203210))).map Grid.toRows)
private def box36647_1_gram328_run48 : Option (Grid 11) := box36647_1_gram328_run48Rows.map Grid.ofRows
private theorem box36647_1_gram328_run48_eq : (box36647_1_gram328_run40.bind (run row36647Orientation.signs 6 0x43a143919361435131203210)) = box36647_1_gram328_run48 := by decide +kernel

private theorem box36647_1_gram328_run : box36647_1_gram326_right.bind (run row36647Orientation.signs 54 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184615281a921a9927691a47694a9649864) = box36647_1_gram328_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184615281a921a9927691a47694a9649864 box36647_1_gram328_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184 box36647_1_gram328_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a4 box36647_1_gram328_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a4614251864131203210 box36647_1_gram328_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691 box36647_1_gram328_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x43a14391936143513120321063a85397329731972196927672a591a4 box36647_1_gram328_run40_eq (box36647_1_gram328_run48_eq))))))

def box36647_1_gram328 : Tree 11 := .close 54 0x43a14391936143513120321063a85397329731972196927672a591a49264715463729562746293a1a7917691a391a291a961a461425186413120321081a921a974964296927686a492a491a461527691a961a4614251312021656184615281a921a9927691a47694a9649864
private theorem box36647_1_gram328_checked : box36647_1_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram326_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram328_run (by decide +kernel)

def box36647_1_gram326 : Tree 11 := .split 2 0x71547451 4 6 (-169159435637610) box36647_1_gram327 box36647_1_gram328
private theorem box36647_1_gram326_checked : box36647_1_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram325_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram326_run box36647_1_gram326_left_eq box36647_1_gram326_right_eq box36647_1_gram327_checked box36647_1_gram328_checked

private def box36647_1_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram325_right.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175746591a47694a96486547154a4517451))).map Grid.toRows)
private def box36647_1_gram329_run0 : Option (Grid 11) := box36647_1_gram329_run0Rows.map Grid.ofRows
private theorem box36647_1_gram329_run0_eq : (box36647_1_gram325_right.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175746591a47694a96486547154a4517451)) = box36647_1_gram329_run0 := by decide +kernel

private def box36647_1_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram329_run0.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175))).map Grid.toRows)
private def box36647_1_gram329_run8 : Option (Grid 11) := box36647_1_gram329_run8Rows.map Grid.ofRows
private theorem box36647_1_gram329_run8_eq : (box36647_1_gram329_run0.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175)) = box36647_1_gram329_run8 := by decide +kernel

private def box36647_1_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram329_run8.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4))).map Grid.toRows)
private def box36647_1_gram329_run16 : Option (Grid 11) := box36647_1_gram329_run16Rows.map Grid.ofRows
private theorem box36647_1_gram329_run16_eq : (box36647_1_gram329_run8.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4)) = box36647_1_gram329_run16 := by decide +kernel

private def box36647_1_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram329_run16.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a46184))).map Grid.toRows)
private def box36647_1_gram329_run24 : Option (Grid 11) := box36647_1_gram329_run24Rows.map Grid.ofRows
private theorem box36647_1_gram329_run24_eq : (box36647_1_gram329_run16.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a46184)) = box36647_1_gram329_run24 := by decide +kernel

private def box36647_1_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram329_run24.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120))).map Grid.toRows)
private def box36647_1_gram329_run32 : Option (Grid 11) := box36647_1_gram329_run32Rows.map Grid.ofRows
private theorem box36647_1_gram329_run32_eq : (box36647_1_gram329_run24.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120)) = box36647_1_gram329_run32 := by decide +kernel

private def box36647_1_gram329_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram329_run32.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a853973197))).map Grid.toRows)
private def box36647_1_gram329_run40 : Option (Grid 11) := box36647_1_gram329_run40Rows.map Grid.ofRows
private theorem box36647_1_gram329_run40_eq : (box36647_1_gram329_run32.bind (run row36647Orientation.signs 8 0x76535362635265327691321021a963a853973197)) = box36647_1_gram329_run40 := by decide +kernel

private def box36647_1_gram329_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram329_run40.bind (run row36647Orientation.signs 2 0x76535362))).map Grid.toRows)
private def box36647_1_gram329_run48 : Option (Grid 11) := box36647_1_gram329_run48Rows.map Grid.ofRows
private theorem box36647_1_gram329_run48_eq : (box36647_1_gram329_run40.bind (run row36647Orientation.signs 2 0x76535362)) = box36647_1_gram329_run48 := by decide +kernel

private theorem box36647_1_gram329_run : box36647_1_gram325_right.bind (run row36647Orientation.signs 50 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175746591a47694a96486547154a4517451) = box36647_1_gram329_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175746591a47694a96486547154a4517451 box36647_1_gram329_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175 box36647_1_gram329_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4 box36647_1_gram329_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a46184 box36647_1_gram329_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120 box36647_1_gram329_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x76535362635265327691321021a963a853973197 box36647_1_gram329_run40_eq (box36647_1_gram329_run48_eq))))))

def box36647_1_gram329 : Tree 11 := .close 50 0x76535362635265327691321021a963a85397319791a46184715493a1a391a96195413120321064a921a974969276a47591a461846152a7917691a961312081a921a991a4618471546152a96181a921a992766175746591a47694a96486547154a4517451
private theorem box36647_1_gram329_checked : box36647_1_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram325_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram329_run (by decide +kernel)

def box36647_1_gram325 : Tree 11 := .split 2 0xa2656152 4 5 (169159435637610) box36647_1_gram326 box36647_1_gram329
private theorem box36647_1_gram325_checked : box36647_1_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram324_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram325_run box36647_1_gram325_left_eq box36647_1_gram325_right_eq box36647_1_gram326_checked box36647_1_gram329_checked

private def box36647_1_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram324_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_1_gram330_run0 : Option (Grid 11) := box36647_1_gram330_run0Rows.map Grid.ofRows
private theorem box36647_1_gram330_run0_eq : (box36647_1_gram324_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_1_gram330_run0 := by decide +kernel

private theorem box36647_1_gram330_run : box36647_1_gram324_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_1_gram330_run0 :=
  box36647_1_gram330_run0_eq

def box36647_1_gram330 : Tree 11 := .close 1 0x6054
private theorem box36647_1_gram330_checked : box36647_1_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram324_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram330_run (by decide +kernel)

def box36647_1_gram324 : Tree 11 := .split 3 0xa49698648654 5 6 (142709829269129) box36647_1_gram325 box36647_1_gram330
private theorem box36647_1_gram324_checked : box36647_1_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram323_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram324_run box36647_1_gram324_left_eq box36647_1_gram324_right_eq box36647_1_gram325_checked box36647_1_gram330_checked

private def box36647_1_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram323_right.bind (run row36647Orientation.signs 2 0xa9649864))).map Grid.toRows)
private def box36647_1_gram331_run0 : Option (Grid 11) := box36647_1_gram331_run0Rows.map Grid.ofRows
private theorem box36647_1_gram331_run0_eq : (box36647_1_gram323_right.bind (run row36647Orientation.signs 2 0xa9649864)) = box36647_1_gram331_run0 := by decide +kernel

private theorem box36647_1_gram331_run : box36647_1_gram323_right.bind (run row36647Orientation.signs 2 0xa9649864) = box36647_1_gram331_run0 :=
  box36647_1_gram331_run0_eq

private def box36647_1_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram331_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram331_left : Option (Grid 11) := box36647_1_gram331_leftRows.map Grid.ofRows
private theorem box36647_1_gram331_left_eq : splitChild? row36647Orientation.signs box36647_1_gram331_run0 0 0 5 6 (143241407212878) false = box36647_1_gram331_left := by decide +kernel

private def box36647_1_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram331_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram331_right : Option (Grid 11) := box36647_1_gram331_rightRows.map Grid.ofRows
private theorem box36647_1_gram331_right_eq : splitChild? row36647Orientation.signs box36647_1_gram331_run0 0 0 5 6 (143241407212878) true = box36647_1_gram331_right := by decide +kernel

private def box36647_1_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram331_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_1_gram332_run0 : Option (Grid 11) := box36647_1_gram332_run0Rows.map Grid.ofRows
private theorem box36647_1_gram332_run0_eq : (box36647_1_gram331_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_1_gram332_run0 := by decide +kernel

private theorem box36647_1_gram332_run : box36647_1_gram331_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_1_gram332_run0 :=
  box36647_1_gram332_run0_eq

private def box36647_1_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram332_run0 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram332_left : Option (Grid 11) := box36647_1_gram332_leftRows.map Grid.ofRows
private theorem box36647_1_gram332_left_eq : splitChild? row36647Orientation.signs box36647_1_gram332_run0 0 0 4 5 (169159435637610) false = box36647_1_gram332_left := by decide +kernel

private def box36647_1_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram332_run0 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram332_right : Option (Grid 11) := box36647_1_gram332_rightRows.map Grid.ofRows
private theorem box36647_1_gram332_right_eq : splitChild? row36647Orientation.signs box36647_1_gram332_run0 0 0 4 5 (169159435637610) true = box36647_1_gram332_right := by decide +kernel

private def box36647_1_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram332_left.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a4769461947154a9617451927691a4769461949154))).map Grid.toRows)
private def box36647_1_gram333_run0 : Option (Grid 11) := box36647_1_gram333_run0Rows.map Grid.ofRows
private theorem box36647_1_gram333_run0_eq : (box36647_1_gram332_left.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a4769461947154a9617451927691a4769461949154)) = box36647_1_gram333_run0 := by decide +kernel

private def box36647_1_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run0.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a476946194))).map Grid.toRows)
private def box36647_1_gram333_run8 : Option (Grid 11) := box36647_1_gram333_run8Rows.map Grid.ofRows
private theorem box36647_1_gram333_run8_eq : (box36647_1_gram333_run0.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a476946194)) = box36647_1_gram333_run8 := by decide +kernel

private def box36647_1_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run8.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152))).map Grid.toRows)
private def box36647_1_gram333_run16 : Option (Grid 11) := box36647_1_gram333_run16Rows.map Grid.ofRows
private theorem box36647_1_gram333_run16_eq : (box36647_1_gram333_run8.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152)) = box36647_1_gram333_run16 := by decide +kernel

private def box36647_1_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run16.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541))).map Grid.toRows)
private def box36647_1_gram333_run24 : Option (Grid 11) := box36647_1_gram333_run24Rows.map Grid.ofRows
private theorem box36647_1_gram333_run24_eq : (box36647_1_gram333_run16.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541)) = box36647_1_gram333_run24 := by decide +kernel

private def box36647_1_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run24.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a46194916482547154))).map Grid.toRows)
private def box36647_1_gram333_run32 : Option (Grid 11) := box36647_1_gram333_run32Rows.map Grid.ofRows
private theorem box36647_1_gram333_run32_eq : (box36647_1_gram333_run24.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a46194916482547154)) = box36647_1_gram333_run32 := by decide +kernel

private def box36647_1_gram333_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run32.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a9))).map Grid.toRows)
private def box36647_1_gram333_run40 : Option (Grid 11) := box36647_1_gram333_run40Rows.map Grid.ofRows
private theorem box36647_1_gram333_run40_eq : (box36647_1_gram333_run32.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a9)) = box36647_1_gram333_run40 := by decide +kernel

private def box36647_1_gram333_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run40.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452))).map Grid.toRows)
private def box36647_1_gram333_run48 : Option (Grid 11) := box36647_1_gram333_run48Rows.map Grid.ofRows
private theorem box36647_1_gram333_run48_eq : (box36647_1_gram333_run40.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452)) = box36647_1_gram333_run48 := by decide +kernel

private def box36647_1_gram333_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run48.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a4))).map Grid.toRows)
private def box36647_1_gram333_run56 : Option (Grid 11) := box36647_1_gram333_run56Rows.map Grid.ofRows
private theorem box36647_1_gram333_run56_eq : (box36647_1_gram333_run48.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a4)) = box36647_1_gram333_run56 := by decide +kernel

private def box36647_1_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run56.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a06142514051))).map Grid.toRows)
private def box36647_1_gram333_run64 : Option (Grid 11) := box36647_1_gram333_run64Rows.map Grid.ofRows
private theorem box36647_1_gram333_run64_eq : (box36647_1_gram333_run56.bind (run row36647Orientation.signs 8 0xa043a4924382a342a042a461a06142514051)) = box36647_1_gram333_run64 := by decide +kernel

private def box36647_1_gram333_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram333_run64.bind (run row36647Orientation.signs 1 0xa043))).map Grid.toRows)
private def box36647_1_gram333_run72 : Option (Grid 11) := box36647_1_gram333_run72Rows.map Grid.ofRows
private theorem box36647_1_gram333_run72_eq : (box36647_1_gram333_run64.bind (run row36647Orientation.signs 1 0xa043)) = box36647_1_gram333_run72 := by decide +kernel

private theorem box36647_1_gram333_run : box36647_1_gram332_left.bind (run row36647Orientation.signs 73 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a4769461947154a9617451927691a4769461949154) = box36647_1_gram333_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a4769461947154a9617451927691a4769461949154 box36647_1_gram333_run0_eq (run_from_eq row36647Orientation.signs 8 57 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a476946194 box36647_1_gram333_run8_eq (run_from_eq row36647Orientation.signs 8 49 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152 box36647_1_gram333_run16_eq (run_from_eq row36647Orientation.signs 8 41 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541 box36647_1_gram333_run24_eq (run_from_eq row36647Orientation.signs 8 33 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a46194916482547154 box36647_1_gram333_run32_eq (run_from_eq row36647Orientation.signs 8 25 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a9 box36647_1_gram333_run40_eq (run_from_eq row36647Orientation.signs 8 17 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452 box36647_1_gram333_run48_eq (run_from_eq row36647Orientation.signs 8 9 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a4 box36647_1_gram333_run56_eq (run_from_eq row36647Orientation.signs 8 1 0xa043a4924382a342a042a461a06142514051 box36647_1_gram333_run64_eq (box36647_1_gram333_run72_eq)))))))))

def box36647_1_gram333 : Tree 11 := .close 73 0xa043a4924382a342a042a461a061425140515021324021a982a64296927692a491a461a46184a2648672647243727462a452874276425042769142514051321081a94296927682a592a4619491648254715421547462a45261527691a96142518541312081a921a942969276619491646152a05292a17691a96121a991a4769461947154a9617451927691a4769461949154
private theorem box36647_1_gram333_checked : box36647_1_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram332_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram333_run (by decide +kernel)

private def box36647_1_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram332_right.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a476946194a96491547154a45174519541))).map Grid.toRows)
private def box36647_1_gram334_run0 : Option (Grid 11) := box36647_1_gram334_run0Rows.map Grid.ofRows
private theorem box36647_1_gram334_run0_eq : (box36647_1_gram332_right.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a476946194a96491547154a45174519541)) = box36647_1_gram334_run0 := by decide +kernel

private def box36647_1_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram334_run0.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a4))).map Grid.toRows)
private def box36647_1_gram334_run8 : Option (Grid 11) := box36647_1_gram334_run8Rows.map Grid.ofRows
private theorem box36647_1_gram334_run8_eq : (box36647_1_gram334_run0.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a4)) = box36647_1_gram334_run8 := by decide +kernel

private def box36647_1_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram334_run8.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a461947154))).map Grid.toRows)
private def box36647_1_gram334_run16 : Option (Grid 11) := box36647_1_gram334_run16Rows.map Grid.ofRows
private theorem box36647_1_gram334_run16_eq : (box36647_1_gram334_run8.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a461947154)) = box36647_1_gram334_run16 := by decide +kernel

private def box36647_1_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram334_run16.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a46142519541))).map Grid.toRows)
private def box36647_1_gram334_run24 : Option (Grid 11) := box36647_1_gram334_run24Rows.map Grid.ofRows
private theorem box36647_1_gram334_run24_eq : (box36647_1_gram334_run16.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a46142519541)) = box36647_1_gram334_run24 := by decide +kernel

private def box36647_1_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram334_run24.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a1646152))).map Grid.toRows)
private def box36647_1_gram334_run32 : Option (Grid 11) := box36647_1_gram334_run32Rows.map Grid.ofRows
private theorem box36647_1_gram334_run32_eq : (box36647_1_gram334_run24.bind (run row36647Orientation.signs 8 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a1646152)) = box36647_1_gram334_run32 := by decide +kernel

private def box36647_1_gram334_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram334_run32.bind (run row36647Orientation.signs 8 0x5231532121303120321053973297319721969276))).map Grid.toRows)
private def box36647_1_gram334_run40 : Option (Grid 11) := box36647_1_gram334_run40Rows.map Grid.ofRows
private theorem box36647_1_gram334_run40_eq : (box36647_1_gram334_run32.bind (run row36647Orientation.signs 8 0x5231532121303120321053973297319721969276)) = box36647_1_gram334_run40 := by decide +kernel

private def box36647_1_gram334_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram334_run40.bind (run row36647Orientation.signs 2 0x52315321))).map Grid.toRows)
private def box36647_1_gram334_run48 : Option (Grid 11) := box36647_1_gram334_run48Rows.map Grid.ofRows
private theorem box36647_1_gram334_run48_eq : (box36647_1_gram334_run40.bind (run row36647Orientation.signs 2 0x52315321)) = box36647_1_gram334_run48 := by decide +kernel

private theorem box36647_1_gram334_run : box36647_1_gram332_right.bind (run row36647Orientation.signs 50 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a476946194a96491547154a45174519541) = box36647_1_gram334_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a476946194a96491547154a45174519541 box36647_1_gram334_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a4 box36647_1_gram334_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a461947154 box36647_1_gram334_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a46142519541 box36647_1_gram334_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a1646152 box36647_1_gram334_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x5231532121303120321053973297319721969276 box36647_1_gram334_run40_eq (box36647_1_gram334_run48_eq))))))

def box36647_1_gram334 : Tree 11 := .close 50 0x523153212130312032105397329731972196927672a5719592a491a461a4a794a164615293a17691a291a9619561a461425195413120321021a9927691a461a46194715461527691a9617451312021a9927691a476946194a96491547154a45174519541
private theorem box36647_1_gram334_checked : box36647_1_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram332_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram334_run (by decide +kernel)

def box36647_1_gram332 : Tree 11 := .split 2 0xa2656152 4 5 (169159435637610) box36647_1_gram333 box36647_1_gram334
private theorem box36647_1_gram332_checked : box36647_1_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram331_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram332_run box36647_1_gram332_left_eq box36647_1_gram332_right_eq box36647_1_gram333_checked box36647_1_gram334_checked

private def box36647_1_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram331_right.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a1425121a9927642a5a26591a4915495627652))).map Grid.toRows)
private def box36647_1_gram335_run0 : Option (Grid 11) := box36647_1_gram335_run0Rows.map Grid.ofRows
private theorem box36647_1_gram335_run0_eq : (box36647_1_gram331_right.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a1425121a9927642a5a26591a4915495627652)) = box36647_1_gram335_run0 := by decide +kernel

private def box36647_1_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run0.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a14251))).map Grid.toRows)
private def box36647_1_gram335_run8 : Option (Grid 11) := box36647_1_gram335_run8Rows.map Grid.ofRows
private theorem box36647_1_gram335_run8_eq : (box36647_1_gram335_run0.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a14251)) = box36647_1_gram335_run8 := by decide +kernel

private def box36647_1_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run8.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a4769471546152))).map Grid.toRows)
private def box36647_1_gram335_run16 : Option (Grid 11) := box36647_1_gram335_run16Rows.map Grid.ofRows
private theorem box36647_1_gram335_run16_eq : (box36647_1_gram335_run8.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a4769471546152)) = box36647_1_gram335_run16 := by decide +kernel

private def box36647_1_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run16.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a961))).map Grid.toRows)
private def box36647_1_gram335_run24 : Option (Grid 11) := box36647_1_gram335_run24Rows.map Grid.ofRows
private theorem box36647_1_gram335_run24_eq : (box36647_1_gram335_run16.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a961)) = box36647_1_gram335_run24 := by decide +kernel

private def box36647_1_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run24.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a1))).map Grid.toRows)
private def box36647_1_gram335_run32 : Option (Grid 11) := box36647_1_gram335_run32Rows.map Grid.ofRows
private theorem box36647_1_gram335_run32_eq : (box36647_1_gram335_run24.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a1)) = box36647_1_gram335_run32 := by decide +kernel

private def box36647_1_gram335_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run32.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961))).map Grid.toRows)
private def box36647_1_gram335_run40 : Option (Grid 11) := box36647_1_gram335_run40Rows.map Grid.ofRows
private theorem box36647_1_gram335_run40_eq : (box36647_1_gram335_run32.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961)) = box36647_1_gram335_run40 := by decide +kernel

private def box36647_1_gram335_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run40.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a452))).map Grid.toRows)
private def box36647_1_gram335_run48 : Option (Grid 11) := box36647_1_gram335_run48Rows.map Grid.ofRows
private theorem box36647_1_gram335_run48_eq : (box36647_1_gram335_run40.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a452)) = box36647_1_gram335_run48 := by decide +kernel

private def box36647_1_gram335_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run48.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a296))).map Grid.toRows)
private def box36647_1_gram335_run56 : Option (Grid 11) := box36647_1_gram335_run56Rows.map Grid.ofRows
private theorem box36647_1_gram335_run56_eq : (box36647_1_gram335_run48.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a296)) = box36647_1_gram335_run56 := by decide +kernel

private def box36647_1_gram335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run56.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4))).map Grid.toRows)
private def box36647_1_gram335_run64 : Option (Grid 11) := box36647_1_gram335_run64Rows.map Grid.ofRows
private theorem box36647_1_gram335_run64_eq : (box36647_1_gram335_run56.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4)) = box36647_1_gram335_run64 := by decide +kernel

private def box36647_1_gram335_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run64.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291))).map Grid.toRows)
private def box36647_1_gram335_run72 : Option (Grid 11) := box36647_1_gram335_run72Rows.map Grid.ofRows
private theorem box36647_1_gram335_run72_eq : (box36647_1_gram335_run64.bind (run row36647Orientation.signs 8 0x62a565a2a2414296927676a5a1959562a45292a1a791a291)) = box36647_1_gram335_run72 := by decide +kernel

private def box36647_1_gram335_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram335_run72.bind (run row36647Orientation.signs 4 0x62a565a2a2414296))).map Grid.toRows)
private def box36647_1_gram335_run80 : Option (Grid 11) := box36647_1_gram335_run80Rows.map Grid.ofRows
private theorem box36647_1_gram335_run80_eq : (box36647_1_gram335_run72.bind (run row36647Orientation.signs 4 0x62a565a2a2414296)) = box36647_1_gram335_run80 := by decide +kernel

private theorem box36647_1_gram335_run : box36647_1_gram331_right.bind (run row36647Orientation.signs 84 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a1425121a9927642a5a26591a4915495627652) = box36647_1_gram335_run80 :=
  run_from_eq row36647Orientation.signs 8 76 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a1425121a9927642a5a26591a4915495627652 box36647_1_gram335_run0_eq (run_from_eq row36647Orientation.signs 8 68 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a14251 box36647_1_gram335_run8_eq (run_from_eq row36647Orientation.signs 8 60 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a4769471546152 box36647_1_gram335_run16_eq (run_from_eq row36647Orientation.signs 8 52 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a961 box36647_1_gram335_run24_eq (run_from_eq row36647Orientation.signs 8 44 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a1 box36647_1_gram335_run32_eq (run_from_eq row36647Orientation.signs 8 36 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961 box36647_1_gram335_run40_eq (run_from_eq row36647Orientation.signs 8 28 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a452 box36647_1_gram335_run48_eq (run_from_eq row36647Orientation.signs 8 20 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a296 box36647_1_gram335_run56_eq (run_from_eq row36647Orientation.signs 8 12 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4 box36647_1_gram335_run64_eq (run_from_eq row36647Orientation.signs 8 4 0x62a565a2a2414296927676a5a1959562a45292a1a791a291 box36647_1_gram335_run72_eq (box36647_1_gram335_run80_eq))))))))))

def box36647_1_gram335 : Tree 11 := .close 84 0x62a565a2a2414296927676a5a1959562a45292a1a791a291a961425121a9a2964296927676a591a4a452615292a1a791a961425121a9a29691a4a4526152a961425121a991a4a4526152a961425121a991a4a4526152a961425121a9429691a46194a452615292a142a1a96121a94296927691a492a1a96191a46152a961425121a476947154615274514251429621a4619471a292a1425121a9927642a5a26591a4915495627652
private theorem box36647_1_gram335_checked : box36647_1_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram331_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram335_run (by decide +kernel)

def box36647_1_gram331 : Tree 11 := .split 2 0xa9649864 5 6 (143241407212878) box36647_1_gram332 box36647_1_gram335
private theorem box36647_1_gram331_checked : box36647_1_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram323_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram331_run box36647_1_gram331_left_eq box36647_1_gram331_right_eq box36647_1_gram332_checked box36647_1_gram335_checked

def box36647_1_gram323 : Tree 11 := .split 19 0x21505041405150419154405195415041915471544051954150419154a4517451405195415041 4 6 (-143241407212878) box36647_1_gram324 box36647_1_gram331
theorem box36647_1_gram323_checked : box36647_1_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram283_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram323_run box36647_1_gram323_left_eq box36647_1_gram323_right_eq box36647_1_gram324_checked box36647_1_gram331_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
