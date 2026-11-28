module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.Bounds

/-! # Gram checks for row 27785 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram10_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27785_6_gram11_run0 : Option (Grid 12) := box27785_6_gram11_run0Rows.map Grid.ofRows
private theorem box27785_6_gram11_run0_eq : (box27785_6_gram10_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_6_gram11_run0 := by decide +kernel

private theorem box27785_6_gram11_run : box27785_6_gram10_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_6_gram11_run0 :=
  box27785_6_gram11_run0_eq

private def box27785_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram11_run0 0 0 4 8 (-63729772483864) false).map Grid.toRows)
private def box27785_6_gram11_left : Option (Grid 12) := box27785_6_gram11_leftRows.map Grid.ofRows
private theorem box27785_6_gram11_left_eq : splitChild? row27785Orientation.signs box27785_6_gram11_run0 0 0 4 8 (-63729772483864) false = box27785_6_gram11_left := by decide +kernel

private def box27785_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram11_run0 0 0 4 8 (-63729772483864) true).map Grid.toRows)
private def box27785_6_gram11_right : Option (Grid 12) := box27785_6_gram11_rightRows.map Grid.ofRows
private theorem box27785_6_gram11_right_eq : splitChild? row27785Orientation.signs box27785_6_gram11_run0 0 0 4 8 (-63729772483864) true = box27785_6_gram11_right := by decide +kernel

private theorem box27785_6_gram12_run : box27785_6_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_6_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_6_gram11_left

private def box27785_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram11_left 0 0 3 4 (85459902114121) false).map Grid.toRows)
private def box27785_6_gram12_left : Option (Grid 12) := box27785_6_gram12_leftRows.map Grid.ofRows
private theorem box27785_6_gram12_left_eq : splitChild? row27785Orientation.signs box27785_6_gram11_left 0 0 3 4 (85459902114121) false = box27785_6_gram12_left := by decide +kernel

private def box27785_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram11_left 0 0 3 4 (85459902114121) true).map Grid.toRows)
private def box27785_6_gram12_right : Option (Grid 12) := box27785_6_gram12_rightRows.map Grid.ofRows
private theorem box27785_6_gram12_right_eq : splitChild? row27785Orientation.signs box27785_6_gram11_left 0 0 3 4 (85459902114121) true = box27785_6_gram12_right := by decide +kernel

private def box27785_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram12_left.bind (run row27785Orientation.signs 21 0xa095a940a095a940b193a043405195415031a095b384914390435043435195415341a15454a391435431))).map Grid.toRows)
private def box27785_6_gram13_run0 : Option (Grid 12) := box27785_6_gram13_run0Rows.map Grid.ofRows
private theorem box27785_6_gram13_run0_eq : (box27785_6_gram12_left.bind (run row27785Orientation.signs 21 0xa095a940a095a940b193a043405195415031a095b384914390435043435195415341a15454a391435431)) = box27785_6_gram13_run0 := by decide +kernel

private theorem box27785_6_gram13_run : box27785_6_gram12_left.bind (run row27785Orientation.signs 21 0xa095a940a095a940b193a043405195415031a095b384914390435043435195415341a15454a391435431) = box27785_6_gram13_run0 :=
  box27785_6_gram13_run0_eq

private def box27785_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram13_run0 0 0 4 8 (-85562604682807) false).map Grid.toRows)
private def box27785_6_gram13_left : Option (Grid 12) := box27785_6_gram13_leftRows.map Grid.ofRows
private theorem box27785_6_gram13_left_eq : splitChild? row27785Orientation.signs box27785_6_gram13_run0 0 0 4 8 (-85562604682807) false = box27785_6_gram13_left := by decide +kernel

private def box27785_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram13_run0 0 0 4 8 (-85562604682807) true).map Grid.toRows)
private def box27785_6_gram13_right : Option (Grid 12) := box27785_6_gram13_rightRows.map Grid.ofRows
private theorem box27785_6_gram13_right_eq : splitChild? row27785Orientation.signs box27785_6_gram13_run0 0 0 4 8 (-85562604682807) true = box27785_6_gram13_right := by decide +kernel

private def box27785_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram13_left.bind (run row27785Orientation.signs 3 0x85a475a4a784))).map Grid.toRows)
private def box27785_6_gram14_run0 : Option (Grid 12) := box27785_6_gram14_run0Rows.map Grid.ofRows
private theorem box27785_6_gram14_run0_eq : (box27785_6_gram13_left.bind (run row27785Orientation.signs 3 0x85a475a4a784)) = box27785_6_gram14_run0 := by decide +kernel

private theorem box27785_6_gram14_run : box27785_6_gram13_left.bind (run row27785Orientation.signs 3 0x85a475a4a784) = box27785_6_gram14_run0 :=
  box27785_6_gram14_run0_eq

private def box27785_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram14_run0 0 0 3 4 (70384738991474) false).map Grid.toRows)
private def box27785_6_gram14_left : Option (Grid 12) := box27785_6_gram14_leftRows.map Grid.ofRows
private theorem box27785_6_gram14_left_eq : splitChild? row27785Orientation.signs box27785_6_gram14_run0 0 0 3 4 (70384738991474) false = box27785_6_gram14_left := by decide +kernel

private def box27785_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram14_run0 0 0 3 4 (70384738991474) true).map Grid.toRows)
private def box27785_6_gram14_right : Option (Grid 12) := box27785_6_gram14_rightRows.map Grid.ofRows
private theorem box27785_6_gram14_right_eq : splitChild? row27785Orientation.signs box27785_6_gram14_run0 0 0 3 4 (70384738991474) true = box27785_6_gram14_right := by decide +kernel

private def box27785_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram14_left.bind (run row27785Orientation.signs 1 0x5483))).map Grid.toRows)
private def box27785_6_gram15_run0 : Option (Grid 12) := box27785_6_gram15_run0Rows.map Grid.ofRows
private theorem box27785_6_gram15_run0_eq : (box27785_6_gram14_left.bind (run row27785Orientation.signs 1 0x5483)) = box27785_6_gram15_run0 := by decide +kernel

private theorem box27785_6_gram15_run : box27785_6_gram14_left.bind (run row27785Orientation.signs 1 0x5483) = box27785_6_gram15_run0 :=
  box27785_6_gram15_run0_eq

def box27785_6_gram15 : Tree 12 := .close 1 0x5483
private theorem box27785_6_gram15_checked : box27785_6_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram15_run (by decide +kernel)

private def box27785_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram14_right.bind (run row27785Orientation.signs 32 0x7521215052b650a4b593b28182715271a051954153412180827075a471a480a470a4a084a15454a3b19352738043a051327073a480a470a4b384a384a184914381434031))).map Grid.toRows)
private def box27785_6_gram16_run0 : Option (Grid 12) := box27785_6_gram16_run0Rows.map Grid.ofRows
private theorem box27785_6_gram16_run0_eq : (box27785_6_gram14_right.bind (run row27785Orientation.signs 32 0x7521215052b650a4b593b28182715271a051954153412180827075a471a480a470a4a084a15454a3b19352738043a051327073a480a470a4b384a384a184914381434031)) = box27785_6_gram16_run0 := by decide +kernel

private def box27785_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram16_run0.bind (run row27785Orientation.signs 2 0x75212150))).map Grid.toRows)
private def box27785_6_gram16_run32 : Option (Grid 12) := box27785_6_gram16_run32Rows.map Grid.ofRows
private theorem box27785_6_gram16_run32_eq : (box27785_6_gram16_run0.bind (run row27785Orientation.signs 2 0x75212150)) = box27785_6_gram16_run32 := by decide +kernel

private theorem box27785_6_gram16_run : box27785_6_gram14_right.bind (run row27785Orientation.signs 34 0x7521215052b650a4b593b28182715271a051954153412180827075a471a480a470a4a084a15454a3b19352738043a051327073a480a470a4b384a384a184914381434031) = box27785_6_gram16_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0x7521215052b650a4b593b28182715271a051954153412180827075a471a480a470a4a084a15454a3b19352738043a051327073a480a470a4b384a384a184914381434031 box27785_6_gram16_run0_eq (box27785_6_gram16_run32_eq)

def box27785_6_gram16 : Tree 12 := .close 34 0x7521215052b650a4b593b28182715271a051954153412180827075a471a480a470a4a084a15454a3b19352738043a051327073a480a470a4b384a384a184914381434031
private theorem box27785_6_gram16_checked : box27785_6_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram16_run (by decide +kernel)

def box27785_6_gram14 : Tree 12 := .split 3 0x85a475a4a784 3 4 (70384738991474) box27785_6_gram15 box27785_6_gram16
private theorem box27785_6_gram14_checked : box27785_6_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram14_run box27785_6_gram14_left_eq box27785_6_gram14_right_eq box27785_6_gram15_checked box27785_6_gram16_checked

private def box27785_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram13_right.bind (run row27785Orientation.signs 32 0x7521218052b675a471a480a4a154b5935483b2818271a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a784b184a184a084854381438043))).map Grid.toRows)
private def box27785_6_gram17_run0 : Option (Grid 12) := box27785_6_gram17_run0Rows.map Grid.ofRows
private theorem box27785_6_gram17_run0_eq : (box27785_6_gram13_right.bind (run row27785Orientation.signs 32 0x7521218052b675a471a480a4a154b5935483b2818271a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a784b184a184a084854381438043)) = box27785_6_gram17_run0 := by decide +kernel

private def box27785_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram17_run0.bind (run row27785Orientation.signs 7 0x7521218052b675a471a480a4a154))).map Grid.toRows)
private def box27785_6_gram17_run32 : Option (Grid 12) := box27785_6_gram17_run32Rows.map Grid.ofRows
private theorem box27785_6_gram17_run32_eq : (box27785_6_gram17_run0.bind (run row27785Orientation.signs 7 0x7521218052b675a471a480a4a154)) = box27785_6_gram17_run32 := by decide +kernel

private theorem box27785_6_gram17_run : box27785_6_gram13_right.bind (run row27785Orientation.signs 39 0x7521218052b675a471a480a4a154b5935483b2818271a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a784b184a184a084854381438043) = box27785_6_gram17_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x7521218052b675a471a480a4a154b5935483b2818271a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a784b184a184a084854381438043 box27785_6_gram17_run0_eq (box27785_6_gram17_run32_eq)

def box27785_6_gram17 : Tree 12 := .close 39 0x7521218052b675a471a480a4a154b5935483b2818271a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a784b184a184a084854381438043
private theorem box27785_6_gram17_checked : box27785_6_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram17_run (by decide +kernel)

def box27785_6_gram13 : Tree 12 := .split 21 0xa095a940a095a940b193a043405195415031a095b384914390435043435195415341a15454a391435431 4 8 (-85562604682807) box27785_6_gram14 box27785_6_gram17
private theorem box27785_6_gram13_checked : box27785_6_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram13_run box27785_6_gram13_left_eq box27785_6_gram13_right_eq box27785_6_gram14_checked box27785_6_gram17_checked

private def box27785_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143))).map Grid.toRows)
private def box27785_6_gram18_run0 : Option (Grid 12) := box27785_6_gram18_run0Rows.map Grid.ofRows
private theorem box27785_6_gram18_run0_eq : (box27785_6_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143)) = box27785_6_gram18_run0 := by decide +kernel

private theorem box27785_6_gram18_run : box27785_6_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143) = box27785_6_gram18_run0 :=
  box27785_6_gram18_run0_eq

private def box27785_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram18_run0 0 0 4 8 (-85562604682807) false).map Grid.toRows)
private def box27785_6_gram18_left : Option (Grid 12) := box27785_6_gram18_leftRows.map Grid.ofRows
private theorem box27785_6_gram18_left_eq : splitChild? row27785Orientation.signs box27785_6_gram18_run0 0 0 4 8 (-85562604682807) false = box27785_6_gram18_left := by decide +kernel

private def box27785_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram18_run0 0 0 4 8 (-85562604682807) true).map Grid.toRows)
private def box27785_6_gram18_right : Option (Grid 12) := box27785_6_gram18_rightRows.map Grid.ofRows
private theorem box27785_6_gram18_right_eq : splitChild? row27785Orientation.signs box27785_6_gram18_run0 0 0 4 8 (-85562604682807) true = box27785_6_gram18_right := by decide +kernel

private def box27785_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram18_left.bind (run row27785Orientation.signs 5 0xa784b384b0838043b481))).map Grid.toRows)
private def box27785_6_gram19_run0 : Option (Grid 12) := box27785_6_gram19_run0Rows.map Grid.ofRows
private theorem box27785_6_gram19_run0_eq : (box27785_6_gram18_left.bind (run row27785Orientation.signs 5 0xa784b384b0838043b481)) = box27785_6_gram19_run0 := by decide +kernel

private theorem box27785_6_gram19_run : box27785_6_gram18_left.bind (run row27785Orientation.signs 5 0xa784b384b0838043b481) = box27785_6_gram19_run0 :=
  box27785_6_gram19_run0_eq

private def box27785_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram19_run0 0 0 3 4 (105561209999712) false).map Grid.toRows)
private def box27785_6_gram19_left : Option (Grid 12) := box27785_6_gram19_leftRows.map Grid.ofRows
private theorem box27785_6_gram19_left_eq : splitChild? row27785Orientation.signs box27785_6_gram19_run0 0 0 3 4 (105561209999712) false = box27785_6_gram19_left := by decide +kernel

private def box27785_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram19_run0 0 0 3 4 (105561209999712) true).map Grid.toRows)
private def box27785_6_gram19_right : Option (Grid 12) := box27785_6_gram19_rightRows.map Grid.ofRows
private theorem box27785_6_gram19_right_eq : splitChild? row27785Orientation.signs box27785_6_gram19_run0 0 0 3 4 (105561209999712) true = box27785_6_gram19_right := by decide +kernel

private def box27785_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram19_left.bind (run row27785Orientation.signs 11 0xb043a0435043a041a18454a3b493a193914354314031))).map Grid.toRows)
private def box27785_6_gram20_run0 : Option (Grid 12) := box27785_6_gram20_run0Rows.map Grid.ofRows
private theorem box27785_6_gram20_run0_eq : (box27785_6_gram19_left.bind (run row27785Orientation.signs 11 0xb043a0435043a041a18454a3b493a193914354314031)) = box27785_6_gram20_run0 := by decide +kernel

private theorem box27785_6_gram20_run : box27785_6_gram19_left.bind (run row27785Orientation.signs 11 0xb043a0435043a041a18454a3b493a193914354314031) = box27785_6_gram20_run0 :=
  box27785_6_gram20_run0_eq

private def box27785_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram20_run0 0 0 4 8 (-96479020782278) false).map Grid.toRows)
private def box27785_6_gram20_left : Option (Grid 12) := box27785_6_gram20_leftRows.map Grid.ofRows
private theorem box27785_6_gram20_left_eq : splitChild? row27785Orientation.signs box27785_6_gram20_run0 0 0 4 8 (-96479020782278) false = box27785_6_gram20_left := by decide +kernel

private def box27785_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram20_run0 0 0 4 8 (-96479020782278) true).map Grid.toRows)
private def box27785_6_gram20_right : Option (Grid 12) := box27785_6_gram20_rightRows.map Grid.ofRows
private theorem box27785_6_gram20_right_eq : splitChild? row27785Orientation.signs box27785_6_gram20_run0 0 0 4 8 (-96479020782278) true = box27785_6_gram20_right := by decide +kernel

private def box27785_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram20_left.bind (run row27785Orientation.signs 32 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072b57142b0b490b2703270a3b8b7a864b770a4ba74a043b072a3b8b7a870a4ba84ba74b1936072b781a051b49075a471a470a4a784b3847384b184a184b0848043))).map Grid.toRows)
private def box27785_6_gram21_run0 : Option (Grid 12) := box27785_6_gram21_run0Rows.map Grid.ofRows
private theorem box27785_6_gram21_run0_eq : (box27785_6_gram20_left.bind (run row27785Orientation.signs 32 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072b57142b0b490b2703270a3b8b7a864b770a4ba74a043b072a3b8b7a870a4ba84ba74b1936072b781a051b49075a471a470a4a784b3847384b184a184b0848043)) = box27785_6_gram21_run0 := by decide +kernel

private def box27785_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram21_run0.bind (run row27785Orientation.signs 32 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072))).map Grid.toRows)
private def box27785_6_gram21_run32 : Option (Grid 12) := box27785_6_gram21_run32Rows.map Grid.ofRows
private theorem box27785_6_gram21_run32_eq : (box27785_6_gram21_run0.bind (run row27785Orientation.signs 32 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072)) = box27785_6_gram21_run32 := by decide +kernel

private def box27785_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram21_run32.bind (run row27785Orientation.signs 1 0x7152))).map Grid.toRows)
private def box27785_6_gram21_run64 : Option (Grid 12) := box27785_6_gram21_run64Rows.map Grid.ofRows
private theorem box27785_6_gram21_run64_eq : (box27785_6_gram21_run32.bind (run row27785Orientation.signs 1 0x7152)) = box27785_6_gram21_run64 := by decide +kernel

private theorem box27785_6_gram21_run : box27785_6_gram20_left.bind (run row27785Orientation.signs 65 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072b57142b0b490b2703270a3b8b7a864b770a4ba74a043b072a3b8b7a870a4ba84ba74b1936072b781a051b49075a471a470a4a784b3847384b184a184b0848043) = box27785_6_gram21_run64 :=
  run_from_eq row27785Orientation.signs 32 33 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072b57142b0b490b2703270a3b8b7a864b770a4ba74a043b072a3b8b7a870a4ba84ba74b1936072b781a051b49075a471a470a4a784b3847384b184a184b0848043 box27785_6_gram21_run0_eq (run_from_eq row27785Orientation.signs 32 1 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072 box27785_6_gram21_run32_eq (box27785_6_gram21_run64_eq))

def box27785_6_gram21 : Tree 12 := .close 65 0x715275323240213042b721b752b6b27675a454a352a342a3a273a253b5435341b490b24032407620a3b8b7a842b752b6b27673b460b4ba74a27454a3527376b2b072b57142b0b490b2703270a3b8b7a864b770a4ba74a043b072a3b8b7a870a4ba84ba74b1936072b781a051b49075a471a470a4a784b3847384b184a184b0848043
private theorem box27785_6_gram21_checked : box27785_6_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram21_run (by decide +kernel)

private def box27785_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram20_right.bind (run row27785Orientation.signs 3 0x71a4a784a184))).map Grid.toRows)
private def box27785_6_gram22_run0 : Option (Grid 12) := box27785_6_gram22_run0Rows.map Grid.ofRows
private theorem box27785_6_gram22_run0_eq : (box27785_6_gram20_right.bind (run row27785Orientation.signs 3 0x71a4a784a184)) = box27785_6_gram22_run0 := by decide +kernel

private theorem box27785_6_gram22_run : box27785_6_gram20_right.bind (run row27785Orientation.signs 3 0x71a4a784a184) = box27785_6_gram22_run0 :=
  box27785_6_gram22_run0_eq

private def box27785_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram22_run0 0 0 3 4 (95510556056916) false).map Grid.toRows)
private def box27785_6_gram22_left : Option (Grid 12) := box27785_6_gram22_leftRows.map Grid.ofRows
private theorem box27785_6_gram22_left_eq : splitChild? row27785Orientation.signs box27785_6_gram22_run0 0 0 3 4 (95510556056916) false = box27785_6_gram22_left := by decide +kernel

private def box27785_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram22_run0 0 0 3 4 (95510556056916) true).map Grid.toRows)
private def box27785_6_gram22_right : Option (Grid 12) := box27785_6_gram22_rightRows.map Grid.ofRows
private theorem box27785_6_gram22_right_eq : splitChild? row27785Orientation.signs box27785_6_gram22_run0 0 0 3 4 (95510556056916) true = box27785_6_gram22_right := by decide +kernel

private def box27785_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram22_left.bind (run row27785Orientation.signs 20 0x21b6617575a471a4a15454a376b2b781b281827121808270a3847084b19391438143804354314031))).map Grid.toRows)
private def box27785_6_gram23_run0 : Option (Grid 12) := box27785_6_gram23_run0Rows.map Grid.ofRows
private theorem box27785_6_gram23_run0_eq : (box27785_6_gram22_left.bind (run row27785Orientation.signs 20 0x21b6617575a471a4a15454a376b2b781b281827121808270a3847084b19391438143804354314031)) = box27785_6_gram23_run0 := by decide +kernel

private theorem box27785_6_gram23_run : box27785_6_gram22_left.bind (run row27785Orientation.signs 20 0x21b6617575a471a4a15454a376b2b781b281827121808270a3847084b19391438143804354314031) = box27785_6_gram23_run0 :=
  box27785_6_gram23_run0_eq

def box27785_6_gram23 : Tree 12 := .close 20 0x21b6617575a471a4a15454a376b2b781b281827121808270a3847084b19391438143804354314031
private theorem box27785_6_gram23_checked : box27785_6_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram23_run (by decide +kernel)

private def box27785_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram22_right.bind (run row27785Orientation.signs 30 0x706276b1617575a454a3762060b470a4a384a043a3b8b7a864b7ba74b19360726481b490ba4061a570a4a184b08491438143b043a043904380434031))).map Grid.toRows)
private def box27785_6_gram24_run0 : Option (Grid 12) := box27785_6_gram24_run0Rows.map Grid.ofRows
private theorem box27785_6_gram24_run0_eq : (box27785_6_gram22_right.bind (run row27785Orientation.signs 30 0x706276b1617575a454a3762060b470a4a384a043a3b8b7a864b7ba74b19360726481b490ba4061a570a4a184b08491438143b043a043904380434031)) = box27785_6_gram24_run0 := by decide +kernel

private theorem box27785_6_gram24_run : box27785_6_gram22_right.bind (run row27785Orientation.signs 30 0x706276b1617575a454a3762060b470a4a384a043a3b8b7a864b7ba74b19360726481b490ba4061a570a4a184b08491438143b043a043904380434031) = box27785_6_gram24_run0 :=
  box27785_6_gram24_run0_eq

def box27785_6_gram24 : Tree 12 := .close 30 0x706276b1617575a454a3762060b470a4a384a043a3b8b7a864b7ba74b19360726481b490ba4061a570a4a184b08491438143b043a043904380434031
private theorem box27785_6_gram24_checked : box27785_6_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram24_run (by decide +kernel)

def box27785_6_gram22 : Tree 12 := .split 3 0x71a4a784a184 3 4 (95510556056916) box27785_6_gram23 box27785_6_gram24
private theorem box27785_6_gram22_checked : box27785_6_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram22_run box27785_6_gram22_left_eq box27785_6_gram22_right_eq box27785_6_gram23_checked box27785_6_gram24_checked

def box27785_6_gram20 : Tree 12 := .split 11 0xb043a0435043a041a18454a3b493a193914354314031 4 8 (-96479020782278) box27785_6_gram21 box27785_6_gram22
private theorem box27785_6_gram20_checked : box27785_6_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram20_run box27785_6_gram20_left_eq box27785_6_gram20_right_eq box27785_6_gram21_checked box27785_6_gram22_checked

private def box27785_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram19_right.bind (run row27785Orientation.signs 15 0xba74a041b490a184b193b083a19797b4b3849143b043a043904380434031))).map Grid.toRows)
private def box27785_6_gram25_run0 : Option (Grid 12) := box27785_6_gram25_run0Rows.map Grid.ofRows
private theorem box27785_6_gram25_run0_eq : (box27785_6_gram19_right.bind (run row27785Orientation.signs 15 0xba74a041b490a184b193b083a19797b4b3849143b043a043904380434031)) = box27785_6_gram25_run0 := by decide +kernel

private theorem box27785_6_gram25_run : box27785_6_gram19_right.bind (run row27785Orientation.signs 15 0xba74a041b490a184b193b083a19797b4b3849143b043a043904380434031) = box27785_6_gram25_run0 :=
  box27785_6_gram25_run0_eq

private def box27785_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram25_run0 0 0 4 8 (-96479020782278) false).map Grid.toRows)
private def box27785_6_gram25_left : Option (Grid 12) := box27785_6_gram25_leftRows.map Grid.ofRows
private theorem box27785_6_gram25_left_eq : splitChild? row27785Orientation.signs box27785_6_gram25_run0 0 0 4 8 (-96479020782278) false = box27785_6_gram25_left := by decide +kernel

private def box27785_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram25_run0 0 0 4 8 (-96479020782278) true).map Grid.toRows)
private def box27785_6_gram25_right : Option (Grid 12) := box27785_6_gram25_rightRows.map Grid.ofRows
private theorem box27785_6_gram25_right_eq : splitChild? row27785Orientation.signs box27785_6_gram25_run0 0 0 4 8 (-96479020782278) true = box27785_6_gram25_right := by decide +kernel

private def box27785_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram25_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b5415431b490b240324043b9a3b873b8b7a842b752b67384ba7454a352a3b193a2739143b043b5714031b490b270327043b9a3b873b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043))).map Grid.toRows)
private def box27785_6_gram26_run0 : Option (Grid 12) := box27785_6_gram26_run0Rows.map Grid.ofRows
private theorem box27785_6_gram26_run0_eq : (box27785_6_gram25_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b5415431b490b240324043b9a3b873b8b7a842b752b67384ba7454a352a3b193a2739143b043b5714031b490b270327043b9a3b873b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043)) = box27785_6_gram26_run0 := by decide +kernel

private def box27785_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram26_run0.bind (run row27785Orientation.signs 16 0xb275b26575a352a3a273a253b5627532b5415431b490b240324043b9a3b873b8))).map Grid.toRows)
private def box27785_6_gram26_run32 : Option (Grid 12) := box27785_6_gram26_run32Rows.map Grid.ofRows
private theorem box27785_6_gram26_run32_eq : (box27785_6_gram26_run0.bind (run row27785Orientation.signs 16 0xb275b26575a352a3a273a253b5627532b5415431b490b240324043b9a3b873b8)) = box27785_6_gram26_run32 := by decide +kernel

private theorem box27785_6_gram26_run : box27785_6_gram25_left.bind (run row27785Orientation.signs 48 0xb275b26575a352a3a273a253b5627532b5415431b490b240324043b9a3b873b8b7a842b752b67384ba7454a352a3b193a2739143b043b5714031b490b270327043b9a3b873b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043) = box27785_6_gram26_run32 :=
  run_from_eq row27785Orientation.signs 32 16 0xb275b26575a352a3a273a253b5627532b5415431b490b240324043b9a3b873b8b7a842b752b67384ba7454a352a3b193a2739143b043b5714031b490b270327043b9a3b873b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043 box27785_6_gram26_run0_eq (box27785_6_gram26_run32_eq)

def box27785_6_gram26 : Tree 12 := .close 48 0xb275b26575a352a3a273a253b5627532b5415431b490b240324043b9a3b873b8b7a842b752b67384ba7454a352a3b193a2739143b043b5714031b490b270327043b9a3b873b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043
private theorem box27785_6_gram26_checked : box27785_6_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram26_run (by decide +kernel)

private def box27785_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram25_right.bind (run row27785Orientation.signs 32 0x217575a352a3a27353a2a35273527532324042b721b7428752b6b26552a3a273a253b571b271827132a0213052b6a273a2537532b571b27132a0213052b6a273a2537532b27132a0213052b6a2735273b27132a02130a27332a075a3a273b5713270a3b8b7a8a28775a471a470a4ba84a7847384a184a084))).map Grid.toRows)
private def box27785_6_gram27_run0 : Option (Grid 12) := box27785_6_gram27_run0Rows.map Grid.ofRows
private theorem box27785_6_gram27_run0_eq : (box27785_6_gram25_right.bind (run row27785Orientation.signs 32 0x217575a352a3a27353a2a35273527532324042b721b7428752b6b26552a3a273a253b571b271827132a0213052b6a273a2537532b571b27132a0213052b6a273a2537532b27132a0213052b6a2735273b27132a02130a27332a075a3a273b5713270a3b8b7a8a28775a471a470a4ba84a7847384a184a084)) = box27785_6_gram27_run0 := by decide +kernel

private def box27785_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram27_run0.bind (run row27785Orientation.signs 28 0x217575a352a3a27353a2a35273527532324042b721b7428752b6b26552a3a273a253b571b271827132a0213052b6a273a2537532b571b271))).map Grid.toRows)
private def box27785_6_gram27_run32 : Option (Grid 12) := box27785_6_gram27_run32Rows.map Grid.ofRows
private theorem box27785_6_gram27_run32_eq : (box27785_6_gram27_run0.bind (run row27785Orientation.signs 28 0x217575a352a3a27353a2a35273527532324042b721b7428752b6b26552a3a273a253b571b271827132a0213052b6a273a2537532b571b271)) = box27785_6_gram27_run32 := by decide +kernel

private theorem box27785_6_gram27_run : box27785_6_gram25_right.bind (run row27785Orientation.signs 60 0x217575a352a3a27353a2a35273527532324042b721b7428752b6b26552a3a273a253b571b271827132a0213052b6a273a2537532b571b27132a0213052b6a273a2537532b27132a0213052b6a2735273b27132a02130a27332a075a3a273b5713270a3b8b7a8a28775a471a470a4ba84a7847384a184a084) = box27785_6_gram27_run32 :=
  run_from_eq row27785Orientation.signs 32 28 0x217575a352a3a27353a2a35273527532324042b721b7428752b6b26552a3a273a253b571b271827132a0213052b6a273a2537532b571b27132a0213052b6a273a2537532b27132a0213052b6a2735273b27132a02130a27332a075a3a273b5713270a3b8b7a8a28775a471a470a4ba84a7847384a184a084 box27785_6_gram27_run0_eq (box27785_6_gram27_run32_eq)

def box27785_6_gram27 : Tree 12 := .close 60 0x217575a352a3a27353a2a35273527532324042b721b7428752b6b26552a3a273a253b571b271827132a0213052b6a273a2537532b571b27132a0213052b6a273a2537532b27132a0213052b6a2735273b27132a02130a27332a075a3a273b5713270a3b8b7a8a28775a471a470a4ba84a7847384a184a084
private theorem box27785_6_gram27_checked : box27785_6_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram27_run (by decide +kernel)

def box27785_6_gram25 : Tree 12 := .split 15 0xba74a041b490a184b193b083a19797b4b3849143b043a043904380434031 4 8 (-96479020782278) box27785_6_gram26 box27785_6_gram27
private theorem box27785_6_gram25_checked : box27785_6_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram25_run box27785_6_gram25_left_eq box27785_6_gram25_right_eq box27785_6_gram26_checked box27785_6_gram27_checked

def box27785_6_gram19 : Tree 12 := .split 5 0xa784b384b0838043b481 3 4 (105561209999712) box27785_6_gram20 box27785_6_gram25
private theorem box27785_6_gram19_checked : box27785_6_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram19_run box27785_6_gram19_left_eq box27785_6_gram19_right_eq box27785_6_gram20_checked box27785_6_gram25_checked

private def box27785_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram18_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_6_gram28_run0 : Option (Grid 12) := box27785_6_gram28_run0Rows.map Grid.ofRows
private theorem box27785_6_gram28_run0_eq : (box27785_6_gram18_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_6_gram28_run0 := by decide +kernel

private theorem box27785_6_gram28_run : box27785_6_gram18_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_6_gram28_run0 :=
  box27785_6_gram28_run0_eq

private def box27785_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram28_run0 0 0 3 4 (105561209999712) false).map Grid.toRows)
private def box27785_6_gram28_left : Option (Grid 12) := box27785_6_gram28_leftRows.map Grid.ofRows
private theorem box27785_6_gram28_left_eq : splitChild? row27785Orientation.signs box27785_6_gram28_run0 0 0 3 4 (105561209999712) false = box27785_6_gram28_left := by decide +kernel

private def box27785_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram28_run0 0 0 3 4 (105561209999712) true).map Grid.toRows)
private def box27785_6_gram28_right : Option (Grid 12) := box27785_6_gram28_rightRows.map Grid.ofRows
private theorem box27785_6_gram28_right_eq : splitChild? row27785Orientation.signs box27785_6_gram28_run0 0 0 3 4 (105561209999712) true = box27785_6_gram28_right := by decide +kernel

private def box27785_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram28_left.bind (run row27785Orientation.signs 21 0x827121808271218082712180827070a4a08481939843a043a041984071a4a184a1939143804354314031))).map Grid.toRows)
private def box27785_6_gram29_run0 : Option (Grid 12) := box27785_6_gram29_run0Rows.map Grid.ofRows
private theorem box27785_6_gram29_run0_eq : (box27785_6_gram28_left.bind (run row27785Orientation.signs 21 0x827121808271218082712180827070a4a08481939843a043a041984071a4a184a1939143804354314031)) = box27785_6_gram29_run0 := by decide +kernel

private theorem box27785_6_gram29_run : box27785_6_gram28_left.bind (run row27785Orientation.signs 21 0x827121808271218082712180827070a4a08481939843a043a041984071a4a184a1939143804354314031) = box27785_6_gram29_run0 :=
  box27785_6_gram29_run0_eq

private def box27785_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram29_run0 0 0 4 8 (-74646188583336) false).map Grid.toRows)
private def box27785_6_gram29_left : Option (Grid 12) := box27785_6_gram29_leftRows.map Grid.ofRows
private theorem box27785_6_gram29_left_eq : splitChild? row27785Orientation.signs box27785_6_gram29_run0 0 0 4 8 (-74646188583336) false = box27785_6_gram29_left := by decide +kernel

private def box27785_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram29_run0 0 0 4 8 (-74646188583336) true).map Grid.toRows)
private def box27785_6_gram29_right : Option (Grid 12) := box27785_6_gram29_rightRows.map Grid.ofRows
private theorem box27785_6_gram29_right_eq : splitChild? row27785Orientation.signs box27785_6_gram29_run0 0 0 4 8 (-74646188583336) true = box27785_6_gram29_right := by decide +kernel

private def box27785_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram29_left.bind (run row27785Orientation.signs 12 0x54a376b2b2818271218061a571a4a784a384b184a1848043))).map Grid.toRows)
private def box27785_6_gram30_run0 : Option (Grid 12) := box27785_6_gram30_run0Rows.map Grid.ofRows
private theorem box27785_6_gram30_run0_eq : (box27785_6_gram29_left.bind (run row27785Orientation.signs 12 0x54a376b2b2818271218061a571a4a784a384b184a1848043)) = box27785_6_gram30_run0 := by decide +kernel

private theorem box27785_6_gram30_run : box27785_6_gram29_left.bind (run row27785Orientation.signs 12 0x54a376b2b2818271218061a571a4a784a384b184a1848043) = box27785_6_gram30_run0 :=
  box27785_6_gram30_run0_eq

private def box27785_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram30_run0 0 0 3 4 (95510556056916) false).map Grid.toRows)
private def box27785_6_gram30_left : Option (Grid 12) := box27785_6_gram30_leftRows.map Grid.ofRows
private theorem box27785_6_gram30_left_eq : splitChild? row27785Orientation.signs box27785_6_gram30_run0 0 0 3 4 (95510556056916) false = box27785_6_gram30_left := by decide +kernel

private def box27785_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram30_run0 0 0 3 4 (95510556056916) true).map Grid.toRows)
private def box27785_6_gram30_right : Option (Grid 12) := box27785_6_gram30_rightRows.map Grid.ofRows
private theorem box27785_6_gram30_right_eq : splitChild? row27785Orientation.signs box27785_6_gram30_run0 0 0 3 4 (95510556056916) true = box27785_6_gram30_right := by decide +kernel

private def box27785_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram30_left.bind (run row27785Orientation.signs 16 0x816286b1867182712180b198617575a4758454a3819398438543914380435431))).map Grid.toRows)
private def box27785_6_gram31_run0 : Option (Grid 12) := box27785_6_gram31_run0Rows.map Grid.ofRows
private theorem box27785_6_gram31_run0_eq : (box27785_6_gram30_left.bind (run row27785Orientation.signs 16 0x816286b1867182712180b198617575a4758454a3819398438543914380435431)) = box27785_6_gram31_run0 := by decide +kernel

private theorem box27785_6_gram31_run : box27785_6_gram30_left.bind (run row27785Orientation.signs 16 0x816286b1867182712180b198617575a4758454a3819398438543914380435431) = box27785_6_gram31_run0 :=
  box27785_6_gram31_run0_eq

def box27785_6_gram31 : Tree 12 := .close 16 0x816286b1867182712180b198617575a4758454a3819398438543914380435431
private theorem box27785_6_gram31_checked : box27785_6_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram31_run (by decide +kernel)

private def box27785_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram30_right.bind (run row27785Orientation.signs 23 0x752152b621b6617575a454a376b2b781b2818271b541b4902180b198a384b0848193b08398439143904380434031))).map Grid.toRows)
private def box27785_6_gram32_run0 : Option (Grid 12) := box27785_6_gram32_run0Rows.map Grid.ofRows
private theorem box27785_6_gram32_run0_eq : (box27785_6_gram30_right.bind (run row27785Orientation.signs 23 0x752152b621b6617575a454a376b2b781b2818271b541b4902180b198a384b0848193b08398439143904380434031)) = box27785_6_gram32_run0 := by decide +kernel

private theorem box27785_6_gram32_run : box27785_6_gram30_right.bind (run row27785Orientation.signs 23 0x752152b621b6617575a454a376b2b781b2818271b541b4902180b198a384b0848193b08398439143904380434031) = box27785_6_gram32_run0 :=
  box27785_6_gram32_run0_eq

def box27785_6_gram32 : Tree 12 := .close 23 0x752152b621b6617575a454a376b2b781b2818271b541b4902180b198a384b0848193b08398439143904380434031
private theorem box27785_6_gram32_checked : box27785_6_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram32_run (by decide +kernel)

def box27785_6_gram30 : Tree 12 := .split 12 0x54a376b2b2818271218061a571a4a784a384b184a1848043 3 4 (95510556056916) box27785_6_gram31 box27785_6_gram32
private theorem box27785_6_gram30_checked : box27785_6_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram30_run box27785_6_gram30_left_eq box27785_6_gram30_right_eq box27785_6_gram31_checked box27785_6_gram32_checked

private def box27785_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram29_right.bind (run row27785Orientation.signs 20 0x81b991b8b176617576212180617575a454a382717621218061a571a4a784a384a184819398438043))).map Grid.toRows)
private def box27785_6_gram33_run0 : Option (Grid 12) := box27785_6_gram33_run0Rows.map Grid.ofRows
private theorem box27785_6_gram33_run0_eq : (box27785_6_gram29_right.bind (run row27785Orientation.signs 20 0x81b991b8b176617576212180617575a454a382717621218061a571a4a784a384a184819398438043)) = box27785_6_gram33_run0 := by decide +kernel

private theorem box27785_6_gram33_run : box27785_6_gram29_right.bind (run row27785Orientation.signs 20 0x81b991b8b176617576212180617575a454a382717621218061a571a4a784a384a184819398438043) = box27785_6_gram33_run0 :=
  box27785_6_gram33_run0_eq

def box27785_6_gram33 : Tree 12 := .close 20 0x81b991b8b176617576212180617575a454a382717621218061a571a4a784a384a184819398438043
private theorem box27785_6_gram33_checked : box27785_6_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram33_run (by decide +kernel)

def box27785_6_gram29 : Tree 12 := .split 21 0x827121808271218082712180827070a4a08481939843a043a041984071a4a184a1939143804354314031 4 8 (-74646188583336) box27785_6_gram30 box27785_6_gram33
private theorem box27785_6_gram29_checked : box27785_6_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram29_run box27785_6_gram29_left_eq box27785_6_gram29_right_eq box27785_6_gram30_checked box27785_6_gram33_checked

private def box27785_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram28_right.bind (run row27785Orientation.signs 5 0xa1939143a04390434031))).map Grid.toRows)
private def box27785_6_gram34_run0 : Option (Grid 12) := box27785_6_gram34_run0Rows.map Grid.ofRows
private theorem box27785_6_gram34_run0_eq : (box27785_6_gram28_right.bind (run row27785Orientation.signs 5 0xa1939143a04390434031)) = box27785_6_gram34_run0 := by decide +kernel

private theorem box27785_6_gram34_run : box27785_6_gram28_right.bind (run row27785Orientation.signs 5 0xa1939143a04390434031) = box27785_6_gram34_run0 :=
  box27785_6_gram34_run0_eq

private def box27785_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram34_run0 0 0 4 8 (-74646188583336) false).map Grid.toRows)
private def box27785_6_gram34_left : Option (Grid 12) := box27785_6_gram34_leftRows.map Grid.ofRows
private theorem box27785_6_gram34_left_eq : splitChild? row27785Orientation.signs box27785_6_gram34_run0 0 0 4 8 (-74646188583336) false = box27785_6_gram34_left := by decide +kernel

private def box27785_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram34_run0 0 0 4 8 (-74646188583336) true).map Grid.toRows)
private def box27785_6_gram34_right : Option (Grid 12) := box27785_6_gram34_rightRows.map Grid.ofRows
private theorem box27785_6_gram34_right_eq : splitChild? row27785Orientation.signs box27785_6_gram34_run0 0 0 4 8 (-74646188583336) true = box27785_6_gram34_right := by decide +kernel

private def box27785_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram34_left.bind (run row27785Orientation.signs 17 0xa2733270a3b870a4ba84a084ba74a041b490a287a784b3847384a184b084b0838043))).map Grid.toRows)
private def box27785_6_gram35_run0 : Option (Grid 12) := box27785_6_gram35_run0Rows.map Grid.ofRows
private theorem box27785_6_gram35_run0_eq : (box27785_6_gram34_left.bind (run row27785Orientation.signs 17 0xa2733270a3b870a4ba84a084ba74a041b490a287a784b3847384a184b084b0838043)) = box27785_6_gram35_run0 := by decide +kernel

private theorem box27785_6_gram35_run : box27785_6_gram34_left.bind (run row27785Orientation.signs 17 0xa2733270a3b870a4ba84a084ba74a041b490a287a784b3847384a184b084b0838043) = box27785_6_gram35_run0 :=
  box27785_6_gram35_run0_eq

private def box27785_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram35_run0 0 0 3 4 (115611863942508) false).map Grid.toRows)
private def box27785_6_gram35_left : Option (Grid 12) := box27785_6_gram35_leftRows.map Grid.ofRows
private theorem box27785_6_gram35_left_eq : splitChild? row27785Orientation.signs box27785_6_gram35_run0 0 0 3 4 (115611863942508) false = box27785_6_gram35_left := by decide +kernel

private def box27785_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram35_run0 0 0 3 4 (115611863942508) true).map Grid.toRows)
private def box27785_6_gram35_right : Option (Grid 12) := box27785_6_gram35_rightRows.map Grid.ofRows
private theorem box27785_6_gram35_right_eq : splitChild? row27785Orientation.signs box27785_6_gram35_run0 0 0 3 4 (115611863942508) true = box27785_6_gram35_right := by decide +kernel

private def box27785_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram35_left.bind (run row27785Orientation.signs 32 0x706276b161757532762052b660b4b08452a3b571b271b4906450213060b4b084b07232a0b49064b7b27675a3a2735043b072534132a0762061a560b475a471a454a3a193a27364b773a4a384b084a3b8b7a8a1848193984360729031b4903270ba40a940984070a47384b084a084b193b0839143a0439043804354314031))).map Grid.toRows)
private def box27785_6_gram36_run0 : Option (Grid 12) := box27785_6_gram36_run0Rows.map Grid.ofRows
private theorem box27785_6_gram36_run0_eq : (box27785_6_gram35_left.bind (run row27785Orientation.signs 32 0x706276b161757532762052b660b4b08452a3b571b271b4906450213060b4b084b07232a0b49064b7b27675a3a2735043b072534132a0762061a560b475a471a454a3a193a27364b773a4a384b084a3b8b7a8a1848193984360729031b4903270ba40a940984070a47384b084a084b193b0839143a0439043804354314031)) = box27785_6_gram36_run0 := by decide +kernel

private def box27785_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram36_run0.bind (run row27785Orientation.signs 31 0x706276b161757532762052b660b4b08452a3b571b271b4906450213060b4b084b07232a0b49064b7b27675a3a2735043b072534132a0762061a560b475a4))).map Grid.toRows)
private def box27785_6_gram36_run32 : Option (Grid 12) := box27785_6_gram36_run32Rows.map Grid.ofRows
private theorem box27785_6_gram36_run32_eq : (box27785_6_gram36_run0.bind (run row27785Orientation.signs 31 0x706276b161757532762052b660b4b08452a3b571b271b4906450213060b4b084b07232a0b49064b7b27675a3a2735043b072534132a0762061a560b475a4)) = box27785_6_gram36_run32 := by decide +kernel

private theorem box27785_6_gram36_run : box27785_6_gram35_left.bind (run row27785Orientation.signs 63 0x706276b161757532762052b660b4b08452a3b571b271b4906450213060b4b084b07232a0b49064b7b27675a3a2735043b072534132a0762061a560b475a471a454a3a193a27364b773a4a384b084a3b8b7a8a1848193984360729031b4903270ba40a940984070a47384b084a084b193b0839143a0439043804354314031) = box27785_6_gram36_run32 :=
  run_from_eq row27785Orientation.signs 32 31 0x706276b161757532762052b660b4b08452a3b571b271b4906450213060b4b084b07232a0b49064b7b27675a3a2735043b072534132a0762061a560b475a471a454a3a193a27364b773a4a384b084a3b8b7a8a1848193984360729031b4903270ba40a940984070a47384b084a084b193b0839143a0439043804354314031 box27785_6_gram36_run0_eq (box27785_6_gram36_run32_eq)

def box27785_6_gram36 : Tree 12 := .close 63 0x706276b161757532762052b660b4b08452a3b571b271b4906450213060b4b084b07232a0b49064b7b27675a3a2735043b072534132a0762061a560b475a471a454a3a193a27364b773a4a384b084a3b8b7a8a1848193984360729031b4903270ba40a940984070a47384b084a084b193b0839143a0439043804354314031
private theorem box27785_6_gram36_checked : box27785_6_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram36_run (by decide +kernel)

private def box27785_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram35_right.bind (run row27785Orientation.signs 32 0xa152a251213052b652a3a273b571b27132a02130b18475a3b193a27332a0a3b8b7a871a4b394ba84a27332a0b49075a47384b084a084a1939143b043a043904380434031))).map Grid.toRows)
private def box27785_6_gram37_run0 : Option (Grid 12) := box27785_6_gram37_run0Rows.map Grid.ofRows
private theorem box27785_6_gram37_run0_eq : (box27785_6_gram35_right.bind (run row27785Orientation.signs 32 0xa152a251213052b652a3a273b571b27132a02130b18475a3b193a27332a0a3b8b7a871a4b394ba84a27332a0b49075a47384b084a084a1939143b043a043904380434031)) = box27785_6_gram37_run0 := by decide +kernel

private def box27785_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram37_run0.bind (run row27785Orientation.signs 2 0xa152a251))).map Grid.toRows)
private def box27785_6_gram37_run32 : Option (Grid 12) := box27785_6_gram37_run32Rows.map Grid.ofRows
private theorem box27785_6_gram37_run32_eq : (box27785_6_gram37_run0.bind (run row27785Orientation.signs 2 0xa152a251)) = box27785_6_gram37_run32 := by decide +kernel

private theorem box27785_6_gram37_run : box27785_6_gram35_right.bind (run row27785Orientation.signs 34 0xa152a251213052b652a3a273b571b27132a02130b18475a3b193a27332a0a3b8b7a871a4b394ba84a27332a0b49075a47384b084a084a1939143b043a043904380434031) = box27785_6_gram37_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0xa152a251213052b652a3a273b571b27132a02130b18475a3b193a27332a0a3b8b7a871a4b394ba84a27332a0b49075a47384b084a084a1939143b043a043904380434031 box27785_6_gram37_run0_eq (box27785_6_gram37_run32_eq)

def box27785_6_gram37 : Tree 12 := .close 34 0xa152a251213052b652a3a273b571b27132a02130b18475a3b193a27332a0a3b8b7a871a4b394ba84a27332a0b49075a47384b084a084a1939143b043a043904380434031
private theorem box27785_6_gram37_checked : box27785_6_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram37_run (by decide +kernel)

def box27785_6_gram35 : Tree 12 := .split 17 0xa2733270a3b870a4ba84a084ba74a041b490a287a784b3847384a184b084b0838043 3 4 (115611863942508) box27785_6_gram36 box27785_6_gram37
private theorem box27785_6_gram35_checked : box27785_6_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram35_run box27785_6_gram35_left_eq box27785_6_gram35_right_eq box27785_6_gram36_checked box27785_6_gram37_checked

private def box27785_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram34_right.bind (run row27785Orientation.signs 8 0x75a3a041a28775a4a7847384b184a184))).map Grid.toRows)
private def box27785_6_gram38_run0 : Option (Grid 12) := box27785_6_gram38_run0Rows.map Grid.ofRows
private theorem box27785_6_gram38_run0_eq : (box27785_6_gram34_right.bind (run row27785Orientation.signs 8 0x75a3a041a28775a4a7847384b184a184)) = box27785_6_gram38_run0 := by decide +kernel

private theorem box27785_6_gram38_run : box27785_6_gram34_right.bind (run row27785Orientation.signs 8 0x75a3a041a28775a4a7847384b184a184) = box27785_6_gram38_run0 :=
  box27785_6_gram38_run0_eq

private def box27785_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram38_run0 0 0 3 4 (115611863942508) false).map Grid.toRows)
private def box27785_6_gram38_left : Option (Grid 12) := box27785_6_gram38_leftRows.map Grid.ofRows
private theorem box27785_6_gram38_left_eq : splitChild? row27785Orientation.signs box27785_6_gram38_run0 0 0 3 4 (115611863942508) false = box27785_6_gram38_left := by decide +kernel

private def box27785_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram38_run0 0 0 3 4 (115611863942508) true).map Grid.toRows)
private def box27785_6_gram38_right : Option (Grid 12) := box27785_6_gram38_rightRows.map Grid.ofRows
private theorem box27785_6_gram38_right_eq : splitChild? row27785Orientation.signs box27785_6_gram38_run0 0 0 3 4 (115611863942508) true = box27785_6_gram38_right := by decide +kernel

private def box27785_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram38_left.bind (run row27785Orientation.signs 32 0x21b661b5b175617575a3b193b56261527532b571b2715341752121807620b7a8b398b19852b660b471a4b3847384a184b08475a354a352a3a1938193a2739843647260726481b571b2718271ba90b4904280218082703270ba40a940984073a471a470a4a3847384a184b084a084b193b08391438143a043904380434031))).map Grid.toRows)
private def box27785_6_gram39_run0 : Option (Grid 12) := box27785_6_gram39_run0Rows.map Grid.ofRows
private theorem box27785_6_gram39_run0_eq : (box27785_6_gram38_left.bind (run row27785Orientation.signs 32 0x21b661b5b175617575a3b193b56261527532b571b2715341752121807620b7a8b398b19852b660b471a4b3847384a184b08475a354a352a3a1938193a2739843647260726481b571b2718271ba90b4904280218082703270ba40a940984073a471a470a4a3847384a184b084a084b193b08391438143a043904380434031)) = box27785_6_gram39_run0 := by decide +kernel

private def box27785_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram39_run0.bind (run row27785Orientation.signs 31 0x21b661b5b175617575a3b193b56261527532b571b2715341752121807620b7a8b398b19852b660b471a4b3847384a184b08475a354a352a3a1938193a273))).map Grid.toRows)
private def box27785_6_gram39_run32 : Option (Grid 12) := box27785_6_gram39_run32Rows.map Grid.ofRows
private theorem box27785_6_gram39_run32_eq : (box27785_6_gram39_run0.bind (run row27785Orientation.signs 31 0x21b661b5b175617575a3b193b56261527532b571b2715341752121807620b7a8b398b19852b660b471a4b3847384a184b08475a354a352a3a1938193a273)) = box27785_6_gram39_run32 := by decide +kernel

private theorem box27785_6_gram39_run : box27785_6_gram38_left.bind (run row27785Orientation.signs 63 0x21b661b5b175617575a3b193b56261527532b571b2715341752121807620b7a8b398b19852b660b471a4b3847384a184b08475a354a352a3a1938193a2739843647260726481b571b2718271ba90b4904280218082703270ba40a940984073a471a470a4a3847384a184b084a084b193b08391438143a043904380434031) = box27785_6_gram39_run32 :=
  run_from_eq row27785Orientation.signs 32 31 0x21b661b5b175617575a3b193b56261527532b571b2715341752121807620b7a8b398b19852b660b471a4b3847384a184b08475a354a352a3a1938193a2739843647260726481b571b2718271ba90b4904280218082703270ba40a940984073a471a470a4a3847384a184b084a084b193b08391438143a043904380434031 box27785_6_gram39_run0_eq (box27785_6_gram39_run32_eq)

def box27785_6_gram39 : Tree 12 := .close 63 0x21b661b5b175617575a3b193b56261527532b571b2715341752121807620b7a8b398b19852b660b471a4b3847384a184b08475a354a352a3a1938193a2739843647260726481b571b2718271ba90b4904280218082703270ba40a940984073a471a470a4a3847384a184b084a084b193b08391438143a043904380434031
private theorem box27785_6_gram39_checked : box27785_6_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram39_run (by decide +kernel)

private def box27785_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram38_right.bind (run row27785Orientation.signs 32 0xa25121b0a24042b721b752b6b175b265b08475a352a3a273b5627532b571b27132a0213052b673a4a38452a3b193a273b571b27132a02130a3b8b7a871a4b39475a3b193a193a27332a0b490ba40a940a3b8b394ba84b084a273a3419031ba90b4903270ba4070a4b3847384a184b084a084b08391438143a043904380434031))).map Grid.toRows)
private def box27785_6_gram40_run0 : Option (Grid 12) := box27785_6_gram40_run0Rows.map Grid.ofRows
private theorem box27785_6_gram40_run0_eq : (box27785_6_gram38_right.bind (run row27785Orientation.signs 32 0xa25121b0a24042b721b752b6b175b265b08475a352a3a273b5627532b571b27132a0213052b673a4a38452a3b193a273b571b27132a02130a3b8b7a871a4b39475a3b193a193a27332a0b490ba40a940a3b8b394ba84b084a273a3419031ba90b4903270ba4070a4b3847384a184b084a084b08391438143a043904380434031)) = box27785_6_gram40_run0 := by decide +kernel

private def box27785_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram40_run0.bind (run row27785Orientation.signs 32 0xa25121b0a24042b721b752b6b175b265b08475a352a3a273b5627532b571b27132a0213052b673a4a38452a3b193a273b571b27132a02130a3b8b7a871a4b394))).map Grid.toRows)
private def box27785_6_gram40_run32 : Option (Grid 12) := box27785_6_gram40_run32Rows.map Grid.ofRows
private theorem box27785_6_gram40_run32_eq : (box27785_6_gram40_run0.bind (run row27785Orientation.signs 32 0xa25121b0a24042b721b752b6b175b265b08475a352a3a273b5627532b571b27132a0213052b673a4a38452a3b193a273b571b27132a02130a3b8b7a871a4b394)) = box27785_6_gram40_run32 := by decide +kernel

private theorem box27785_6_gram40_run : box27785_6_gram38_right.bind (run row27785Orientation.signs 64 0xa25121b0a24042b721b752b6b175b265b08475a352a3a273b5627532b571b27132a0213052b673a4a38452a3b193a273b571b27132a02130a3b8b7a871a4b39475a3b193a193a27332a0b490ba40a940a3b8b394ba84b084a273a3419031ba90b4903270ba4070a4b3847384a184b084a084b08391438143a043904380434031) = box27785_6_gram40_run32 :=
  run_from_eq row27785Orientation.signs 32 32 0xa25121b0a24042b721b752b6b175b265b08475a352a3a273b5627532b571b27132a0213052b673a4a38452a3b193a273b571b27132a02130a3b8b7a871a4b39475a3b193a193a27332a0b490ba40a940a3b8b394ba84b084a273a3419031ba90b4903270ba4070a4b3847384a184b084a084b08391438143a043904380434031 box27785_6_gram40_run0_eq (box27785_6_gram40_run32_eq)

def box27785_6_gram40 : Tree 12 := .close 64 0xa25121b0a24042b721b752b6b175b265b08475a352a3a273b5627532b571b27132a0213052b673a4a38452a3b193a273b571b27132a02130a3b8b7a871a4b39475a3b193a193a27332a0b490ba40a940a3b8b394ba84b084a273a3419031ba90b4903270ba4070a4b3847384a184b084a084b08391438143a043904380434031
private theorem box27785_6_gram40_checked : box27785_6_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram40_run (by decide +kernel)

def box27785_6_gram38 : Tree 12 := .split 8 0x75a3a041a28775a4a7847384b184a184 3 4 (115611863942508) box27785_6_gram39 box27785_6_gram40
private theorem box27785_6_gram38_checked : box27785_6_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram38_run box27785_6_gram38_left_eq box27785_6_gram38_right_eq box27785_6_gram39_checked box27785_6_gram40_checked

def box27785_6_gram34 : Tree 12 := .split 5 0xa1939143a04390434031 4 8 (-74646188583336) box27785_6_gram35 box27785_6_gram38
private theorem box27785_6_gram34_checked : box27785_6_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram34_run box27785_6_gram34_left_eq box27785_6_gram34_right_eq box27785_6_gram35_checked box27785_6_gram38_checked

def box27785_6_gram28 : Tree 12 := .split 1 0xa784 3 4 (105561209999712) box27785_6_gram29 box27785_6_gram34
private theorem box27785_6_gram28_checked : box27785_6_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram28_run box27785_6_gram28_left_eq box27785_6_gram28_right_eq box27785_6_gram29_checked box27785_6_gram34_checked

def box27785_6_gram18 : Tree 12 := .split 3 0xb193b3849143 4 8 (-85562604682807) box27785_6_gram19 box27785_6_gram28
private theorem box27785_6_gram18_checked : box27785_6_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram18_run box27785_6_gram18_left_eq box27785_6_gram18_right_eq box27785_6_gram19_checked box27785_6_gram28_checked

def box27785_6_gram12 : Tree 12 := .split 0 0x0 3 4 (85459902114121) box27785_6_gram13 box27785_6_gram18
private theorem box27785_6_gram12_checked : box27785_6_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram12_run box27785_6_gram12_left_eq box27785_6_gram12_right_eq box27785_6_gram13_checked box27785_6_gram18_checked

private def box27785_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_6_gram41_run0 : Option (Grid 12) := box27785_6_gram41_run0Rows.map Grid.ofRows
private theorem box27785_6_gram41_run0_eq : (box27785_6_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_6_gram41_run0 := by decide +kernel

private theorem box27785_6_gram41_run : box27785_6_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_6_gram41_run0 :=
  box27785_6_gram41_run0_eq

def box27785_6_gram41 : Tree 12 := .close 2 0xa487a784
private theorem box27785_6_gram41_checked : box27785_6_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram41_run (by decide +kernel)

def box27785_6_gram11 : Tree 12 := .split 1 0x5431 4 8 (-63729772483864) box27785_6_gram12 box27785_6_gram41
theorem box27785_6_gram11_checked : box27785_6_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram11_run box27785_6_gram11_left_eq box27785_6_gram11_right_eq box27785_6_gram12_checked box27785_6_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
