module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

/-! # Gram checks for row 27785 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram42_left.bind (run row27785Orientation.signs 2 0x54314031))).map Grid.toRows)
private def box27785_13_gram43_run0 : Option (Grid 12) := box27785_13_gram43_run0Rows.map Grid.ofRows
private theorem box27785_13_gram43_run0_eq : (box27785_13_gram42_left.bind (run row27785Orientation.signs 2 0x54314031)) = box27785_13_gram43_run0 := by decide +kernel

private theorem box27785_13_gram43_run : box27785_13_gram42_left.bind (run row27785Orientation.signs 2 0x54314031) = box27785_13_gram43_run0 :=
  box27785_13_gram43_run0_eq

private def box27785_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram43_run0 0 0 4 8 (-78611060725970) false).map Grid.toRows)
private def box27785_13_gram43_left : Option (Grid 12) := box27785_13_gram43_leftRows.map Grid.ofRows
private theorem box27785_13_gram43_left_eq : splitChild? row27785Orientation.signs box27785_13_gram43_run0 0 0 4 8 (-78611060725970) false = box27785_13_gram43_left := by decide +kernel

private def box27785_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram43_run0 0 0 4 8 (-78611060725970) true).map Grid.toRows)
private def box27785_13_gram43_right : Option (Grid 12) := box27785_13_gram43_rightRows.map Grid.ofRows
private theorem box27785_13_gram43_right_eq : splitChild? row27785Orientation.signs box27785_13_gram43_run0 0 0 4 8 (-78611060725970) true = box27785_13_gram43_right := by decide +kernel

private def box27785_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram43_left.bind (run row27785Orientation.signs 7 0xa041a184a187a784b384b1847184))).map Grid.toRows)
private def box27785_13_gram44_run0 : Option (Grid 12) := box27785_13_gram44_run0Rows.map Grid.ofRows
private theorem box27785_13_gram44_run0_eq : (box27785_13_gram43_left.bind (run row27785Orientation.signs 7 0xa041a184a187a784b384b1847184)) = box27785_13_gram44_run0 := by decide +kernel

private theorem box27785_13_gram44_run : box27785_13_gram43_left.bind (run row27785Orientation.signs 7 0xa041a184a187a784b384b1847184) = box27785_13_gram44_run0 :=
  box27785_13_gram44_run0_eq

private def box27785_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram44_run0 0 0 3 4 (97277583275006) false).map Grid.toRows)
private def box27785_13_gram44_left : Option (Grid 12) := box27785_13_gram44_leftRows.map Grid.ofRows
private theorem box27785_13_gram44_left_eq : splitChild? row27785Orientation.signs box27785_13_gram44_run0 0 0 3 4 (97277583275006) false = box27785_13_gram44_left := by decide +kernel

private def box27785_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram44_run0 0 0 3 4 (97277583275006) true).map Grid.toRows)
private def box27785_13_gram44_right : Option (Grid 12) := box27785_13_gram44_rightRows.map Grid.ofRows
private theorem box27785_13_gram44_right_eq : splitChild? row27785Orientation.signs box27785_13_gram44_run0 0 0 3 4 (97277583275006) true = box27785_13_gram44_right := by decide +kernel

private def box27785_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram44_left.bind (run row27785Orientation.signs 32 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b66175b593b193b281827152719541534176212180b39875a454a39843827121808270984061a571a470a4a384a184b193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_13_gram45_run0 : Option (Grid 12) := box27785_13_gram45_run0Rows.map Grid.ofRows
private theorem box27785_13_gram45_run0_eq : (box27785_13_gram44_left.bind (run row27785Orientation.signs 32 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b66175b593b193b281827152719541534176212180b39875a454a39843827121808270984061a571a470a4a384a184b193b08391438143a0439043804354314031)) = box27785_13_gram45_run0 := by decide +kernel

private def box27785_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram45_run0.bind (run row27785Orientation.signs 32 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b6))).map Grid.toRows)
private def box27785_13_gram45_run32 : Option (Grid 12) := box27785_13_gram45_run32Rows.map Grid.ofRows
private theorem box27785_13_gram45_run32_eq : (box27785_13_gram45_run0.bind (run row27785Orientation.signs 32 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b6)) = box27785_13_gram45_run32 := by decide +kernel

private def box27785_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram45_run32.bind (run row27785Orientation.signs 4 0xb572b762b56276b1))).map Grid.toRows)
private def box27785_13_gram45_run64 : Option (Grid 12) := box27785_13_gram45_run64Rows.map Grid.ofRows
private theorem box27785_13_gram45_run64_eq : (box27785_13_gram45_run32.bind (run row27785Orientation.signs 4 0xb572b762b56276b1)) = box27785_13_gram45_run64 := by decide +kernel

private theorem box27785_13_gram45_run : box27785_13_gram44_left.bind (run row27785Orientation.signs 68 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b66175b593b193b281827152719541534176212180b39875a454a39843827121808270984061a571a470a4a384a184b193b08391438143a0439043804354314031) = box27785_13_gram45_run64 :=
  run_from_eq row27785Orientation.signs 32 36 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b66175b593b193b281827152719541534176212180b39875a454a39843827121808270984061a571a470a4a384a184b193b08391438143a0439043804354314031 box27785_13_gram45_run0_eq (run_from_eq row27785Orientation.signs 32 4 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b6 box27785_13_gram45_run32_eq (box27785_13_gram45_run64_eq))

def box27785_13_gram45 : Tree 12 := .close 68 0xb572b762b56276b1b781b281b57182715271b2618261218080b961b775b652b6b1766175b07286b176b182b1b781b281b571b2617621752152b6b1766175b781b2817621752152b66175b593b193b281827152719541534176212180b39875a454a39843827121808270984061a571a470a4a384a184b193b08391438143a0439043804354314031
private theorem box27785_13_gram45_checked : box27785_13_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram45_run (by decide +kernel)

private def box27785_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram44_right.bind (run row27785Orientation.signs 26 0x9541b490ba4064b773a4a384b19354a1b78186719840a34071a4b384a184b084a084b493b193b08391438143a043904380434031))).map Grid.toRows)
private def box27785_13_gram46_run0 : Option (Grid 12) := box27785_13_gram46_run0Rows.map Grid.ofRows
private theorem box27785_13_gram46_run0_eq : (box27785_13_gram44_right.bind (run row27785Orientation.signs 26 0x9541b490ba4064b773a4a384b19354a1b78186719840a34071a4b384a184b084a084b493b193b08391438143a043904380434031)) = box27785_13_gram46_run0 := by decide +kernel

private theorem box27785_13_gram46_run : box27785_13_gram44_right.bind (run row27785Orientation.signs 26 0x9541b490ba4064b773a4a384b19354a1b78186719840a34071a4b384a184b084a084b493b193b08391438143a043904380434031) = box27785_13_gram46_run0 :=
  box27785_13_gram46_run0_eq

private def box27785_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram46_run0 0 0 4 8 (-83703937588334) false).map Grid.toRows)
private def box27785_13_gram46_left : Option (Grid 12) := box27785_13_gram46_leftRows.map Grid.ofRows
private theorem box27785_13_gram46_left_eq : splitChild? row27785Orientation.signs box27785_13_gram46_run0 0 0 4 8 (-83703937588334) false = box27785_13_gram46_left := by decide +kernel

private def box27785_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram46_run0 0 0 4 8 (-83703937588334) true).map Grid.toRows)
private def box27785_13_gram46_right : Option (Grid 12) := box27785_13_gram46_rightRows.map Grid.ofRows
private theorem box27785_13_gram46_right_eq : splitChild? row27785Orientation.signs box27785_13_gram46_run0 0 0 4 8 (-83703937588334) true = box27785_13_gram46_right := by decide +kernel

private def box27785_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram46_left.bind (run row27785Orientation.signs 32 0xb760762060b4b064607276b1b7a864b76485617586b475a3753253413270ba40762085a9b7a852b6648586b460b485a4ba84738495a354a352a3b193b083a27360726481b571b271b490218082703270a940b7a861a575a473a471a470a4ba84a784b384a3847384a184b084a084b0838043))).map Grid.toRows)
private def box27785_13_gram47_run0 : Option (Grid 12) := box27785_13_gram47_run0Rows.map Grid.ofRows
private theorem box27785_13_gram47_run0_eq : (box27785_13_gram46_left.bind (run row27785Orientation.signs 32 0xb760762060b4b064607276b1b7a864b76485617586b475a3753253413270ba40762085a9b7a852b6648586b460b485a4ba84738495a354a352a3b193b083a27360726481b571b271b490218082703270a940b7a861a575a473a471a470a4ba84a784b384a3847384a184b084a084b0838043)) = box27785_13_gram47_run0 := by decide +kernel

private def box27785_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram47_run0.bind (run row27785Orientation.signs 25 0xb760762060b4b064607276b1b7a864b76485617586b475a3753253413270ba40762085a9b7a852b6648586b460b485a4ba84))).map Grid.toRows)
private def box27785_13_gram47_run32 : Option (Grid 12) := box27785_13_gram47_run32Rows.map Grid.ofRows
private theorem box27785_13_gram47_run32_eq : (box27785_13_gram47_run0.bind (run row27785Orientation.signs 25 0xb760762060b4b064607276b1b7a864b76485617586b475a3753253413270ba40762085a9b7a852b6648586b460b485a4ba84)) = box27785_13_gram47_run32 := by decide +kernel

private theorem box27785_13_gram47_run : box27785_13_gram46_left.bind (run row27785Orientation.signs 57 0xb760762060b4b064607276b1b7a864b76485617586b475a3753253413270ba40762085a9b7a852b6648586b460b485a4ba84738495a354a352a3b193b083a27360726481b571b271b490218082703270a940b7a861a575a473a471a470a4ba84a784b384a3847384a184b084a084b0838043) = box27785_13_gram47_run32 :=
  run_from_eq row27785Orientation.signs 32 25 0xb760762060b4b064607276b1b7a864b76485617586b475a3753253413270ba40762085a9b7a852b6648586b460b485a4ba84738495a354a352a3b193b083a27360726481b571b271b490218082703270a940b7a861a575a473a471a470a4ba84a784b384a3847384a184b084a084b0838043 box27785_13_gram47_run0_eq (box27785_13_gram47_run32_eq)

def box27785_13_gram47 : Tree 12 := .close 57 0xb760762060b4b064607276b1b7a864b76485617586b475a3753253413270ba40762085a9b7a852b6648586b460b485a4ba84738495a354a352a3b193b083a27360726481b571b271b490218082703270a940b7a861a575a473a471a470a4ba84a784b384a3847384a184b084a084b0838043
private theorem box27785_13_gram47_checked : box27785_13_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram47_run (by decide +kernel)

private def box27785_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram46_right.bind (run row27785Orientation.signs 32 0x21a5a27332a052b6a253b562b571b27175212180b7a852b6ba8475a352a3b193a273b571b2718271b490218082703270b7a8b39875a471a470a4ba84a784a3847384a184b084a084819398438043))).map Grid.toRows)
private def box27785_13_gram48_run0 : Option (Grid 12) := box27785_13_gram48_run0Rows.map Grid.ofRows
private theorem box27785_13_gram48_run0_eq : (box27785_13_gram46_right.bind (run row27785Orientation.signs 32 0x21a5a27332a052b6a253b562b571b27175212180b7a852b6ba8475a352a3b193a273b571b2718271b490218082703270b7a8b39875a471a470a4ba84a784a3847384a184b084a084819398438043)) = box27785_13_gram48_run0 := by decide +kernel

private def box27785_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram48_run0.bind (run row27785Orientation.signs 7 0x21a5a27332a052b6a253b562b571))).map Grid.toRows)
private def box27785_13_gram48_run32 : Option (Grid 12) := box27785_13_gram48_run32Rows.map Grid.ofRows
private theorem box27785_13_gram48_run32_eq : (box27785_13_gram48_run0.bind (run row27785Orientation.signs 7 0x21a5a27332a052b6a253b562b571)) = box27785_13_gram48_run32 := by decide +kernel

private theorem box27785_13_gram48_run : box27785_13_gram46_right.bind (run row27785Orientation.signs 39 0x21a5a27332a052b6a253b562b571b27175212180b7a852b6ba8475a352a3b193a273b571b2718271b490218082703270b7a8b39875a471a470a4ba84a784a3847384a184b084a084819398438043) = box27785_13_gram48_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x21a5a27332a052b6a253b562b571b27175212180b7a852b6ba8475a352a3b193a273b571b2718271b490218082703270b7a8b39875a471a470a4ba84a784a3847384a184b084a084819398438043 box27785_13_gram48_run0_eq (box27785_13_gram48_run32_eq)

def box27785_13_gram48 : Tree 12 := .close 39 0x21a5a27332a052b6a253b562b571b27175212180b7a852b6ba8475a352a3b193a273b571b2718271b490218082703270b7a8b39875a471a470a4ba84a784a3847384a184b084a084819398438043
private theorem box27785_13_gram48_checked : box27785_13_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram48_run (by decide +kernel)

def box27785_13_gram46 : Tree 12 := .split 26 0x9541b490ba4064b773a4a384b19354a1b78186719840a34071a4b384a184b084a084b493b193b08391438143a043904380434031 4 8 (-83703937588334) box27785_13_gram47 box27785_13_gram48
private theorem box27785_13_gram46_checked : box27785_13_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram46_run box27785_13_gram46_left_eq box27785_13_gram46_right_eq box27785_13_gram47_checked box27785_13_gram48_checked

def box27785_13_gram44 : Tree 12 := .split 7 0xa041a184a187a784b384b1847184 3 4 (97277583275006) box27785_13_gram45 box27785_13_gram46
private theorem box27785_13_gram44_checked : box27785_13_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram44_run box27785_13_gram44_left_eq box27785_13_gram44_right_eq box27785_13_gram45_checked box27785_13_gram46_checked

private def box27785_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram43_right.bind (run row27785Orientation.signs 21 0x8271218082712180827075a471a470a4a184a08454a39840a187a08773a4a784a384b184708481438043))).map Grid.toRows)
private def box27785_13_gram49_run0 : Option (Grid 12) := box27785_13_gram49_run0Rows.map Grid.ofRows
private theorem box27785_13_gram49_run0_eq : (box27785_13_gram43_right.bind (run row27785Orientation.signs 21 0x8271218082712180827075a471a470a4a184a08454a39840a187a08773a4a784a384b184708481438043)) = box27785_13_gram49_run0 := by decide +kernel

private theorem box27785_13_gram49_run : box27785_13_gram43_right.bind (run row27785Orientation.signs 21 0x8271218082712180827075a471a470a4a184a08454a39840a187a08773a4a784a384b184708481438043) = box27785_13_gram49_run0 :=
  box27785_13_gram49_run0_eq

private def box27785_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram49_run0 0 0 3 4 (97277583275006) false).map Grid.toRows)
private def box27785_13_gram49_left : Option (Grid 12) := box27785_13_gram49_leftRows.map Grid.ofRows
private theorem box27785_13_gram49_left_eq : splitChild? row27785Orientation.signs box27785_13_gram49_run0 0 0 3 4 (97277583275006) false = box27785_13_gram49_left := by decide +kernel

private def box27785_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram49_run0 0 0 3 4 (97277583275006) true).map Grid.toRows)
private def box27785_13_gram49_right : Option (Grid 12) := box27785_13_gram49_rightRows.map Grid.ofRows
private theorem box27785_13_gram49_right_eq : splitChild? row27785Orientation.signs box27785_13_gram49_run0 0 0 3 4 (97277583275006) true = box27785_13_gram49_right := by decide +kernel

private def box27785_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram49_left.bind (run row27785Orientation.signs 28 0x752152b621b6617575a454a3b593b193b28182719541534176212180b398b19861a571a4a384a18454a3b193819398439143804354314031))).map Grid.toRows)
private def box27785_13_gram50_run0 : Option (Grid 12) := box27785_13_gram50_run0Rows.map Grid.ofRows
private theorem box27785_13_gram50_run0_eq : (box27785_13_gram49_left.bind (run row27785Orientation.signs 28 0x752152b621b6617575a454a3b593b193b28182719541534176212180b398b19861a571a4a384a18454a3b193819398439143804354314031)) = box27785_13_gram50_run0 := by decide +kernel

private theorem box27785_13_gram50_run : box27785_13_gram49_left.bind (run row27785Orientation.signs 28 0x752152b621b6617575a454a3b593b193b28182719541534176212180b398b19861a571a4a384a18454a3b193819398439143804354314031) = box27785_13_gram50_run0 :=
  box27785_13_gram50_run0_eq

def box27785_13_gram50 : Tree 12 := .close 28 0x752152b621b6617575a454a3b593b193b28182719541534176212180b398b19861a571a4a384a18454a3b193819398439143804354314031
private theorem box27785_13_gram50_checked : box27785_13_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram50_run (by decide +kernel)

private def box27785_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram49_right.bind (run row27785Orientation.signs 32 0xa152a251a28752b652a3b562b281b5718271534175212180a28752b6b27675a354a352a3b193a273b781b281b5718271762121803270b398b19861a571a470a4b384a3847384a184b193819398439143a043804353414031))).map Grid.toRows)
private def box27785_13_gram51_run0 : Option (Grid 12) := box27785_13_gram51_run0Rows.map Grid.ofRows
private theorem box27785_13_gram51_run0_eq : (box27785_13_gram49_right.bind (run row27785Orientation.signs 32 0xa152a251a28752b652a3b562b281b5718271534175212180a28752b6b27675a354a352a3b193a273b781b281b5718271762121803270b398b19861a571a470a4b384a3847384a184b193819398439143a043804353414031)) = box27785_13_gram51_run0 := by decide +kernel

private def box27785_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram51_run0.bind (run row27785Orientation.signs 12 0xa152a251a28752b652a3b562b281b5718271534175212180))).map Grid.toRows)
private def box27785_13_gram51_run32 : Option (Grid 12) := box27785_13_gram51_run32Rows.map Grid.ofRows
private theorem box27785_13_gram51_run32_eq : (box27785_13_gram51_run0.bind (run row27785Orientation.signs 12 0xa152a251a28752b652a3b562b281b5718271534175212180)) = box27785_13_gram51_run32 := by decide +kernel

private theorem box27785_13_gram51_run : box27785_13_gram49_right.bind (run row27785Orientation.signs 44 0xa152a251a28752b652a3b562b281b5718271534175212180a28752b6b27675a354a352a3b193a273b781b281b5718271762121803270b398b19861a571a470a4b384a3847384a184b193819398439143a043804353414031) = box27785_13_gram51_run32 :=
  run_from_eq row27785Orientation.signs 32 12 0xa152a251a28752b652a3b562b281b5718271534175212180a28752b6b27675a354a352a3b193a273b781b281b5718271762121803270b398b19861a571a470a4b384a3847384a184b193819398439143a043804353414031 box27785_13_gram51_run0_eq (box27785_13_gram51_run32_eq)

def box27785_13_gram51 : Tree 12 := .close 44 0xa152a251a28752b652a3b562b281b5718271534175212180a28752b6b27675a354a352a3b193a273b781b281b5718271762121803270b398b19861a571a470a4b384a3847384a184b193819398439143a043804353414031
private theorem box27785_13_gram51_checked : box27785_13_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram51_run (by decide +kernel)

def box27785_13_gram49 : Tree 12 := .split 21 0x8271218082712180827075a471a470a4a184a08454a39840a187a08773a4a784a384b184708481438043 3 4 (97277583275006) box27785_13_gram50 box27785_13_gram51
private theorem box27785_13_gram49_checked : box27785_13_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram49_run box27785_13_gram49_left_eq box27785_13_gram49_right_eq box27785_13_gram50_checked box27785_13_gram51_checked

def box27785_13_gram43 : Tree 12 := .split 2 0x54314031 4 8 (-78611060725970) box27785_13_gram44 box27785_13_gram49
theorem box27785_13_gram43_checked : box27785_13_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram43_run box27785_13_gram43_left_eq box27785_13_gram43_right_eq box27785_13_gram44_checked box27785_13_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
