module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram758_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351))).map Grid.toRows)
private def box27686_5_gram802_run0 : Option (Grid 12) := box27686_5_gram802_run0Rows.map Grid.ofRows
private theorem box27686_5_gram802_run0_eq : (box27686_5_gram758_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351)) = box27686_5_gram802_run0 := by decide +kernel

private theorem box27686_5_gram802_run : box27686_5_gram758_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351) = box27686_5_gram802_run0 :=
  box27686_5_gram802_run0_eq

private def box27686_5_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram802_run0 0 0 3 7 (83995899554822) false).map Grid.toRows)
private def box27686_5_gram802_left : Option (Grid 12) := box27686_5_gram802_leftRows.map Grid.ofRows
private theorem box27686_5_gram802_left_eq : splitChild? row27686Orientation.signs box27686_5_gram802_run0 0 0 3 7 (83995899554822) false = box27686_5_gram802_left := by decide +kernel

private def box27686_5_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram802_run0 0 0 3 7 (83995899554822) true).map Grid.toRows)
private def box27686_5_gram802_right : Option (Grid 12) := box27686_5_gram802_rightRows.map Grid.ofRows
private theorem box27686_5_gram802_right_eq : splitChild? row27686Orientation.signs box27686_5_gram802_run0 0 0 3 7 (83995899554822) true = box27686_5_gram802_right := by decide +kernel

private def box27686_5_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram802_left.bind (run row27686Orientation.signs 3 0x9541543143a7))).map Grid.toRows)
private def box27686_5_gram803_run0 : Option (Grid 12) := box27686_5_gram803_run0Rows.map Grid.ofRows
private theorem box27686_5_gram803_run0_eq : (box27686_5_gram802_left.bind (run row27686Orientation.signs 3 0x9541543143a7)) = box27686_5_gram803_run0 := by decide +kernel

private theorem box27686_5_gram803_run : box27686_5_gram802_left.bind (run row27686Orientation.signs 3 0x9541543143a7) = box27686_5_gram803_run0 :=
  box27686_5_gram803_run0_eq

private def box27686_5_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram803_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram803_left : Option (Grid 12) := box27686_5_gram803_leftRows.map Grid.ofRows
private theorem box27686_5_gram803_left_eq : splitChild? row27686Orientation.signs box27686_5_gram803_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram803_left := by decide +kernel

private def box27686_5_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram803_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram803_right : Option (Grid 12) := box27686_5_gram803_rightRows.map Grid.ofRows
private theorem box27686_5_gram803_right_eq : splitChild? row27686Orientation.signs box27686_5_gram803_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram803_right := by decide +kernel

private def box27686_5_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram803_left.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531))).map Grid.toRows)
private def box27686_5_gram804_run0 : Option (Grid 12) := box27686_5_gram804_run0Rows.map Grid.ofRows
private theorem box27686_5_gram804_run0_eq : (box27686_5_gram803_left.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531)) = box27686_5_gram804_run0 := by decide +kernel

private theorem box27686_5_gram804_run : box27686_5_gram803_left.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531) = box27686_5_gram804_run0 :=
  box27686_5_gram804_run0_eq

def box27686_5_gram804 : Tree 12 := .close 5 0x753171a5a17575a37531
private theorem box27686_5_gram804_checked : box27686_5_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram804_run (by decide +kernel)

private theorem box27686_5_gram805_run : box27686_5_gram803_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram803_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram803_right

private def box27686_5_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram803_right 0 0 1 10 (181212232408448) false).map Grid.toRows)
private def box27686_5_gram805_left : Option (Grid 12) := box27686_5_gram805_leftRows.map Grid.ofRows
private theorem box27686_5_gram805_left_eq : splitChild? row27686Orientation.signs box27686_5_gram803_right 0 0 1 10 (181212232408448) false = box27686_5_gram805_left := by decide +kernel

private def box27686_5_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram803_right 0 0 1 10 (181212232408448) true).map Grid.toRows)
private def box27686_5_gram805_right : Option (Grid 12) := box27686_5_gram805_rightRows.map Grid.ofRows
private theorem box27686_5_gram805_right_eq : splitChild? row27686Orientation.signs box27686_5_gram803_right 0 0 1 10 (181212232408448) true = box27686_5_gram805_right := by decide +kernel

private def box27686_5_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram805_left.bind (run row27686Orientation.signs 16 0xa27332a0a2739540a351a05150735471537170515431403143a761a575a1a471))).map Grid.toRows)
private def box27686_5_gram806_run0 : Option (Grid 12) := box27686_5_gram806_run0Rows.map Grid.ofRows
private theorem box27686_5_gram806_run0_eq : (box27686_5_gram805_left.bind (run row27686Orientation.signs 16 0xa27332a0a2739540a351a05150735471537170515431403143a761a575a1a471)) = box27686_5_gram806_run0 := by decide +kernel

private theorem box27686_5_gram806_run : box27686_5_gram805_left.bind (run row27686Orientation.signs 16 0xa27332a0a2739540a351a05150735471537170515431403143a761a575a1a471) = box27686_5_gram806_run0 :=
  box27686_5_gram806_run0_eq

private def box27686_5_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram806_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram806_left : Option (Grid 12) := box27686_5_gram806_leftRows.map Grid.ofRows
private theorem box27686_5_gram806_left_eq : splitChild? row27686Orientation.signs box27686_5_gram806_run0 0 0 3 7 (71905870424373) false = box27686_5_gram806_left := by decide +kernel

private def box27686_5_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram806_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram806_right : Option (Grid 12) := box27686_5_gram806_rightRows.map Grid.ofRows
private theorem box27686_5_gram806_right_eq : splitChild? row27686Orientation.signs box27686_5_gram806_run0 0 0 3 7 (71905870424373) true = box27686_5_gram806_right := by decide +kernel

private def box27686_5_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram806_left.bind (run row27686Orientation.signs 6 0xa273a341327043a797537031))).map Grid.toRows)
private def box27686_5_gram807_run0 : Option (Grid 12) := box27686_5_gram807_run0Rows.map Grid.ofRows
private theorem box27686_5_gram807_run0_eq : (box27686_5_gram806_left.bind (run row27686Orientation.signs 6 0xa273a341327043a797537031)) = box27686_5_gram807_run0 := by decide +kernel

private theorem box27686_5_gram807_run : box27686_5_gram806_left.bind (run row27686Orientation.signs 6 0xa273a341327043a797537031) = box27686_5_gram807_run0 :=
  box27686_5_gram807_run0_eq

private def box27686_5_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram807_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram807_left : Option (Grid 12) := box27686_5_gram807_leftRows.map Grid.ofRows
private theorem box27686_5_gram807_left_eq : splitChild? row27686Orientation.signs box27686_5_gram807_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram807_left := by decide +kernel

private def box27686_5_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram807_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram807_right : Option (Grid 12) := box27686_5_gram807_rightRows.map Grid.ofRows
private theorem box27686_5_gram807_right_eq : splitChild? row27686Orientation.signs box27686_5_gram807_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram807_right := by decide +kernel

private def box27686_5_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram807_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617575a396715371862176219540213061a5819398739573827376a254315031a62132a0213061a5a67575a38793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a3a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram808_run0 : Option (Grid 12) := box27686_5_gram808_run0Rows.map Grid.ofRows
private theorem box27686_5_gram808_run0_eq : (box27686_5_gram807_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617575a396715371862176219540213061a5819398739573827376a254315031a62132a0213061a5a67575a38793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a3a471a371537143717031)) = box27686_5_gram808_run0 := by decide +kernel

private def box27686_5_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram808_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b69675617575a396715371862176219540213061a5819398739573827376a254315031a62132a0213061a5a67575a3))).map Grid.toRows)
private def box27686_5_gram808_run32 : Option (Grid 12) := box27686_5_gram808_run32Rows.map Grid.ofRows
private theorem box27686_5_gram808_run32_eq : (box27686_5_gram808_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b69675617575a396715371862176219540213061a5819398739573827376a254315031a62132a0213061a5a67575a3)) = box27686_5_gram808_run32 := by decide +kernel

private theorem box27686_5_gram808_run : box27686_5_gram807_left.bind (run row27686Orientation.signs 59 0x862186b996b898b69675617575a396715371862176219540213061a5819398739573827376a254315031a62132a0213061a5a67575a38793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a3a471a371537143717031) = box27686_5_gram808_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x862186b996b898b69675617575a396715371862176219540213061a5819398739573827376a254315031a62132a0213061a5a67575a38793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a3a471a371537143717031 box27686_5_gram808_run0_eq (box27686_5_gram808_run32_eq)

def box27686_5_gram808 : Tree 12 := .close 59 0x862186b996b898b69675617575a396715371862176219540213061a5819398739573827376a254315031a62132a0213061a5a67575a38793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a3a471a371537143717031
private theorem box27686_5_gram808_checked : box27686_5_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram808_run (by decide +kernel)

private def box27686_5_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram807_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a2738273807376a2a37282a1a62132a0a9402130321032a721a761a5a67587a375a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0))).map Grid.toRows)
private def box27686_5_gram809_run0 : Option (Grid 12) := box27686_5_gram809_run0Rows.map Grid.ofRows
private theorem box27686_5_gram809_run0_eq : (box27686_5_gram807_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a2738273807376a2a37282a1a62132a0a9402130321032a721a761a5a67587a375a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0)) = box27686_5_gram809_run0 := by decide +kernel

private def box27686_5_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram809_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a27382738073))).map Grid.toRows)
private def box27686_5_gram809_run32 : Option (Grid 12) := box27686_5_gram809_run32Rows.map Grid.ofRows
private theorem box27686_5_gram809_run32_eq : (box27686_5_gram809_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a27382738073)) = box27686_5_gram809_run32 := by decide +kernel

private def box27686_5_gram809_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram809_run32.bind (run row27686Orientation.signs 6 0xa283a2738273a382a3728261))).map Grid.toRows)
private def box27686_5_gram809_run64 : Option (Grid 12) := box27686_5_gram809_run64Rows.map Grid.ofRows
private theorem box27686_5_gram809_run64_eq : (box27686_5_gram809_run32.bind (run row27686Orientation.signs 6 0xa283a2738273a382a3728261)) = box27686_5_gram809_run64 := by decide +kernel

private theorem box27686_5_gram809_run : box27686_5_gram807_right.bind (run row27686Orientation.signs 70 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a2738273807376a2a37282a1a62132a0a9402130321032a721a761a5a67587a375a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0) = box27686_5_gram809_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a2738273807376a2a37282a1a62132a0a9402130321032a721a761a5a67587a375a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0 box27686_5_gram809_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a27382738073 box27686_5_gram809_run32_eq (box27686_5_gram809_run64_eq))

def box27686_5_gram809 : Tree 12 := .close 70 0xa283a2738273a382a37282612130321086b921a798b69675617587a375a3a2738273a372967195715371862176219840974091402130321084a721a761a5a67587a375a390a3a2738273807376a2a37282a1a62132a0a9402130321032a721a761a5a67587a375a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0
private theorem box27686_5_gram809_checked : box27686_5_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram809_run (by decide +kernel)

def box27686_5_gram807 : Tree 12 := .split 6 0xa273a341327043a797537031 1 7 (-75229885023375) box27686_5_gram808 box27686_5_gram809
private theorem box27686_5_gram807_checked : box27686_5_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram807_run box27686_5_gram807_left_eq box27686_5_gram807_right_eq box27686_5_gram808_checked box27686_5_gram809_checked

private def box27686_5_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram806_right.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031a621213043a732a761a575a3a2735371a451a35154314231a62132a0213075a3a273537132a043a732a775a3a273a35132a032a7a273807397535371703132a0))).map Grid.toRows)
private def box27686_5_gram810_run0 : Option (Grid 12) := box27686_5_gram810_run0Rows.map Grid.ofRows
private theorem box27686_5_gram810_run0_eq : (box27686_5_gram806_right.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031a621213043a732a761a575a3a2735371a451a35154314231a62132a0213075a3a273537132a043a732a775a3a273a35132a032a7a273807397535371703132a0)) = box27686_5_gram810_run0 := by decide +kernel

private def box27686_5_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram810_run0.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031))).map Grid.toRows)
private def box27686_5_gram810_run32 : Option (Grid 12) := box27686_5_gram810_run32Rows.map Grid.ofRows
private theorem box27686_5_gram810_run32_eq : (box27686_5_gram810_run0.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031)) = box27686_5_gram810_run32 := by decide +kernel

private def box27686_5_gram810_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram810_run32.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740))).map Grid.toRows)
private def box27686_5_gram810_run64 : Option (Grid 12) := box27686_5_gram810_run64Rows.map Grid.ofRows
private theorem box27686_5_gram810_run64_eq : (box27686_5_gram810_run32.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740)) = box27686_5_gram810_run64 := by decide +kernel

private def box27686_5_gram810_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram810_run64.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b69176))).map Grid.toRows)
private def box27686_5_gram810_run96 : Option (Grid 12) := box27686_5_gram810_run96Rows.map Grid.ofRows
private theorem box27686_5_gram810_run96_eq : (box27686_5_gram810_run64.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b69176)) = box27686_5_gram810_run96 := by decide +kernel

private def box27686_5_gram810_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram810_run96.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a0))).map Grid.toRows)
private def box27686_5_gram810_run128 : Option (Grid 12) := box27686_5_gram810_run128Rows.map Grid.ofRows
private theorem box27686_5_gram810_run128_eq : (box27686_5_gram810_run96.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a0)) = box27686_5_gram810_run128 := by decide +kernel

private def box27686_5_gram810_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram810_run128.bind (run row27686Orientation.signs 5 0x86b932a798b6917661a5))).map Grid.toRows)
private def box27686_5_gram810_run160 : Option (Grid 12) := box27686_5_gram810_run160Rows.map Grid.ofRows
private theorem box27686_5_gram810_run160_eq : (box27686_5_gram810_run128.bind (run row27686Orientation.signs 5 0x86b932a798b6917661a5)) = box27686_5_gram810_run160 := by decide +kernel

private theorem box27686_5_gram810_run : box27686_5_gram806_right.bind (run row27686Orientation.signs 165 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031a621213043a732a761a575a3a2735371a451a35154314231a62132a0213075a3a273537132a043a732a775a3a273a35132a032a7a273807397535371703132a0) = box27686_5_gram810_run160 :=
  run_from_eq row27686Orientation.signs 32 133 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031a621213043a732a761a575a3a2735371a451a35154314231a62132a0213075a3a273537132a043a732a775a3a273a35132a032a7a273807397535371703132a0 box27686_5_gram810_run0_eq (run_from_eq row27686Orientation.signs 32 101 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031 box27686_5_gram810_run32_eq (run_from_eq row27686Orientation.signs 32 69 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740 box27686_5_gram810_run64_eq (run_from_eq row27686Orientation.signs 32 37 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b69176 box27686_5_gram810_run96_eq (run_from_eq row27686Orientation.signs 32 5 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a0 box27686_5_gram810_run128_eq (box27686_5_gram810_run160_eq)))))

private def box27686_5_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram810_run160 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram810_left : Option (Grid 12) := box27686_5_gram810_leftRows.map Grid.ofRows
private theorem box27686_5_gram810_left_eq : splitChild? row27686Orientation.signs box27686_5_gram810_run160 0 0 1 7 (-75229885023375) false = box27686_5_gram810_left := by decide +kernel

private def box27686_5_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram810_run160 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram810_right : Option (Grid 12) := box27686_5_gram810_rightRows.map Grid.ofRows
private theorem box27686_5_gram810_right_eq : splitChild? row27686Orientation.signs box27686_5_gram810_run160 0 0 1 7 (-75229885023375) true = box27686_5_gram810_right := by decide +kernel

private def box27686_5_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram810_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_5_gram811_run0 : Option (Grid 12) := box27686_5_gram811_run0Rows.map Grid.ofRows
private theorem box27686_5_gram811_run0_eq : (box27686_5_gram810_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_5_gram811_run0 := by decide +kernel

private theorem box27686_5_gram811_run : box27686_5_gram810_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_5_gram811_run0 :=
  box27686_5_gram811_run0_eq

def box27686_5_gram811 : Tree 12 := .close 2 0x71a57531
private theorem box27686_5_gram811_checked : box27686_5_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram811_run (by decide +kernel)

private def box27686_5_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram810_right.bind (run row27686Orientation.signs 32 0x7196917696a561a5a1656194a97491749764916497a36493a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130))).map Grid.toRows)
private def box27686_5_gram812_run0 : Option (Grid 12) := box27686_5_gram812_run0Rows.map Grid.ofRows
private theorem box27686_5_gram812_run0_eq : (box27686_5_gram810_right.bind (run row27686Orientation.signs 32 0x7196917696a561a5a1656194a97491749764916497a36493a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130)) = box27686_5_gram812_run0 := by decide +kernel

private def box27686_5_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram812_run0.bind (run row27686Orientation.signs 30 0x7196917696a561a5a1656194a97491749764916497a36493a983a6739543a472a3729671647154715371a6519741543142317621a3216321a9409840))).map Grid.toRows)
private def box27686_5_gram812_run32 : Option (Grid 12) := box27686_5_gram812_run32Rows.map Grid.ofRows
private theorem box27686_5_gram812_run32_eq : (box27686_5_gram812_run0.bind (run row27686Orientation.signs 30 0x7196917696a561a5a1656194a97491749764916497a36493a983a6739543a472a3729671647154715371a6519741543142317621a3216321a9409840)) = box27686_5_gram812_run32 := by decide +kernel

private theorem box27686_5_gram812_run : box27686_5_gram810_right.bind (run row27686Orientation.signs 62 0x7196917696a561a5a1656194a97491749764916497a36493a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130) = box27686_5_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x7196917696a561a5a1656194a97491749764916497a36493a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130 box27686_5_gram812_run0_eq (box27686_5_gram812_run32_eq)

def box27686_5_gram812 : Tree 12 := .close 62 0x7196917696a561a5a1656194a97491749764916497a36493a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130
private theorem box27686_5_gram812_checked : box27686_5_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram810_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram812_run (by decide +kernel)

def box27686_5_gram810 : Tree 12 := .split 165 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a098409740213086b984a732a798b6917661a587a3a2738273914396715371a651a35170514031a6218621762132a098409740213086b984a743a732a798b6917661a587a375a3a273827396715371a651a451a35170515431a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213084a732a7917661a587a375a3a2738273967153718261a651a351a621762132a09740213032a761a575a3a273827391435371a651a351a62132a0213032a7617587a375a3a2735371a3517051762132a061a575a3a27376a264725371a35150314031a621213043a732a761a575a3a2735371a451a35154314231a62132a0213075a3a273537132a043a732a775a3a273a35132a032a7a273807397535371703132a0 1 7 (-75229885023375) box27686_5_gram811 box27686_5_gram812
private theorem box27686_5_gram810_checked : box27686_5_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram810_run box27686_5_gram810_left_eq box27686_5_gram810_right_eq box27686_5_gram811_checked box27686_5_gram812_checked

def box27686_5_gram806 : Tree 12 := .split 16 0xa27332a0a2739540a351a05150735471537170515431403143a761a575a1a471 3 7 (71905870424373) box27686_5_gram807 box27686_5_gram810
private theorem box27686_5_gram806_checked : box27686_5_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram805_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram806_run box27686_5_gram806_left_eq box27686_5_gram806_right_eq box27686_5_gram807_checked box27686_5_gram810_checked

private def box27686_5_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram805_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_5_gram813_run0 : Option (Grid 12) := box27686_5_gram813_run0Rows.map Grid.ofRows
private theorem box27686_5_gram813_run0_eq : (box27686_5_gram805_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_5_gram813_run0 := by decide +kernel

private theorem box27686_5_gram813_run : box27686_5_gram805_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_5_gram813_run0 :=
  box27686_5_gram813_run0_eq

def box27686_5_gram813 : Tree 12 := .close 1 0xa031
private theorem box27686_5_gram813_checked : box27686_5_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram805_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram813_run (by decide +kernel)

def box27686_5_gram805 : Tree 12 := .split 0 0x0 1 10 (181212232408448) box27686_5_gram806 box27686_5_gram813
private theorem box27686_5_gram805_checked : box27686_5_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram803_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram805_run box27686_5_gram805_left_eq box27686_5_gram805_right_eq box27686_5_gram806_checked box27686_5_gram813_checked

def box27686_5_gram803 : Tree 12 := .split 3 0x9541543143a7 1 7 (-87017731008460) box27686_5_gram804 box27686_5_gram805
private theorem box27686_5_gram803_checked : box27686_5_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram802_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram803_run box27686_5_gram803_left_eq box27686_5_gram803_right_eq box27686_5_gram804_checked box27686_5_gram805_checked

private def box27686_5_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram802_right.bind (run row27686Orientation.signs 14 0x41a771a5a475a17575a354715371a4517531543143a771a575a37531))).map Grid.toRows)
private def box27686_5_gram814_run0 : Option (Grid 12) := box27686_5_gram814_run0Rows.map Grid.ofRows
private theorem box27686_5_gram814_run0_eq : (box27686_5_gram802_right.bind (run row27686Orientation.signs 14 0x41a771a5a475a17575a354715371a4517531543143a771a575a37531)) = box27686_5_gram814_run0 := by decide +kernel

private theorem box27686_5_gram814_run : box27686_5_gram802_right.bind (run row27686Orientation.signs 14 0x41a771a5a475a17575a354715371a4517531543143a771a575a37531) = box27686_5_gram814_run0 :=
  box27686_5_gram814_run0_eq

def box27686_5_gram814 : Tree 12 := .close 14 0x41a771a5a475a17575a354715371a4517531543143a771a575a37531
private theorem box27686_5_gram814_checked : box27686_5_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram802_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram814_run (by decide +kernel)

def box27686_5_gram802 : Tree 12 := .split 4 0x75a154a1a451a351 3 7 (83995899554822) box27686_5_gram803 box27686_5_gram814
theorem box27686_5_gram802_checked : box27686_5_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram758_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram802_run box27686_5_gram802_left_eq box27686_5_gram802_right_eq box27686_5_gram803_checked box27686_5_gram814_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
