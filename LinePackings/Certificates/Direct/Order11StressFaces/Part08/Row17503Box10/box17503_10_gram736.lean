module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram702_right.bind (run row17503Orientation.signs 7 0x90a1a941903191a891a451a4a081))).map Grid.toRows)
private def box17503_10_gram736_run0 : Option (Grid 11) := box17503_10_gram736_run0Rows.map Grid.ofRows
private theorem box17503_10_gram736_run0_eq : (box17503_10_gram702_right.bind (run row17503Orientation.signs 7 0x90a1a941903191a891a451a4a081)) = box17503_10_gram736_run0 := by decide +kernel

private theorem box17503_10_gram736_run : box17503_10_gram702_right.bind (run row17503Orientation.signs 7 0x90a1a941903191a891a451a4a081) = box17503_10_gram736_run0 :=
  box17503_10_gram736_run0_eq

private def box17503_10_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram736_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram736_left : Option (Grid 11) := box17503_10_gram736_leftRows.map Grid.ofRows
private theorem box17503_10_gram736_left_eq : splitChild? row17503Orientation.signs box17503_10_gram736_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram736_left := by decide +kernel

private def box17503_10_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram736_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram736_right : Option (Grid 11) := box17503_10_gram736_rightRows.map Grid.ofRows
private theorem box17503_10_gram736_right_eq : splitChild? row17503Orientation.signs box17503_10_gram736_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram736_right := by decide +kernel

private def box17503_10_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram736_left.bind (run row17503Orientation.signs 8 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941803164a981a953a891a851a8a385a981))).map Grid.toRows)
private def box17503_10_gram737_run0 : Option (Grid 11) := box17503_10_gram737_run0Rows.map Grid.ofRows
private theorem box17503_10_gram737_run0_eq : (box17503_10_gram736_left.bind (run row17503Orientation.signs 8 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941803164a981a953a891a851a8a385a981)) = box17503_10_gram737_run0 := by decide +kernel

private def box17503_10_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram737_run0.bind (run row17503Orientation.signs 8 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941))).map Grid.toRows)
private def box17503_10_gram737_run8 : Option (Grid 11) := box17503_10_gram737_run8Rows.map Grid.ofRows
private theorem box17503_10_gram737_run8_eq : (box17503_10_gram737_run0.bind (run row17503Orientation.signs 8 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941)) = box17503_10_gram737_run8 := by decide +kernel

private def box17503_10_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram737_run8.bind (run row17503Orientation.signs 8 0xa052a2717261218081a961a9a098a1946194508454a3718387a1))).map Grid.toRows)
private def box17503_10_gram737_run16 : Option (Grid 11) := box17503_10_gram737_run16Rows.map Grid.ofRows
private theorem box17503_10_gram737_run16_eq : (box17503_10_gram737_run8.bind (run row17503Orientation.signs 8 0xa052a2717261218081a961a9a098a1946194508454a3718387a1)) = box17503_10_gram737_run16 := by decide +kernel

private def box17503_10_gram737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram737_run16.bind (run row17503Orientation.signs 5 0xa052a2717261218081a9))).map Grid.toRows)
private def box17503_10_gram737_run24 : Option (Grid 11) := box17503_10_gram737_run24Rows.map Grid.ofRows
private theorem box17503_10_gram737_run24_eq : (box17503_10_gram737_run16.bind (run row17503Orientation.signs 5 0xa052a2717261218081a9)) = box17503_10_gram737_run24 := by decide +kernel

private theorem box17503_10_gram737_run : box17503_10_gram736_left.bind (run row17503Orientation.signs 29 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941803164a981a953a891a851a8a385a981) = box17503_10_gram737_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941803164a981a953a891a851a8a385a981 box17503_10_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941 box17503_10_gram737_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa052a2717261218081a961a9a098a1946194508454a3718387a1 box17503_10_gram737_run16_eq (box17503_10_gram737_run24_eq)))

def box17503_10_gram737 : Tree 11 := .close 29 0xa052a2717261218081a961a9a098a1946194508454a3718387a154a18491a3914391938190814081a941803164a981a953a891a851a8a385a981
private theorem box17503_10_gram737_checked : box17503_10_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram736_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram737_run (by decide +kernel)

private def box17503_10_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram736_right.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_10_gram738_run0 : Option (Grid 11) := box17503_10_gram738_run0Rows.map Grid.ofRows
private theorem box17503_10_gram738_run0_eq : (box17503_10_gram736_right.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_10_gram738_run0 := by decide +kernel

private theorem box17503_10_gram738_run : box17503_10_gram736_right.bind (run row17503Orientation.signs 1 0x92a1) = box17503_10_gram738_run0 :=
  box17503_10_gram738_run0_eq

private def box17503_10_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram738_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram738_left : Option (Grid 11) := box17503_10_gram738_leftRows.map Grid.ofRows
private theorem box17503_10_gram738_left_eq : splitChild? row17503Orientation.signs box17503_10_gram738_run0 0 0 1 8 (126034387028458) false = box17503_10_gram738_left := by decide +kernel

private def box17503_10_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram738_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram738_right : Option (Grid 11) := box17503_10_gram738_rightRows.map Grid.ofRows
private theorem box17503_10_gram738_right_eq : splitChild? row17503Orientation.signs box17503_10_gram738_run0 0 0 1 8 (126034387028458) true = box17503_10_gram738_right := by decide +kernel

private def box17503_10_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram738_left.bind (run row17503Orientation.signs 3 0xa08190818031))).map Grid.toRows)
private def box17503_10_gram739_run0 : Option (Grid 11) := box17503_10_gram739_run0Rows.map Grid.ofRows
private theorem box17503_10_gram739_run0_eq : (box17503_10_gram738_left.bind (run row17503Orientation.signs 3 0xa08190818031)) = box17503_10_gram739_run0 := by decide +kernel

private theorem box17503_10_gram739_run : box17503_10_gram738_left.bind (run row17503Orientation.signs 3 0xa08190818031) = box17503_10_gram739_run0 :=
  box17503_10_gram739_run0_eq

private def box17503_10_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram739_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram739_left : Option (Grid 11) := box17503_10_gram739_leftRows.map Grid.ofRows
private theorem box17503_10_gram739_left_eq : splitChild? row17503Orientation.signs box17503_10_gram739_run0 0 0 1 10 (136319630653016) false = box17503_10_gram739_left := by decide +kernel

private def box17503_10_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram739_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram739_right : Option (Grid 11) := box17503_10_gram739_rightRows.map Grid.ofRows
private theorem box17503_10_gram739_right_eq : splitChild? row17503Orientation.signs box17503_10_gram739_run0 0 0 1 10 (136319630653016) true = box17503_10_gram739_right := by decide +kernel

private theorem box17503_10_gram740_run : box17503_10_gram739_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram739_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram739_left

private def box17503_10_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram739_left 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram740_left : Option (Grid 11) := box17503_10_gram740_leftRows.map Grid.ofRows
private theorem box17503_10_gram740_left_eq : splitChild? row17503Orientation.signs box17503_10_gram739_left 0 0 8 10 (-161370278254331) false = box17503_10_gram740_left := by decide +kernel

private def box17503_10_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram739_left 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram740_right : Option (Grid 11) := box17503_10_gram740_rightRows.map Grid.ofRows
private theorem box17503_10_gram740_right_eq : splitChild? row17503Orientation.signs box17503_10_gram739_left 0 0 8 10 (-161370278254331) true = box17503_10_gram740_right := by decide +kernel

private def box17503_10_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram740_left.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a94121a064a991a8a098718387a1a081a980))).map Grid.toRows)
private def box17503_10_gram741_run0 : Option (Grid 11) := box17503_10_gram741_run0Rows.map Grid.ofRows
private theorem box17503_10_gram741_run0_eq : (box17503_10_gram740_left.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a94121a064a991a8a098718387a1a081a980)) = box17503_10_gram741_run0 := by decide +kernel

private def box17503_10_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram741_run0.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a941))).map Grid.toRows)
private def box17503_10_gram741_run8 : Option (Grid 11) := box17503_10_gram741_run8Rows.map Grid.ofRows
private theorem box17503_10_gram741_run8_eq : (box17503_10_gram741_run0.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a941)) = box17503_10_gram741_run8 := by decide +kernel

private def box17503_10_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram741_run8.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a285a27182717261))).map Grid.toRows)
private def box17503_10_gram741_run16 : Option (Grid 11) := box17503_10_gram741_run16Rows.map Grid.ofRows
private theorem box17503_10_gram741_run16_eq : (box17503_10_gram741_run8.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a285a27182717261)) = box17503_10_gram741_run16 := by decide +kernel

private def box17503_10_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram741_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_10_gram741_run24 : Option (Grid 11) := box17503_10_gram741_run24Rows.map Grid.ofRows
private theorem box17503_10_gram741_run24_eq : (box17503_10_gram741_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_10_gram741_run24 := by decide +kernel

private theorem box17503_10_gram741_run : box17503_10_gram740_left.bind (run row17503Orientation.signs 25 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a94121a064a991a8a098718387a1a081a980) = box17503_10_gram741_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a94121a064a991a8a098718387a1a081a980 box17503_10_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a941 box17503_10_gram741_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a8218782a5a385a285a27182717261 box17503_10_gram741_run16_eq (box17503_10_gram741_run24_eq)))

def box17503_10_gram741 : Tree 11 := .close 25 0x321032a8218782a5a385a285a27182717261218061a97296619497a192a1a371a94121a064a991a8a098718387a1a081a980
private theorem box17503_10_gram741_checked : box17503_10_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram741_run (by decide +kernel)

private def box17503_10_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram740_right.bind (run row17503Orientation.signs 4 0x53a882a5a381a980))).map Grid.toRows)
private def box17503_10_gram742_run0 : Option (Grid 11) := box17503_10_gram742_run0Rows.map Grid.ofRows
private theorem box17503_10_gram742_run0_eq : (box17503_10_gram740_right.bind (run row17503Orientation.signs 4 0x53a882a5a381a980)) = box17503_10_gram742_run0 := by decide +kernel

private theorem box17503_10_gram742_run : box17503_10_gram740_right.bind (run row17503Orientation.signs 4 0x53a882a5a381a980) = box17503_10_gram742_run0 :=
  box17503_10_gram742_run0_eq

private def box17503_10_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram742_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram742_left : Option (Grid 11) := box17503_10_gram742_leftRows.map Grid.ofRows
private theorem box17503_10_gram742_left_eq : splitChild? row17503Orientation.signs box17503_10_gram742_run0 0 0 1 8 (113882409923818) false = box17503_10_gram742_left := by decide +kernel

private def box17503_10_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram742_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram742_right : Option (Grid 11) := box17503_10_gram742_rightRows.map Grid.ofRows
private theorem box17503_10_gram742_right_eq : splitChild? row17503Orientation.signs box17503_10_gram742_run0 0 0 1 8 (113882409923818) true = box17503_10_gram742_right := by decide +kernel

private def box17503_10_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram742_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a3718387a184a1a3819381a081908180312180))).map Grid.toRows)
private def box17503_10_gram743_run0 : Option (Grid 11) := box17503_10_gram743_run0Rows.map Grid.ofRows
private theorem box17503_10_gram743_run0_eq : (box17503_10_gram742_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a3718387a184a1a3819381a081908180312180)) = box17503_10_gram743_run0 := by decide +kernel

private def box17503_10_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram743_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a37183))).map Grid.toRows)
private def box17503_10_gram743_run8 : Option (Grid 11) := box17503_10_gram743_run8Rows.map Grid.ofRows
private theorem box17503_10_gram743_run8_eq : (box17503_10_gram743_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a37183)) = box17503_10_gram743_run8 := by decide +kernel

private def box17503_10_gram743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram743_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480a28586926592605292a14081a2518231a980))).map Grid.toRows)
private def box17503_10_gram743_run16 : Option (Grid 11) := box17503_10_gram743_run16Rows.map Grid.ofRows
private theorem box17503_10_gram743_run16_eq : (box17503_10_gram743_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480a28586926592605292a14081a2518231a980)) = box17503_10_gram743_run16 := by decide +kernel

private def box17503_10_gram743_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram743_run16.bind (run row17503Orientation.signs 7 0x2176619491a2615272a16480a285))).map Grid.toRows)
private def box17503_10_gram743_run24 : Option (Grid 11) := box17503_10_gram743_run24Rows.map Grid.ofRows
private theorem box17503_10_gram743_run24_eq : (box17503_10_gram743_run16.bind (run row17503Orientation.signs 7 0x2176619491a2615272a16480a285)) = box17503_10_gram743_run24 := by decide +kernel

private theorem box17503_10_gram743_run : box17503_10_gram742_left.bind (run row17503Orientation.signs 31 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a3718387a184a1a3819381a081908180312180) = box17503_10_gram743_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a3718387a184a1a3819381a081908180312180 box17503_10_gram743_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a37183 box17503_10_gram743_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619491a2615272a16480a28586926592605292a14081a2518231a980 box17503_10_gram743_run16_eq (box17503_10_gram743_run24_eq)))

def box17503_10_gram743 : Tree 11 := .close 31 0x2176619491a2615272a16480a28586926592605292a14081a2518231a9802180321051a850a85198a09895a3718387a184a1a3819381a081908180312180
private theorem box17503_10_gram743_checked : box17503_10_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram742_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram743_run (by decide +kernel)

private def box17503_10_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram742_right.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram744_run0 : Option (Grid 11) := box17503_10_gram744_run0Rows.map Grid.ofRows
private theorem box17503_10_gram744_run0_eq : (box17503_10_gram742_right.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031)) = box17503_10_gram744_run0 := by decide +kernel

private def box17503_10_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram744_run0.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a37183))).map Grid.toRows)
private def box17503_10_gram744_run8 : Option (Grid 11) := box17503_10_gram744_run8Rows.map Grid.ofRows
private theorem box17503_10_gram744_run8_eq : (box17503_10_gram744_run0.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a37183)) = box17503_10_gram744_run8 := by decide +kernel

private def box17503_10_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram744_run8.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a8))).map Grid.toRows)
private def box17503_10_gram744_run16 : Option (Grid 11) := box17503_10_gram744_run16Rows.map Grid.ofRows
private theorem box17503_10_gram744_run16_eq : (box17503_10_gram744_run8.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a8)) = box17503_10_gram744_run16 := by decide +kernel

private def box17503_10_gram744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram744_run16.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a197819381))).map Grid.toRows)
private def box17503_10_gram744_run24 : Option (Grid 11) := box17503_10_gram744_run24Rows.map Grid.ofRows
private theorem box17503_10_gram744_run24_eq : (box17503_10_gram744_run16.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a197819381)) = box17503_10_gram744_run24 := by decide +kernel

private def box17503_10_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram744_run24.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a5))).map Grid.toRows)
private def box17503_10_gram744_run32 : Option (Grid 11) := box17503_10_gram744_run32Rows.map Grid.ofRows
private theorem box17503_10_gram744_run32_eq : (box17503_10_gram744_run24.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a5)) = box17503_10_gram744_run32 := by decide +kernel

private def box17503_10_gram744_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram744_run32.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251))).map Grid.toRows)
private def box17503_10_gram744_run40 : Option (Grid 11) := box17503_10_gram744_run40Rows.map Grid.ofRows
private theorem box17503_10_gram744_run40_eq : (box17503_10_gram744_run32.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251)) = box17503_10_gram744_run40 := by decide +kernel

private def box17503_10_gram744_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram744_run40.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a1))).map Grid.toRows)
private def box17503_10_gram744_run48 : Option (Grid 11) := box17503_10_gram744_run48Rows.map Grid.ofRows
private theorem box17503_10_gram744_run48_eq : (box17503_10_gram744_run40.bind (run row17503Orientation.signs 8 0x806486926092608290729762605292a1)) = box17503_10_gram744_run48 := by decide +kernel

private theorem box17503_10_gram744_run : box17503_10_gram742_right.bind (run row17503Orientation.signs 56 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031) = box17503_10_gram744_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031 box17503_10_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a37183 box17503_10_gram744_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a8 box17503_10_gram744_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a197819381 box17503_10_gram744_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a5 box17503_10_gram744_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x806486926092608290729762605292a17081408186716571a2718271a2517251 box17503_10_gram744_run40_eq (box17503_10_gram744_run48_eq))))))

def box17503_10_gram744 : Tree 11 := .close 56 0x806486926092608290729762605292a17081408186716571a2718271a2517251872184902180612051987296927682a56194954397a175a154a192a19781938143814081a2517251a941218064a975a853a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031
private theorem box17503_10_gram744_checked : box17503_10_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram742_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram744_run (by decide +kernel)

def box17503_10_gram742 : Tree 11 := .split 4 0x53a882a5a381a980 1 8 (113882409923818) box17503_10_gram743 box17503_10_gram744
private theorem box17503_10_gram742_checked : box17503_10_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram740_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram742_run box17503_10_gram742_left_eq box17503_10_gram742_right_eq box17503_10_gram743_checked box17503_10_gram744_checked

def box17503_10_gram740 : Tree 11 := .split 0 0x0 8 10 (-161370278254331) box17503_10_gram741 box17503_10_gram742
private theorem box17503_10_gram740_checked : box17503_10_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram739_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram740_run box17503_10_gram740_left_eq box17503_10_gram740_right_eq box17503_10_gram741_checked box17503_10_gram742_checked

private def box17503_10_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram739_right.bind (run row17503Orientation.signs 8 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a94153a891a891a4718387a184a1a081a371))).map Grid.toRows)
private def box17503_10_gram745_run0 : Option (Grid 11) := box17503_10_gram745_run0Rows.map Grid.ofRows
private theorem box17503_10_gram745_run0_eq : (box17503_10_gram739_right.bind (run row17503Orientation.signs 8 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a94153a891a891a4718387a184a1a081a371)) = box17503_10_gram745_run0 := by decide +kernel

private def box17503_10_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram745_run0.bind (run row17503Orientation.signs 8 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a941))).map Grid.toRows)
private def box17503_10_gram745_run8 : Option (Grid 11) := box17503_10_gram745_run8Rows.map Grid.ofRows
private theorem box17503_10_gram745_run8_eq : (box17503_10_gram745_run0.bind (run row17503Orientation.signs 8 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a941)) = box17503_10_gram745_run8 := by decide +kernel

private def box17503_10_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram745_run8.bind (run row17503Orientation.signs 8 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3))).map Grid.toRows)
private def box17503_10_gram745_run16 : Option (Grid 11) := box17503_10_gram745_run16Rows.map Grid.ofRows
private theorem box17503_10_gram745_run16_eq : (box17503_10_gram745_run8.bind (run row17503Orientation.signs 8 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3)) = box17503_10_gram745_run16 := by decide +kernel

private def box17503_10_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram745_run16.bind (run row17503Orientation.signs 8 0x86718490619464808671619440814251849064805198))).map Grid.toRows)
private def box17503_10_gram745_run24 : Option (Grid 11) := box17503_10_gram745_run24Rows.map Grid.ofRows
private theorem box17503_10_gram745_run24_eq : (box17503_10_gram745_run16.bind (run row17503Orientation.signs 8 0x86718490619464808671619440814251849064805198)) = box17503_10_gram745_run24 := by decide +kernel

private def box17503_10_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram745_run24.bind (run row17503Orientation.signs 3 0x867184906194))).map Grid.toRows)
private def box17503_10_gram745_run32 : Option (Grid 11) := box17503_10_gram745_run32Rows.map Grid.ofRows
private theorem box17503_10_gram745_run32_eq : (box17503_10_gram745_run24.bind (run row17503Orientation.signs 3 0x867184906194)) = box17503_10_gram745_run32 := by decide +kernel

private theorem box17503_10_gram745_run : box17503_10_gram739_right.bind (run row17503Orientation.signs 35 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a94153a891a891a4718387a184a1a081a371) = box17503_10_gram745_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a94153a891a891a4718387a184a1a081a371 box17503_10_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a941 box17503_10_gram745_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3 box17503_10_gram745_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x86718490619464808671619440814251849064805198 box17503_10_gram745_run24_eq (box17503_10_gram745_run32_eq))))

private def box17503_10_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram745_run32 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram745_left : Option (Grid 11) := box17503_10_gram745_leftRows.map Grid.ofRows
private theorem box17503_10_gram745_left_eq : splitChild? row17503Orientation.signs box17503_10_gram745_run32 0 0 8 10 (-161370278254331) false = box17503_10_gram745_left := by decide +kernel

private def box17503_10_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram745_run32 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram745_right : Option (Grid 11) := box17503_10_gram745_rightRows.map Grid.ofRows
private theorem box17503_10_gram745_right_eq : splitChild? row17503Orientation.signs box17503_10_gram745_run32 0 0 8 10 (-161370278254331) true = box17503_10_gram745_right := by decide +kernel

private def box17503_10_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram745_left.bind (run row17503Orientation.signs 8 0x7261725121802150824061a975a891a851a850a85198a0984296619495a3718387a184a1a98140816480))).map Grid.toRows)
private def box17503_10_gram746_run0 : Option (Grid 11) := box17503_10_gram746_run0Rows.map Grid.ofRows
private theorem box17503_10_gram746_run0_eq : (box17503_10_gram745_left.bind (run row17503Orientation.signs 8 0x7261725121802150824061a975a891a851a850a85198a0984296619495a3718387a184a1a98140816480)) = box17503_10_gram746_run0 := by decide +kernel

private def box17503_10_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram746_run0.bind (run row17503Orientation.signs 8 0x7261725121802150824061a975a891a851a850a85198a0984296))).map Grid.toRows)
private def box17503_10_gram746_run8 : Option (Grid 11) := box17503_10_gram746_run8Rows.map Grid.ofRows
private theorem box17503_10_gram746_run8_eq : (box17503_10_gram746_run0.bind (run row17503Orientation.signs 8 0x7261725121802150824061a975a891a851a850a85198a0984296)) = box17503_10_gram746_run8 := by decide +kernel

private def box17503_10_gram746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram746_run8.bind (run row17503Orientation.signs 5 0x72617251218021508240))).map Grid.toRows)
private def box17503_10_gram746_run16 : Option (Grid 11) := box17503_10_gram746_run16Rows.map Grid.ofRows
private theorem box17503_10_gram746_run16_eq : (box17503_10_gram746_run8.bind (run row17503Orientation.signs 5 0x72617251218021508240)) = box17503_10_gram746_run16 := by decide +kernel

private theorem box17503_10_gram746_run : box17503_10_gram745_left.bind (run row17503Orientation.signs 21 0x7261725121802150824061a975a891a851a850a85198a0984296619495a3718387a184a1a98140816480) = box17503_10_gram746_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x7261725121802150824061a975a891a851a850a85198a0984296619495a3718387a184a1a98140816480 box17503_10_gram746_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x7261725121802150824061a975a891a851a850a85198a0984296 box17503_10_gram746_run8_eq (box17503_10_gram746_run16_eq))

def box17503_10_gram746 : Tree 11 := .close 21 0x7261725121802150824061a975a891a851a850a85198a0984296619495a3718387a184a1a98140816480
private theorem box17503_10_gram746_checked : box17503_10_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram745_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram746_run (by decide +kernel)

private def box17503_10_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram745_right.bind (run row17503Orientation.signs 8 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a875a851a850a8a098a285619460846480))).map Grid.toRows)
private def box17503_10_gram747_run0 : Option (Grid 11) := box17503_10_gram747_run0Rows.map Grid.ofRows
private theorem box17503_10_gram747_run0_eq : (box17503_10_gram745_right.bind (run row17503Orientation.signs 8 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a875a851a850a8a098a285619460846480)) = box17503_10_gram747_run0 := by decide +kernel

private def box17503_10_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram747_run0.bind (run row17503Orientation.signs 8 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a8))).map Grid.toRows)
private def box17503_10_gram747_run8 : Option (Grid 11) := box17503_10_gram747_run8Rows.map Grid.ofRows
private theorem box17503_10_gram747_run8_eq : (box17503_10_gram747_run0.bind (run row17503Orientation.signs 8 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a8)) = box17503_10_gram747_run8 := by decide +kernel

private def box17503_10_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram747_run8.bind (run row17503Orientation.signs 8 0x9062605292a1657121802150613051985098))).map Grid.toRows)
private def box17503_10_gram747_run16 : Option (Grid 11) := box17503_10_gram747_run16Rows.map Grid.ofRows
private theorem box17503_10_gram747_run16_eq : (box17503_10_gram747_run8.bind (run row17503Orientation.signs 8 0x9062605292a1657121802150613051985098)) = box17503_10_gram747_run16 := by decide +kernel

private def box17503_10_gram747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram747_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_10_gram747_run24 : Option (Grid 11) := box17503_10_gram747_run24Rows.map Grid.ofRows
private theorem box17503_10_gram747_run24_eq : (box17503_10_gram747_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_10_gram747_run24 := by decide +kernel

private theorem box17503_10_gram747_run : box17503_10_gram745_right.bind (run row17503Orientation.signs 25 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a875a851a850a8a098a285619460846480) = box17503_10_gram747_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a875a851a850a8a098a285619460846480 box17503_10_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a8 box17503_10_gram747_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9062605292a1657121802150613051985098 box17503_10_gram747_run16_eq (box17503_10_gram747_run24_eq)))

def box17503_10_gram747 : Tree 11 := .close 25 0x9062605292a165712180215061305198509882a5609490625062605292a1657195a875a851a850a8a098a285619460846480
private theorem box17503_10_gram747_checked : box17503_10_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram745_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram747_run (by decide +kernel)

def box17503_10_gram745 : Tree 11 := .split 35 0x8671849061946480867161944081425184906480519895a354a14081867153a85198619495a3849064a961a992a193819081a371a94153a891a891a4718387a184a1a081a371 8 10 (-161370278254331) box17503_10_gram746 box17503_10_gram747
private theorem box17503_10_gram745_checked : box17503_10_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram739_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram745_run box17503_10_gram745_left_eq box17503_10_gram745_right_eq box17503_10_gram746_checked box17503_10_gram747_checked

def box17503_10_gram739 : Tree 11 := .split 3 0xa08190818031 1 10 (136319630653016) box17503_10_gram740 box17503_10_gram745
private theorem box17503_10_gram739_checked : box17503_10_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram738_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram739_run box17503_10_gram739_left_eq box17503_10_gram739_right_eq box17503_10_gram740_checked box17503_10_gram745_checked

private def box17503_10_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram738_right.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a891a851a8718387a184a1a38190818031))).map Grid.toRows)
private def box17503_10_gram748_run0 : Option (Grid 11) := box17503_10_gram748_run0Rows.map Grid.ofRows
private theorem box17503_10_gram748_run0_eq : (box17503_10_gram738_right.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a891a851a8718387a184a1a38190818031)) = box17503_10_gram748_run0 := by decide +kernel

private def box17503_10_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram748_run0.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a8))).map Grid.toRows)
private def box17503_10_gram748_run8 : Option (Grid 11) := box17503_10_gram748_run8Rows.map Grid.ofRows
private theorem box17503_10_gram748_run8_eq : (box17503_10_gram748_run0.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a8)) = box17503_10_gram748_run8 := by decide +kernel

private def box17503_10_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram748_run8.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a3985198))).map Grid.toRows)
private def box17503_10_gram748_run16 : Option (Grid 11) := box17503_10_gram748_run16Rows.map Grid.ofRows
private theorem box17503_10_gram748_run16_eq : (box17503_10_gram748_run8.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a3985198)) = box17503_10_gram748_run16 := by decide +kernel

private def box17503_10_gram748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram748_run16.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a1))).map Grid.toRows)
private def box17503_10_gram748_run24 : Option (Grid 11) := box17503_10_gram748_run24Rows.map Grid.ofRows
private theorem box17503_10_gram748_run24_eq : (box17503_10_gram748_run16.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a1)) = box17503_10_gram748_run24 := by decide +kernel

private def box17503_10_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram748_run24.bind (run row17503Orientation.signs 8 0x605265a16081a6716180613050986194608460829062869064806380608460528671))).map Grid.toRows)
private def box17503_10_gram748_run32 : Option (Grid 11) := box17503_10_gram748_run32Rows.map Grid.ofRows
private theorem box17503_10_gram748_run32_eq : (box17503_10_gram748_run24.bind (run row17503Orientation.signs 8 0x605265a16081a6716180613050986194608460829062869064806380608460528671)) = box17503_10_gram748_run32 := by decide +kernel

private def box17503_10_gram748_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram748_run32.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084))).map Grid.toRows)
private def box17503_10_gram748_run40 : Option (Grid 11) := box17503_10_gram748_run40Rows.map Grid.ofRows
private theorem box17503_10_gram748_run40_eq : (box17503_10_gram748_run32.bind (run row17503Orientation.signs 8 0x605265a16081a67161806130509861946084)) = box17503_10_gram748_run40 := by decide +kernel

private def box17503_10_gram748_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram748_run40.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_10_gram748_run48 : Option (Grid 11) := box17503_10_gram748_run48Rows.map Grid.ofRows
private theorem box17503_10_gram748_run48_eq : (box17503_10_gram748_run40.bind (run row17503Orientation.signs 1 0x6052)) = box17503_10_gram748_run48 := by decide +kernel

private theorem box17503_10_gram748_run : box17503_10_gram738_right.bind (run row17503Orientation.signs 49 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a891a851a8718387a184a1a38190818031) = box17503_10_gram748_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a891a851a8718387a184a1a38190818031 box17503_10_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a8 box17503_10_gram748_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a3985198 box17503_10_gram748_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a1 box17503_10_gram748_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x605265a16081a6716180613050986194608460829062869064806380608460528671 box17503_10_gram748_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x605265a16081a67161806130509861946084 box17503_10_gram748_run40_eq (box17503_10_gram748_run48_eq))))))

def box17503_10_gram748 : Tree 11 := .close 49 0x605265a16081a67161806130509861946084608290628690648063806084605286716571637151986194508495a354a375a19031403164a961a993a853a8a398519895a354a193814381a371a94175a853a891a851a8718387a184a1a38190818031
private theorem box17503_10_gram748_checked : box17503_10_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram738_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram748_run (by decide +kernel)

def box17503_10_gram738 : Tree 11 := .split 1 0x92a1 1 8 (126034387028458) box17503_10_gram739 box17503_10_gram748
private theorem box17503_10_gram738_checked : box17503_10_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram736_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram738_run box17503_10_gram738_left_eq box17503_10_gram738_right_eq box17503_10_gram739_checked box17503_10_gram748_checked

def box17503_10_gram736 : Tree 11 := .split 7 0x90a1a941903191a891a451a4a081 8 10 (-173895602054987) box17503_10_gram737 box17503_10_gram738
theorem box17503_10_gram736_checked : box17503_10_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram702_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram736_run box17503_10_gram736_left_eq box17503_10_gram736_right_eq box17503_10_gram737_checked box17503_10_gram738_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
