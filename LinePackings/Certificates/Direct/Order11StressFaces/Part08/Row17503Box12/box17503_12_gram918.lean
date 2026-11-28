module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram917_left.bind (run row17503Orientation.signs 4 0x91a882a5a28584a1))).map Grid.toRows)
private def box17503_12_gram918_run0 : Option (Grid 11) := box17503_12_gram918_run0Rows.map Grid.ofRows
private theorem box17503_12_gram918_run0_eq : (box17503_12_gram917_left.bind (run row17503Orientation.signs 4 0x91a882a5a28584a1)) = box17503_12_gram918_run0 := by decide +kernel

private theorem box17503_12_gram918_run : box17503_12_gram917_left.bind (run row17503Orientation.signs 4 0x91a882a5a28584a1) = box17503_12_gram918_run0 :=
  box17503_12_gram918_run0_eq

private def box17503_12_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram918_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram918_left : Option (Grid 11) := box17503_12_gram918_leftRows.map Grid.ofRows
private theorem box17503_12_gram918_left_eq : splitChild? row17503Orientation.signs box17503_12_gram918_run0 0 0 1 8 (127412003606019) false = box17503_12_gram918_left := by decide +kernel

private def box17503_12_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram918_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram918_right : Option (Grid 11) := box17503_12_gram918_rightRows.map Grid.ofRows
private theorem box17503_12_gram918_right_eq : splitChild? row17503Orientation.signs box17503_12_gram918_run0 0 0 1 8 (127412003606019) true = box17503_12_gram918_right := by decide +kernel

private def box17503_12_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram918_left.bind (run row17503Orientation.signs 5 0x90319381a08140818031))).map Grid.toRows)
private def box17503_12_gram919_run0 : Option (Grid 11) := box17503_12_gram919_run0Rows.map Grid.ofRows
private theorem box17503_12_gram919_run0_eq : (box17503_12_gram918_left.bind (run row17503Orientation.signs 5 0x90319381a08140818031)) = box17503_12_gram919_run0 := by decide +kernel

private theorem box17503_12_gram919_run : box17503_12_gram918_left.bind (run row17503Orientation.signs 5 0x90319381a08140818031) = box17503_12_gram919_run0 :=
  box17503_12_gram919_run0_eq

private def box17503_12_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram919_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram919_left : Option (Grid 11) := box17503_12_gram919_leftRows.map Grid.ofRows
private theorem box17503_12_gram919_left_eq : splitChild? row17503Orientation.signs box17503_12_gram919_run0 0 0 1 10 (137670265682877) false = box17503_12_gram919_left := by decide +kernel

private def box17503_12_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram919_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram919_right : Option (Grid 11) := box17503_12_gram919_rightRows.map Grid.ofRows
private theorem box17503_12_gram919_right_eq : splitChild? row17503Orientation.signs box17503_12_gram919_run0 0 0 1 10 (137670265682877) true = box17503_12_gram919_right := by decide +kernel

private def box17503_12_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram919_left.bind (run row17503Orientation.signs 3 0x90a1a981a041))).map Grid.toRows)
private def box17503_12_gram920_run0 : Option (Grid 11) := box17503_12_gram920_run0Rows.map Grid.ofRows
private theorem box17503_12_gram920_run0_eq : (box17503_12_gram919_left.bind (run row17503Orientation.signs 3 0x90a1a981a041)) = box17503_12_gram920_run0 := by decide +kernel

private theorem box17503_12_gram920_run : box17503_12_gram919_left.bind (run row17503Orientation.signs 3 0x90a1a981a041) = box17503_12_gram920_run0 :=
  box17503_12_gram920_run0_eq

private def box17503_12_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram920_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram920_left : Option (Grid 11) := box17503_12_gram920_leftRows.map Grid.ofRows
private theorem box17503_12_gram920_left_eq : splitChild? row17503Orientation.signs box17503_12_gram920_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram920_left := by decide +kernel

private def box17503_12_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram920_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram920_right : Option (Grid 11) := box17503_12_gram920_rightRows.map Grid.ofRows
private theorem box17503_12_gram920_right_eq : splitChild? row17503Orientation.signs box17503_12_gram920_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram920_right := by decide +kernel

private def box17503_12_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram920_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_12_gram921_run0 : Option (Grid 11) := box17503_12_gram921_run0Rows.map Grid.ofRows
private theorem box17503_12_gram921_run0_eq : (box17503_12_gram920_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1)) = box17503_12_gram921_run0 := by decide +kernel

private theorem box17503_12_gram921_run : box17503_12_gram920_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1) = box17503_12_gram921_run0 :=
  box17503_12_gram921_run0_eq

private def box17503_12_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram921_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram921_left : Option (Grid 11) := box17503_12_gram921_leftRows.map Grid.ofRows
private theorem box17503_12_gram921_left_eq : splitChild? row17503Orientation.signs box17503_12_gram921_run0 0 0 1 8 (115346340908974) false = box17503_12_gram921_left := by decide +kernel

private def box17503_12_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram921_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram921_right : Option (Grid 11) := box17503_12_gram921_rightRows.map Grid.ofRows
private theorem box17503_12_gram921_right_eq : splitChild? row17503Orientation.signs box17503_12_gram921_run0 0 0 1 8 (115346340908974) true = box17503_12_gram921_right := by decide +kernel

private def box17503_12_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram921_left.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a9809580218051a850a884a1a08190818031))).map Grid.toRows)
private def box17503_12_gram922_run0 : Option (Grid 11) := box17503_12_gram922_run0Rows.map Grid.ofRows
private theorem box17503_12_gram922_run0_eq : (box17503_12_gram921_left.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a9809580218051a850a884a1a08190818031)) = box17503_12_gram922_run0 := by decide +kernel

private def box17503_12_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram922_run0.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a980))).map Grid.toRows)
private def box17503_12_gram922_run8 : Option (Grid 11) := box17503_12_gram922_run8Rows.map Grid.ofRows
private theorem box17503_12_gram922_run8_eq : (box17503_12_gram922_run0.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a980)) = box17503_12_gram922_run8 := by decide +kernel

private def box17503_12_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram922_run8.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2a092905272a16480428021806120a285))).map Grid.toRows)
private def box17503_12_gram922_run16 : Option (Grid 11) := box17503_12_gram922_run16Rows.map Grid.ofRows
private theorem box17503_12_gram922_run16_eq : (box17503_12_gram922_run8.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2a092905272a16480428021806120a285)) = box17503_12_gram922_run16 := by decide +kernel

private def box17503_12_gram922_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram922_run16.bind (run row17503Orientation.signs 6 0x421040982176619491a290a2))).map Grid.toRows)
private def box17503_12_gram922_run24 : Option (Grid 11) := box17503_12_gram922_run24Rows.map Grid.ofRows
private theorem box17503_12_gram922_run24_eq : (box17503_12_gram922_run16.bind (run row17503Orientation.signs 6 0x421040982176619491a290a2)) = box17503_12_gram922_run24 := by decide +kernel

private theorem box17503_12_gram922_run : box17503_12_gram921_left.bind (run row17503Orientation.signs 30 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a9809580218051a850a884a1a08190818031) = box17503_12_gram922_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a9809580218051a850a884a1a08190818031 box17503_12_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a980 box17503_12_gram922_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x421040982176619491a290a2a092905272a16480428021806120a285 box17503_12_gram922_run16_eq (box17503_12_gram922_run24_eq)))

def box17503_12_gram922 : Tree 11 := .close 30 0x421040982176619491a290a2a092905272a16480428021806120a2858692605292a14081a251425182a0a9809580218051a850a884a1a08190818031
private theorem box17503_12_gram922_checked : box17503_12_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram921_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram922_run (by decide +kernel)

private def box17503_12_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram921_right.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a37483718387a184a1a3814381a081908140818031))).map Grid.toRows)
private def box17503_12_gram923_run0 : Option (Grid 11) := box17503_12_gram923_run0Rows.map Grid.ofRows
private theorem box17503_12_gram923_run0_eq : (box17503_12_gram921_right.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a37483718387a184a1a3814381a081908140818031)) = box17503_12_gram923_run0 := by decide +kernel

private def box17503_12_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram923_run0.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a374837183))).map Grid.toRows)
private def box17503_12_gram923_run8 : Option (Grid 11) := box17503_12_gram923_run8Rows.map Grid.ofRows
private theorem box17503_12_gram923_run8_eq : (box17503_12_gram923_run0.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a374837183)) = box17503_12_gram923_run8 := by decide +kernel

private def box17503_12_gram923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram923_run8.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081))).map Grid.toRows)
private def box17503_12_gram923_run16 : Option (Grid 11) := box17503_12_gram923_run16Rows.map Grid.ofRows
private theorem box17503_12_gram923_run16_eq : (box17503_12_gram923_run8.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081)) = box17503_12_gram923_run16 := by decide +kernel

private def box17503_12_gram923_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram923_run16.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a8))).map Grid.toRows)
private def box17503_12_gram923_run24 : Option (Grid 11) := box17503_12_gram923_run24Rows.map Grid.ofRows
private theorem box17503_12_gram923_run24_eq : (box17503_12_gram923_run16.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a8)) = box17503_12_gram923_run24 := by decide +kernel

private def box17503_12_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram923_run24.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a1))).map Grid.toRows)
private def box17503_12_gram923_run32 : Option (Grid 11) := box17503_12_gram923_run32Rows.map Grid.ofRows
private theorem box17503_12_gram923_run32_eq : (box17503_12_gram923_run24.bind (run row17503Orientation.signs 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a1)) = box17503_12_gram923_run32 := by decide +kernel

private def box17503_12_gram923_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram923_run32.bind (run row17503Orientation.signs 8 0xa4212180824084204276a28572518231))).map Grid.toRows)
private def box17503_12_gram923_run40 : Option (Grid 11) := box17503_12_gram923_run40Rows.map Grid.ofRows
private theorem box17503_12_gram923_run40_eq : (box17503_12_gram923_run32.bind (run row17503Orientation.signs 8 0xa4212180824084204276a28572518231)) = box17503_12_gram923_run40 := by decide +kernel

private theorem box17503_12_gram923_run : box17503_12_gram921_right.bind (run row17503Orientation.signs 48 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a37483718387a184a1a3814381a081908140818031) = box17503_12_gram923_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a37483718387a184a1a3814381a081908140818031 box17503_12_gram923_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a374837183 box17503_12_gram923_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081 box17503_12_gram923_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a8 box17503_12_gram923_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa4212180824084204276a2857251823164804280218032107296605275a192a1 box17503_12_gram923_run32_eq (box17503_12_gram923_run40_eq)))))

def box17503_12_gram923 : Tree 11 := .close 48 0xa4212180824084204276a2857251823164804280218032107296605275a192a14281a25182a042a02180215051a850a85198954397a174a197819381a0814081a041a98075a853a891a854a37483718387a184a1a3814381a081908140818031
private theorem box17503_12_gram923_checked : box17503_12_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram921_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram923_run (by decide +kernel)

def box17503_12_gram921 : Tree 11 := .split 7 0x54a153a891a851a882a5a28584a1 1 8 (115346340908974) box17503_12_gram922 box17503_12_gram923
private theorem box17503_12_gram921_checked : box17503_12_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram920_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram921_run box17503_12_gram921_left_eq box17503_12_gram921_right_eq box17503_12_gram922_checked box17503_12_gram923_checked

private theorem box17503_12_gram924_run : box17503_12_gram920_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram920_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram920_right

private def box17503_12_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram920_right 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram924_left : Option (Grid 11) := box17503_12_gram924_leftRows.map Grid.ofRows
private theorem box17503_12_gram924_left_eq : splitChild? row17503Orientation.signs box17503_12_gram920_right 0 0 1 8 (115346340908974) false = box17503_12_gram924_left := by decide +kernel

private def box17503_12_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram920_right 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram924_right : Option (Grid 11) := box17503_12_gram924_rightRows.map Grid.ofRows
private theorem box17503_12_gram924_right_eq : splitChild? row17503Orientation.signs box17503_12_gram920_right 0 0 1 8 (115346340908974) true = box17503_12_gram924_right := by decide +kernel

private def box17503_12_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram924_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285408184a082a0a98095802180215051a850a8a08190818031))).map Grid.toRows)
private def box17503_12_gram925_run0 : Option (Grid 11) := box17503_12_gram925_run0Rows.map Grid.ofRows
private theorem box17503_12_gram925_run0_eq : (box17503_12_gram924_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285408184a082a0a98095802180215051a850a8a08190818031)) = box17503_12_gram925_run0 := by decide +kernel

private def box17503_12_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram925_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285408184a082a0a980))).map Grid.toRows)
private def box17503_12_gram925_run8 : Option (Grid 11) := box17503_12_gram925_run8Rows.map Grid.ofRows
private theorem box17503_12_gram925_run8_eq : (box17503_12_gram925_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285408184a082a0a980)) = box17503_12_gram925_run8 := by decide +kernel

private def box17503_12_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram925_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram925_run16 : Option (Grid 11) := box17503_12_gram925_run16Rows.map Grid.ofRows
private theorem box17503_12_gram925_run16_eq : (box17503_12_gram925_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram925_run16 := by decide +kernel

private theorem box17503_12_gram925_run : box17503_12_gram924_left.bind (run row17503Orientation.signs 17 0x809490a2905292a1a285408184a082a0a98095802180215051a850a8a08190818031) = box17503_12_gram925_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a285408184a082a0a98095802180215051a850a8a08190818031 box17503_12_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a285408184a082a0a980 box17503_12_gram925_run8_eq (box17503_12_gram925_run16_eq))

def box17503_12_gram925 : Tree 11 := .close 17 0x809490a2905292a1a285408184a082a0a98095802180215051a850a8a08190818031
private theorem box17503_12_gram925_checked : box17503_12_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram924_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram925_run (by decide +kernel)

private def box17503_12_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram924_right.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0a98053a851a850a884a1a08190818031))).map Grid.toRows)
private def box17503_12_gram926_run0 : Option (Grid 11) := box17503_12_gram926_run0Rows.map Grid.ofRows
private theorem box17503_12_gram926_run0_eq : (box17503_12_gram924_right.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0a98053a851a850a884a1a08190818031)) = box17503_12_gram926_run0 := by decide +kernel

private def box17503_12_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram926_run0.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0))).map Grid.toRows)
private def box17503_12_gram926_run8 : Option (Grid 11) := box17503_12_gram926_run8Rows.map Grid.ofRows
private theorem box17503_12_gram926_run8_eq : (box17503_12_gram926_run0.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0)) = box17503_12_gram926_run8 := by decide +kernel

private def box17503_12_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram926_run8.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480))).map Grid.toRows)
private def box17503_12_gram926_run16 : Option (Grid 11) := box17503_12_gram926_run16Rows.map Grid.ofRows
private theorem box17503_12_gram926_run16_eq : (box17503_12_gram926_run8.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480)) = box17503_12_gram926_run16 := by decide +kernel

private def box17503_12_gram926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram926_run16.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296))).map Grid.toRows)
private def box17503_12_gram926_run24 : Option (Grid 11) := box17503_12_gram926_run24Rows.map Grid.ofRows
private theorem box17503_12_gram926_run24_eq : (box17503_12_gram926_run16.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296)) = box17503_12_gram926_run24 := by decide +kernel

private def box17503_12_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram926_run24.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a1))).map Grid.toRows)
private def box17503_12_gram926_run32 : Option (Grid 11) := box17503_12_gram926_run32Rows.map Grid.ofRows
private theorem box17503_12_gram926_run32_eq : (box17503_12_gram926_run24.bind (run row17503Orientation.signs 8 0x90a2a092a97297629052a942a04292a1)) = box17503_12_gram926_run32 := by decide +kernel

private theorem box17503_12_gram926_run : box17503_12_gram924_right.bind (run row17503Orientation.signs 40 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0a98053a851a850a884a1a08190818031) = box17503_12_gram926_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0a98053a851a850a884a1a08190818031 box17503_12_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0 box17503_12_gram926_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480 box17503_12_gram926_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296 box17503_12_gram926_run24_eq (box17503_12_gram926_run32_eq))))

def box17503_12_gram926 : Tree 11 := .close 40 0x90a2a092a97297629052a942a04292a172a142a1a27172612180824061204296a285619491a292a142a182a021a06480a2859543605254a14381408182a042a0a98053a851a850a884a1a08190818031
private theorem box17503_12_gram926_checked : box17503_12_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram924_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram926_run (by decide +kernel)

def box17503_12_gram924 : Tree 11 := .split 0 0x0 1 8 (115346340908974) box17503_12_gram925 box17503_12_gram926
private theorem box17503_12_gram924_checked : box17503_12_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram920_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram924_run box17503_12_gram924_left_eq box17503_12_gram924_right_eq box17503_12_gram925_checked box17503_12_gram926_checked

def box17503_12_gram920 : Tree 11 := .split 3 0x90a1a981a041 8 10 (-137670265682879) box17503_12_gram921 box17503_12_gram924
private theorem box17503_12_gram920_checked : box17503_12_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram919_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram920_run box17503_12_gram920_left_eq box17503_12_gram920_right_eq box17503_12_gram921_checked box17503_12_gram924_checked

private def box17503_12_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram919_right.bind (run row17503Orientation.signs 8 0x50434381849054a1908153a891a851a891a451a4a381))).map Grid.toRows)
private def box17503_12_gram927_run0 : Option (Grid 11) := box17503_12_gram927_run0Rows.map Grid.ofRows
private theorem box17503_12_gram927_run0_eq : (box17503_12_gram919_right.bind (run row17503Orientation.signs 8 0x50434381849054a1908153a891a851a891a451a4a381)) = box17503_12_gram927_run0 := by decide +kernel

private def box17503_12_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram927_run0.bind (run row17503Orientation.signs 3 0x504343818490))).map Grid.toRows)
private def box17503_12_gram927_run8 : Option (Grid 11) := box17503_12_gram927_run8Rows.map Grid.ofRows
private theorem box17503_12_gram927_run8_eq : (box17503_12_gram927_run0.bind (run row17503Orientation.signs 3 0x504343818490)) = box17503_12_gram927_run8 := by decide +kernel

private theorem box17503_12_gram927_run : box17503_12_gram919_right.bind (run row17503Orientation.signs 11 0x50434381849054a1908153a891a851a891a451a4a381) = box17503_12_gram927_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x50434381849054a1908153a891a851a891a451a4a381 box17503_12_gram927_run0_eq (box17503_12_gram927_run8_eq)

private def box17503_12_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram927_run8 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram927_left : Option (Grid 11) := box17503_12_gram927_leftRows.map Grid.ofRows
private theorem box17503_12_gram927_left_eq : splitChild? row17503Orientation.signs box17503_12_gram927_run8 0 0 8 10 (-137670265682879) false = box17503_12_gram927_left := by decide +kernel

private def box17503_12_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram927_run8 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram927_right : Option (Grid 11) := box17503_12_gram927_rightRows.map Grid.ofRows
private theorem box17503_12_gram927_right_eq : splitChild? row17503Orientation.signs box17503_12_gram927_run8 0 0 8 10 (-137670265682879) true = box17503_12_gram927_right := by decide +kernel

private def box17503_12_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram927_left.bind (run row17503Orientation.signs 8 0x619464a96052a94191a850a8a09882a5718387a1a081))).map Grid.toRows)
private def box17503_12_gram928_run0 : Option (Grid 11) := box17503_12_gram928_run0Rows.map Grid.ofRows
private theorem box17503_12_gram928_run0_eq : (box17503_12_gram927_left.bind (run row17503Orientation.signs 8 0x619464a96052a94191a850a8a09882a5718387a1a081)) = box17503_12_gram928_run0 := by decide +kernel

private def box17503_12_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram928_run0.bind (run row17503Orientation.signs 3 0x619464a96052))).map Grid.toRows)
private def box17503_12_gram928_run8 : Option (Grid 11) := box17503_12_gram928_run8Rows.map Grid.ofRows
private theorem box17503_12_gram928_run8_eq : (box17503_12_gram928_run0.bind (run row17503Orientation.signs 3 0x619464a96052)) = box17503_12_gram928_run8 := by decide +kernel

private theorem box17503_12_gram928_run : box17503_12_gram927_left.bind (run row17503Orientation.signs 11 0x619464a96052a94191a850a8a09882a5718387a1a081) = box17503_12_gram928_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a96052a94191a850a8a09882a5718387a1a081 box17503_12_gram928_run0_eq (box17503_12_gram928_run8_eq)

private def box17503_12_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram928_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram928_left : Option (Grid 11) := box17503_12_gram928_leftRows.map Grid.ofRows
private theorem box17503_12_gram928_left_eq : splitChild? row17503Orientation.signs box17503_12_gram928_run8 0 0 1 8 (115346340908974) false = box17503_12_gram928_left := by decide +kernel

private def box17503_12_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram928_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram928_right : Option (Grid 11) := box17503_12_gram928_rightRows.map Grid.ofRows
private theorem box17503_12_gram928_right_eq : splitChild? row17503Orientation.signs box17503_12_gram928_run8 0 0 1 8 (115346340908974) true = box17503_12_gram928_right := by decide +kernel

private def box17503_12_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram928_left.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198a09895a384a1a3819081408186718031))).map Grid.toRows)
private def box17503_12_gram929_run0 : Option (Grid 11) := box17503_12_gram929_run0Rows.map Grid.ofRows
private theorem box17503_12_gram929_run0_eq : (box17503_12_gram928_left.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198a09895a384a1a3819081408186718031)) = box17503_12_gram929_run0 := by decide +kernel

private def box17503_12_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram929_run0.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198))).map Grid.toRows)
private def box17503_12_gram929_run8 : Option (Grid 11) := box17503_12_gram929_run8Rows.map Grid.ofRows
private theorem box17503_12_gram929_run8_eq : (box17503_12_gram929_run0.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198)) = box17503_12_gram929_run8 := by decide +kernel

private def box17503_12_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram929_run8.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081))).map Grid.toRows)
private def box17503_12_gram929_run16 : Option (Grid 11) := box17503_12_gram929_run16Rows.map Grid.ofRows
private theorem box17503_12_gram929_run16_eq : (box17503_12_gram929_run8.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081)) = box17503_12_gram929_run16 := by decide +kernel

private def box17503_12_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram929_run16.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8))).map Grid.toRows)
private def box17503_12_gram929_run24 : Option (Grid 11) := box17503_12_gram929_run24Rows.map Grid.ofRows
private theorem box17503_12_gram929_run24_eq : (box17503_12_gram929_run16.bind (run row17503Orientation.signs 8 0x806486926092608290526052928186718271726121808240612050a8)) = box17503_12_gram929_run24 := by decide +kernel

private def box17503_12_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram929_run24.bind (run row17503Orientation.signs 6 0x806486926092608290526052))).map Grid.toRows)
private def box17503_12_gram929_run32 : Option (Grid 11) := box17503_12_gram929_run32Rows.map Grid.ofRows
private theorem box17503_12_gram929_run32_eq : (box17503_12_gram929_run24.bind (run row17503Orientation.signs 6 0x806486926092608290526052)) = box17503_12_gram929_run32 := by decide +kernel

private theorem box17503_12_gram929_run : box17503_12_gram928_left.bind (run row17503Orientation.signs 38 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198a09895a384a1a3819081408186718031) = box17503_12_gram929_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198a09895a384a1a3819081408186718031 box17503_12_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198 box17503_12_gram929_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081 box17503_12_gram929_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x806486926092608290526052928186718271726121808240612050a8 box17503_12_gram929_run24_eq (box17503_12_gram929_run32_eq))))

def box17503_12_gram929 : Tree 11 := .close 38 0x806486926092608290526052928186718271726121808240612050a8429661946592605292a142a1a0814081a251425184906480218051a850a85198a09895a384a1a3819081408186718031
private theorem box17503_12_gram929_checked : box17503_12_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram928_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram929_run (by decide +kernel)

private def box17503_12_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram928_right.bind (run row17503Orientation.signs 8 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a3718387a184a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_12_gram930_run0 : Option (Grid 11) := box17503_12_gram930_run0Rows.map Grid.ofRows
private theorem box17503_12_gram930_run0_eq : (box17503_12_gram928_right.bind (run row17503Orientation.signs 8 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a3718387a184a1a981a3819381a08190818031)) = box17503_12_gram930_run0 := by decide +kernel

private def box17503_12_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram930_run0.bind (run row17503Orientation.signs 8 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a37183))).map Grid.toRows)
private def box17503_12_gram930_run8 : Option (Grid 11) := box17503_12_gram930_run8Rows.map Grid.ofRows
private theorem box17503_12_gram930_run8_eq : (box17503_12_gram930_run0.bind (run row17503Orientation.signs 8 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a37183)) = box17503_12_gram930_run8 := by decide +kernel

private def box17503_12_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram930_run8.bind (run row17503Orientation.signs 8 0x9062605292a1657161946084615275a140818671849021802150))).map Grid.toRows)
private def box17503_12_gram930_run16 : Option (Grid 11) := box17503_12_gram930_run16Rows.map Grid.ofRows
private theorem box17503_12_gram930_run16_eq : (box17503_12_gram930_run8.bind (run row17503Orientation.signs 8 0x9062605292a1657161946084615275a140818671849021802150)) = box17503_12_gram930_run16 := by decide +kernel

private def box17503_12_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram930_run16.bind (run row17503Orientation.signs 5 0x9062605292a165716194))).map Grid.toRows)
private def box17503_12_gram930_run24 : Option (Grid 11) := box17503_12_gram930_run24Rows.map Grid.ofRows
private theorem box17503_12_gram930_run24_eq : (box17503_12_gram930_run16.bind (run row17503Orientation.signs 5 0x9062605292a165716194)) = box17503_12_gram930_run24 := by decide +kernel

private theorem box17503_12_gram930_run : box17503_12_gram928_right.bind (run row17503Orientation.signs 29 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a3718387a184a1a981a3819381a08190818031) = box17503_12_gram930_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a3718387a184a1a981a3819381a08190818031 box17503_12_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a37183 box17503_12_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a1657161946084615275a140818671849021802150 box17503_12_gram930_run16_eq (box17503_12_gram930_run24_eq)))

def box17503_12_gram930 : Tree 11 := .close 29 0x9062605292a1657161946084615275a14081867184902180215064a975a851a850a85198a09895a3718387a184a1a981a3819381a08190818031
private theorem box17503_12_gram930_checked : box17503_12_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram928_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram930_run (by decide +kernel)

def box17503_12_gram928 : Tree 11 := .split 11 0x619464a96052a94191a850a8a09882a5718387a1a081 1 8 (115346340908974) box17503_12_gram929 box17503_12_gram930
private theorem box17503_12_gram928_checked : box17503_12_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram927_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram928_run box17503_12_gram928_left_eq box17503_12_gram928_right_eq box17503_12_gram929_checked box17503_12_gram930_checked

private def box17503_12_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram927_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram931_run0 : Option (Grid 11) := box17503_12_gram931_run0Rows.map Grid.ofRows
private theorem box17503_12_gram931_run0_eq : (box17503_12_gram927_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram931_run0 := by decide +kernel

private theorem box17503_12_gram931_run : box17503_12_gram927_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram931_run0 :=
  box17503_12_gram931_run0_eq

private def box17503_12_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram931_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram931_left : Option (Grid 11) := box17503_12_gram931_leftRows.map Grid.ofRows
private theorem box17503_12_gram931_left_eq : splitChild? row17503Orientation.signs box17503_12_gram931_run0 0 0 1 8 (115346340908974) false = box17503_12_gram931_left := by decide +kernel

private def box17503_12_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram931_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram931_right : Option (Grid 11) := box17503_12_gram931_rightRows.map Grid.ofRows
private theorem box17503_12_gram931_right_eq : splitChild? row17503Orientation.signs box17503_12_gram931_run0 0 0 1 8 (115346340908974) true = box17503_12_gram931_right := by decide +kernel

private def box17503_12_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram931_left.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031))).map Grid.toRows)
private def box17503_12_gram932_run0 : Option (Grid 11) := box17503_12_gram932_run0Rows.map Grid.ofRows
private theorem box17503_12_gram932_run0_eq : (box17503_12_gram931_left.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031)) = box17503_12_gram932_run0 := by decide +kernel

private def box17503_12_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram932_run0.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a980))).map Grid.toRows)
private def box17503_12_gram932_run8 : Option (Grid 11) := box17503_12_gram932_run8Rows.map Grid.ofRows
private theorem box17503_12_gram932_run8_eq : (box17503_12_gram932_run0.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a980)) = box17503_12_gram932_run8 := by decide +kernel

private def box17503_12_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram932_run8.bind (run row17503Orientation.signs 4 0x109891a490a29052))).map Grid.toRows)
private def box17503_12_gram932_run16 : Option (Grid 11) := box17503_12_gram932_run16Rows.map Grid.ofRows
private theorem box17503_12_gram932_run16_eq : (box17503_12_gram932_run8.bind (run row17503Orientation.signs 4 0x109891a490a29052)) = box17503_12_gram932_run16 := by decide +kernel

private theorem box17503_12_gram932_run : box17503_12_gram931_left.bind (run row17503Orientation.signs 20 0x109891a490a2905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031) = box17503_12_gram932_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x109891a490a2905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031 box17503_12_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x109891a490a2905292a1a920a285905292a1a25182a0a980 box17503_12_gram932_run8_eq (box17503_12_gram932_run16_eq))

def box17503_12_gram932 : Tree 11 := .close 20 0x109891a490a2905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031
private theorem box17503_12_gram932_checked : box17503_12_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram931_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram932_run (by decide +kernel)

private def box17503_12_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram931_right.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3718387a184a1a981a381938190818031))).map Grid.toRows)
private def box17503_12_gram933_run0 : Option (Grid 11) := box17503_12_gram933_run0Rows.map Grid.ofRows
private theorem box17503_12_gram933_run0_eq : (box17503_12_gram931_right.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3718387a184a1a981a381938190818031)) = box17503_12_gram933_run0 := by decide +kernel

private def box17503_12_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram933_run0.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3))).map Grid.toRows)
private def box17503_12_gram933_run8 : Option (Grid 11) := box17503_12_gram933_run8Rows.map Grid.ofRows
private theorem box17503_12_gram933_run8_eq : (box17503_12_gram933_run0.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3)) = box17503_12_gram933_run8 := by decide +kernel

private def box17503_12_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram933_run8.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a193814381))).map Grid.toRows)
private def box17503_12_gram933_run16 : Option (Grid 11) := box17503_12_gram933_run16Rows.map Grid.ofRows
private theorem box17503_12_gram933_run16_eq : (box17503_12_gram933_run8.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a193814381)) = box17503_12_gram933_run16 := by decide +kernel

private def box17503_12_gram933_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram933_run16.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1))).map Grid.toRows)
private def box17503_12_gram933_run24 : Option (Grid 11) := box17503_12_gram933_run24Rows.map Grid.ofRows
private theorem box17503_12_gram933_run24_eq : (box17503_12_gram933_run16.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1)) = box17503_12_gram933_run24 := by decide +kernel

private def box17503_12_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram933_run24.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a2856052))).map Grid.toRows)
private def box17503_12_gram933_run32 : Option (Grid 11) := box17503_12_gram933_run32Rows.map Grid.ofRows
private theorem box17503_12_gram933_run32_eq : (box17503_12_gram933_run24.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a2856052)) = box17503_12_gram933_run32 := by decide +kernel

private def box17503_12_gram933_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram933_run32.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285))).map Grid.toRows)
private def box17503_12_gram933_run40 : Option (Grid 11) := box17503_12_gram933_run40Rows.map Grid.ofRows
private theorem box17503_12_gram933_run40_eq : (box17503_12_gram933_run32.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285)) = box17503_12_gram933_run40 := by decide +kernel

private def box17503_12_gram933_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram933_run40.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a18671))).map Grid.toRows)
private def box17503_12_gram933_run48 : Option (Grid 11) := box17503_12_gram933_run48Rows.map Grid.ofRows
private theorem box17503_12_gram933_run48_eq : (box17503_12_gram933_run40.bind (run row17503Orientation.signs 8 0x609490a260926482a0529052605292a142a18671)) = box17503_12_gram933_run48 := by decide +kernel

private def box17503_12_gram933_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram933_run48.bind (run row17503Orientation.signs 2 0x609490a2))).map Grid.toRows)
private def box17503_12_gram933_run56 : Option (Grid 11) := box17503_12_gram933_run56Rows.map Grid.ofRows
private theorem box17503_12_gram933_run56_eq : (box17503_12_gram933_run48.bind (run row17503Orientation.signs 2 0x609490a2)) = box17503_12_gram933_run56 := by decide +kernel

private theorem box17503_12_gram933_run : box17503_12_gram931_right.bind (run row17503Orientation.signs 58 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3718387a184a1a981a381938190818031) = box17503_12_gram933_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3718387a184a1a981a381938190818031 box17503_12_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3 box17503_12_gram933_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a193814381 box17503_12_gram933_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1 box17503_12_gram933_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a2856052 box17503_12_gram933_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285 box17503_12_gram933_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x609490a260926482a0529052605292a142a18671 box17503_12_gram933_run48_eq (box17503_12_gram933_run56_eq)))))))

def box17503_12_gram933 : Tree 11 := .close 58 0x609490a260926482a0529052605292a142a186716571a27172612180824061204296a285619492a1425182a021a06480a285605275a1867182a050a851986194954354a1a081a04164a95198954354a1938143814081a94175a853a891a851a8519895a3718387a184a1a981a381938190818031
private theorem box17503_12_gram933_checked : box17503_12_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram931_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram933_run (by decide +kernel)

def box17503_12_gram931 : Tree 11 := .split 1 0xa041 1 8 (115346340908974) box17503_12_gram932 box17503_12_gram933
private theorem box17503_12_gram931_checked : box17503_12_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram927_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram931_run box17503_12_gram931_left_eq box17503_12_gram931_right_eq box17503_12_gram932_checked box17503_12_gram933_checked

def box17503_12_gram927 : Tree 11 := .split 11 0x50434381849054a1908153a891a851a891a451a4a381 8 10 (-137670265682879) box17503_12_gram928 box17503_12_gram931
private theorem box17503_12_gram927_checked : box17503_12_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram919_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram927_run box17503_12_gram927_left_eq box17503_12_gram927_right_eq box17503_12_gram928_checked box17503_12_gram931_checked

def box17503_12_gram919 : Tree 11 := .split 5 0x90319381a08140818031 1 10 (137670265682877) box17503_12_gram920 box17503_12_gram927
private theorem box17503_12_gram919_checked : box17503_12_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram918_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram919_run box17503_12_gram919_left_eq box17503_12_gram919_right_eq box17503_12_gram920_checked box17503_12_gram927_checked

private def box17503_12_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram918_right.bind (run row17503Orientation.signs 7 0x903175a891a8718387a193818031))).map Grid.toRows)
private def box17503_12_gram934_run0 : Option (Grid 11) := box17503_12_gram934_run0Rows.map Grid.ofRows
private theorem box17503_12_gram934_run0_eq : (box17503_12_gram918_right.bind (run row17503Orientation.signs 7 0x903175a891a8718387a193818031)) = box17503_12_gram934_run0 := by decide +kernel

private theorem box17503_12_gram934_run : box17503_12_gram918_right.bind (run row17503Orientation.signs 7 0x903175a891a8718387a193818031) = box17503_12_gram934_run0 :=
  box17503_12_gram934_run0_eq

private def box17503_12_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram934_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram934_left : Option (Grid 11) := box17503_12_gram934_leftRows.map Grid.ofRows
private theorem box17503_12_gram934_left_eq : splitChild? row17503Orientation.signs box17503_12_gram934_run0 0 0 1 10 (137670265682877) false = box17503_12_gram934_left := by decide +kernel

private def box17503_12_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram934_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram934_right : Option (Grid 11) := box17503_12_gram934_rightRows.map Grid.ofRows
private theorem box17503_12_gram934_right_eq : splitChild? row17503Orientation.signs box17503_12_gram934_run0 0 0 1 10 (137670265682877) true = box17503_12_gram934_right := by decide +kernel

private def box17503_12_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram934_left.bind (run row17503Orientation.signs 5 0x4031438197a1a371a941))).map Grid.toRows)
private def box17503_12_gram935_run0 : Option (Grid 11) := box17503_12_gram935_run0Rows.map Grid.ofRows
private theorem box17503_12_gram935_run0_eq : (box17503_12_gram934_left.bind (run row17503Orientation.signs 5 0x4031438197a1a371a941)) = box17503_12_gram935_run0 := by decide +kernel

private theorem box17503_12_gram935_run : box17503_12_gram934_left.bind (run row17503Orientation.signs 5 0x4031438197a1a371a941) = box17503_12_gram935_run0 :=
  box17503_12_gram935_run0_eq

private def box17503_12_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram935_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram935_left : Option (Grid 11) := box17503_12_gram935_leftRows.map Grid.ofRows
private theorem box17503_12_gram935_left_eq : splitChild? row17503Orientation.signs box17503_12_gram935_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram935_left := by decide +kernel

private def box17503_12_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram935_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram935_right : Option (Grid 11) := box17503_12_gram935_rightRows.map Grid.ofRows
private theorem box17503_12_gram935_right_eq : splitChild? row17503Orientation.signs box17503_12_gram935_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram935_right := by decide +kernel

private def box17503_12_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram935_left.bind (run row17503Orientation.signs 8 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381a371a94153a891a851a8718387a184a1))).map Grid.toRows)
private def box17503_12_gram936_run0 : Option (Grid 11) := box17503_12_gram936_run0Rows.map Grid.ofRows
private theorem box17503_12_gram936_run0_eq : (box17503_12_gram935_left.bind (run row17503Orientation.signs 8 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381a371a94153a891a851a8718387a184a1)) = box17503_12_gram936_run0 := by decide +kernel

private def box17503_12_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram936_run0.bind (run row17503Orientation.signs 8 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381))).map Grid.toRows)
private def box17503_12_gram936_run8 : Option (Grid 11) := box17503_12_gram936_run8Rows.map Grid.ofRows
private theorem box17503_12_gram936_run8_eq : (box17503_12_gram936_run0.bind (run row17503Orientation.signs 8 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381)) = box17503_12_gram936_run8 := by decide +kernel

private def box17503_12_gram936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram936_run8.bind (run row17503Orientation.signs 8 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1))).map Grid.toRows)
private def box17503_12_gram936_run16 : Option (Grid 11) := box17503_12_gram936_run16Rows.map Grid.ofRows
private theorem box17503_12_gram936_run16_eq : (box17503_12_gram936_run8.bind (run row17503Orientation.signs 8 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1)) = box17503_12_gram936_run16 := by decide +kernel

private def box17503_12_gram936_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram936_run16.bind (run row17503Orientation.signs 8 0x6180863061308610631060846152605286716571638061206194605265716480))).map Grid.toRows)
private def box17503_12_gram936_run24 : Option (Grid 11) := box17503_12_gram936_run24Rows.map Grid.ofRows
private theorem box17503_12_gram936_run24_eq : (box17503_12_gram936_run16.bind (run row17503Orientation.signs 8 0x6180863061308610631060846152605286716571638061206194605265716480)) = box17503_12_gram936_run24 := by decide +kernel

private def box17503_12_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram936_run24.bind (run row17503Orientation.signs 8 0x61808630613086106310608461526052))).map Grid.toRows)
private def box17503_12_gram936_run32 : Option (Grid 11) := box17503_12_gram936_run32Rows.map Grid.ofRows
private theorem box17503_12_gram936_run32_eq : (box17503_12_gram936_run24.bind (run row17503Orientation.signs 8 0x61808630613086106310608461526052)) = box17503_12_gram936_run32 := by decide +kernel

private theorem box17503_12_gram936_run : box17503_12_gram935_left.bind (run row17503Orientation.signs 40 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381a371a94153a891a851a8718387a184a1) = box17503_12_gram936_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381a371a94153a891a851a8718387a184a1 box17503_12_gram936_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381 box17503_12_gram936_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1 box17503_12_gram936_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x6180863061308610631060846152605286716571638061206194605265716480 box17503_12_gram936_run24_eq (box17503_12_gram936_run32_eq))))

def box17503_12_gram936 : Tree 11 := .close 40 0x618086306130861063106084615260528671657163806120619460526571648061206052867165716194504375a154a1403164a961a953a8519895a393814381a371a94153a891a851a8718387a184a1
private theorem box17503_12_gram936_checked : box17503_12_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram935_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram936_run (by decide +kernel)

private def box17503_12_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram935_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8))).map Grid.toRows)
private def box17503_12_gram937_run0 : Option (Grid 11) := box17503_12_gram937_run0Rows.map Grid.ofRows
private theorem box17503_12_gram937_run0_eq : (box17503_12_gram935_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8)) = box17503_12_gram937_run0 := by decide +kernel

private theorem box17503_12_gram937_run : box17503_12_gram935_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8) = box17503_12_gram937_run0 :=
  box17503_12_gram937_run0_eq

private def box17503_12_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram937_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram937_left : Option (Grid 11) := box17503_12_gram937_leftRows.map Grid.ofRows
private theorem box17503_12_gram937_left_eq : splitChild? row17503Orientation.signs box17503_12_gram937_run0 0 0 1 8 (139477666303064) false = box17503_12_gram937_left := by decide +kernel

private def box17503_12_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram937_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram937_right : Option (Grid 11) := box17503_12_gram937_rightRows.map Grid.ofRows
private theorem box17503_12_gram937_right_eq : splitChild? row17503Orientation.signs box17503_12_gram937_run0 0 0 1 8 (139477666303064) true = box17503_12_gram937_right := by decide +kernel

private def box17503_12_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram937_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a251215050a8a081a04175a1408151a8519895a384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram938_run0 : Option (Grid 11) := box17503_12_gram938_run0Rows.map Grid.ofRows
private theorem box17503_12_gram938_run0_eq : (box17503_12_gram937_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a251215050a8a081a04175a1408151a8519895a384a1a38193818031)) = box17503_12_gram938_run0 := by decide +kernel

private def box17503_12_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram938_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a251215050a8a081a04175a1))).map Grid.toRows)
private def box17503_12_gram938_run8 : Option (Grid 11) := box17503_12_gram938_run8Rows.map Grid.ofRows
private theorem box17503_12_gram938_run8_eq : (box17503_12_gram938_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a251215050a8a081a04175a1)) = box17503_12_gram938_run8 := by decide +kernel

private def box17503_12_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram938_run8.bind (run row17503Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box17503_12_gram938_run16 : Option (Grid 11) := box17503_12_gram938_run16Rows.map Grid.ofRows
private theorem box17503_12_gram938_run16_eq : (box17503_12_gram938_run8.bind (run row17503Orientation.signs 1 0x21a0)) = box17503_12_gram938_run16 := by decide +kernel

private theorem box17503_12_gram938_run : box17503_12_gram937_left.bind (run row17503Orientation.signs 17 0x21a0a28582a0a251215050a8a081a04175a1408151a8519895a384a1a38193818031) = box17503_12_gram938_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a0a28582a0a251215050a8a081a04175a1408151a8519895a384a1a38193818031 box17503_12_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a0a28582a0a251215050a8a081a04175a1 box17503_12_gram938_run8_eq (box17503_12_gram938_run16_eq))

private def box17503_12_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram938_run16 0 0 8 10 (-131456694272338) false).map Grid.toRows)
private def box17503_12_gram938_left : Option (Grid 11) := box17503_12_gram938_leftRows.map Grid.ofRows
private theorem box17503_12_gram938_left_eq : splitChild? row17503Orientation.signs box17503_12_gram938_run16 0 0 8 10 (-131456694272338) false = box17503_12_gram938_left := by decide +kernel

private def box17503_12_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram938_run16 0 0 8 10 (-131456694272338) true).map Grid.toRows)
private def box17503_12_gram938_right : Option (Grid 11) := box17503_12_gram938_rightRows.map Grid.ofRows
private theorem box17503_12_gram938_right_eq : splitChild? row17503Orientation.signs box17503_12_gram938_run16 0 0 8 10 (-131456694272338) true = box17503_12_gram938_right := by decide +kernel

private def box17503_12_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram938_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a192a19381a2517251a941218091a851a882a5718387a1))).map Grid.toRows)
private def box17503_12_gram939_run0 : Option (Grid 11) := box17503_12_gram939_run0Rows.map Grid.ofRows
private theorem box17503_12_gram939_run0_eq : (box17503_12_gram938_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a192a19381a2517251a941218091a851a882a5718387a1)) = box17503_12_gram939_run0 := by decide +kernel

private def box17503_12_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram939_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a192a19381a251))).map Grid.toRows)
private def box17503_12_gram939_run8 : Option (Grid 11) := box17503_12_gram939_run8Rows.map Grid.ofRows
private theorem box17503_12_gram939_run8_eq : (box17503_12_gram939_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a192a19381a251)) = box17503_12_gram939_run8 := by decide +kernel

private theorem box17503_12_gram939_run : box17503_12_gram938_left.bind (run row17503Orientation.signs 16 0x321032a921a9927697a192a19381a2517251a941218091a851a882a5718387a1) = box17503_12_gram939_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a192a19381a2517251a941218091a851a882a5718387a1 box17503_12_gram939_run0_eq (box17503_12_gram939_run8_eq)

def box17503_12_gram939 : Tree 11 := .close 16 0x321032a921a9927697a192a19381a2517251a941218091a851a882a5718387a1
private theorem box17503_12_gram939_checked : box17503_12_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram938_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram939_run (by decide +kernel)

private def box17503_12_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram938_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a053a891a851a8a28584a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram940_run0 : Option (Grid 11) := box17503_12_gram940_run0Rows.map Grid.ofRows
private theorem box17503_12_gram940_run0_eq : (box17503_12_gram938_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a053a891a851a8a28584a1a381a08182a0)) = box17503_12_gram940_run0 := by decide +kernel

private def box17503_12_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram940_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a0))).map Grid.toRows)
private def box17503_12_gram940_run8 : Option (Grid 11) := box17503_12_gram940_run8Rows.map Grid.ofRows
private theorem box17503_12_gram940_run8_eq : (box17503_12_gram940_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a0)) = box17503_12_gram940_run8 := by decide +kernel

private def box17503_12_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram940_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a1))).map Grid.toRows)
private def box17503_12_gram940_run16 : Option (Grid 11) := box17503_12_gram940_run16Rows.map Grid.ofRows
private theorem box17503_12_gram940_run16_eq : (box17503_12_gram940_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a1)) = box17503_12_gram940_run16 := by decide +kernel

private def box17503_12_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram940_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172512180))).map Grid.toRows)
private def box17503_12_gram940_run24 : Option (Grid 11) := box17503_12_gram940_run24Rows.map Grid.ofRows
private theorem box17503_12_gram940_run24_eq : (box17503_12_gram940_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172512180)) = box17503_12_gram940_run24 := by decide +kernel

private def box17503_12_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram940_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_12_gram940_run32 : Option (Grid 11) := box17503_12_gram940_run32Rows.map Grid.ofRows
private theorem box17503_12_gram940_run32_eq : (box17503_12_gram940_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_12_gram940_run32 := by decide +kernel

private theorem box17503_12_gram940_run : box17503_12_gram938_right.bind (run row17503Orientation.signs 33 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a053a891a851a8a28584a1a381a08182a0) = box17503_12_gram940_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a053a891a851a8a28584a1a381a08182a0 box17503_12_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a0 box17503_12_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a1 box17503_12_gram940_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194645391a26592637292a172512180 box17503_12_gram940_run24_eq (box17503_12_gram940_run32_eq))))

def box17503_12_gram940 : Tree 11 := .close 33 0x21766194645391a26592637292a1725121806120321032a972969276a285605275a154a192a1938143817251a94182a021a053a891a851a8a28584a1a381a08182a0
private theorem box17503_12_gram940_checked : box17503_12_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram938_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram940_run (by decide +kernel)

def box17503_12_gram938 : Tree 11 := .split 17 0x21a0a28582a0a251215050a8a081a04175a1408151a8519895a384a1a38193818031 8 10 (-131456694272338) box17503_12_gram939 box17503_12_gram940
private theorem box17503_12_gram938_checked : box17503_12_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram937_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram938_run box17503_12_gram938_left_eq box17503_12_gram938_right_eq box17503_12_gram939_checked box17503_12_gram940_checked

private def box17503_12_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram937_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031))).map Grid.toRows)
private def box17503_12_gram941_run0 : Option (Grid 11) := box17503_12_gram941_run0Rows.map Grid.ofRows
private theorem box17503_12_gram941_run0_eq : (box17503_12_gram937_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031)) = box17503_12_gram941_run0 := by decide +kernel

private def box17503_12_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram941_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3))).map Grid.toRows)
private def box17503_12_gram941_run8 : Option (Grid 11) := box17503_12_gram941_run8Rows.map Grid.ofRows
private theorem box17503_12_gram941_run8_eq : (box17503_12_gram941_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3)) = box17503_12_gram941_run8 := by decide +kernel

private def box17503_12_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram941_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381))).map Grid.toRows)
private def box17503_12_gram941_run16 : Option (Grid 11) := box17503_12_gram941_run16Rows.map Grid.ofRows
private theorem box17503_12_gram941_run16_eq : (box17503_12_gram941_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381)) = box17503_12_gram941_run16 := by decide +kernel

private def box17503_12_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram941_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a9))).map Grid.toRows)
private def box17503_12_gram941_run24 : Option (Grid 11) := box17503_12_gram941_run24Rows.map Grid.ofRows
private theorem box17503_12_gram941_run24_eq : (box17503_12_gram941_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a9)) = box17503_12_gram941_run24 := by decide +kernel

private def box17503_12_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram941_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a25186902150612050989276))).map Grid.toRows)
private def box17503_12_gram941_run32 : Option (Grid 11) := box17503_12_gram941_run32Rows.map Grid.ofRows
private theorem box17503_12_gram941_run32_eq : (box17503_12_gram941_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a25186902150612050989276)) = box17503_12_gram941_run32 := by decide +kernel

private def box17503_12_gram941_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram941_run32.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_12_gram941_run40 : Option (Grid 11) := box17503_12_gram941_run40Rows.map Grid.ofRows
private theorem box17503_12_gram941_run40_eq : (box17503_12_gram941_run32.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_12_gram941_run40 := by decide +kernel

private theorem box17503_12_gram941_run : box17503_12_gram937_right.bind (run row17503Orientation.signs 43 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031) = box17503_12_gram941_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031 box17503_12_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3 box17503_12_gram941_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381 box17503_12_gram941_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a9 box17503_12_gram941_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a160816571a25186902150612050989276 box17503_12_gram941_run32_eq (box17503_12_gram941_run40_eq)))))

def box17503_12_gram941 : Tree 11 := .close 43 0x9062605292a160816571a2518690215061205098927690766052657172515198619475a164a961a995a85198954397a154a193814381a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031
private theorem box17503_12_gram941_checked : box17503_12_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram937_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram941_run (by decide +kernel)

def box17503_12_gram937 : Tree 11 := .split 4 0x504354a153a851a8 1 8 (139477666303064) box17503_12_gram938 box17503_12_gram941
private theorem box17503_12_gram937_checked : box17503_12_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram935_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram937_run box17503_12_gram937_left_eq box17503_12_gram937_right_eq box17503_12_gram938_checked box17503_12_gram941_checked

def box17503_12_gram935 : Tree 11 := .split 5 0x4031438197a1a371a941 8 10 (-137670265682879) box17503_12_gram936 box17503_12_gram937
private theorem box17503_12_gram935_checked : box17503_12_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram934_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram935_run box17503_12_gram935_left_eq box17503_12_gram935_right_eq box17503_12_gram936_checked box17503_12_gram937_checked

private def box17503_12_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram934_right.bind (run row17503Orientation.signs 8 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a891a4718387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_12_gram942_run0 : Option (Grid 11) := box17503_12_gram942_run0Rows.map Grid.ofRows
private theorem box17503_12_gram942_run0_eq : (box17503_12_gram934_right.bind (run row17503Orientation.signs 8 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a891a4718387a184a140a1a081a371a031)) = box17503_12_gram942_run0 := by decide +kernel

private def box17503_12_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram942_run0.bind (run row17503Orientation.signs 8 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a8))).map Grid.toRows)
private def box17503_12_gram942_run8 : Option (Grid 11) := box17503_12_gram942_run8Rows.map Grid.ofRows
private theorem box17503_12_gram942_run8_eq : (box17503_12_gram942_run0.bind (run row17503Orientation.signs 8 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a8)) = box17503_12_gram942_run8 := by decide +kernel

private def box17503_12_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram942_run8.bind (run row17503Orientation.signs 8 0x504354a18671519861944381849064a961a9))).map Grid.toRows)
private def box17503_12_gram942_run16 : Option (Grid 11) := box17503_12_gram942_run16Rows.map Grid.ofRows
private theorem box17503_12_gram942_run16_eq : (box17503_12_gram942_run8.bind (run row17503Orientation.signs 8 0x504354a18671519861944381849064a961a9)) = box17503_12_gram942_run16 := by decide +kernel

private def box17503_12_gram942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram942_run16.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_12_gram942_run24 : Option (Grid 11) := box17503_12_gram942_run24Rows.map Grid.ofRows
private theorem box17503_12_gram942_run24_eq : (box17503_12_gram942_run16.bind (run row17503Orientation.signs 1 0x5043)) = box17503_12_gram942_run24 := by decide +kernel

private theorem box17503_12_gram942_run : box17503_12_gram934_right.bind (run row17503Orientation.signs 25 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a891a4718387a184a140a1a081a371a031) = box17503_12_gram942_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a891a4718387a184a140a1a081a371a031 box17503_12_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a8 box17503_12_gram942_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x504354a18671519861944381849064a961a9 box17503_12_gram942_run16_eq (box17503_12_gram942_run24_eq)))

private def box17503_12_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram942_run24 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram942_left : Option (Grid 11) := box17503_12_gram942_leftRows.map Grid.ofRows
private theorem box17503_12_gram942_left_eq : splitChild? row17503Orientation.signs box17503_12_gram942_run24 0 0 8 10 (-137670265682879) false = box17503_12_gram942_left := by decide +kernel

private def box17503_12_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram942_run24 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram942_right : Option (Grid 11) := box17503_12_gram942_rightRows.map Grid.ofRows
private theorem box17503_12_gram942_right_eq : splitChild? row17503Orientation.signs box17503_12_gram942_run24 0 0 8 10 (-137670265682879) true = box17503_12_gram942_right := by decide +kernel

private def box17503_12_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram942_left.bind (run row17503Orientation.signs 8 0x8630861063106194608460528671657164a961a975a891a851a850a8a09887a184a1a981a081))).map Grid.toRows)
private def box17503_12_gram943_run0 : Option (Grid 11) := box17503_12_gram943_run0Rows.map Grid.ofRows
private theorem box17503_12_gram943_run0_eq : (box17503_12_gram942_left.bind (run row17503Orientation.signs 8 0x8630861063106194608460528671657164a961a975a891a851a850a8a09887a184a1a981a081)) = box17503_12_gram943_run0 := by decide +kernel

private def box17503_12_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram943_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608460528671657164a961a975a8))).map Grid.toRows)
private def box17503_12_gram943_run8 : Option (Grid 11) := box17503_12_gram943_run8Rows.map Grid.ofRows
private theorem box17503_12_gram943_run8_eq : (box17503_12_gram943_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608460528671657164a961a975a8)) = box17503_12_gram943_run8 := by decide +kernel

private def box17503_12_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram943_run8.bind (run row17503Orientation.signs 3 0x863086106310))).map Grid.toRows)
private def box17503_12_gram943_run16 : Option (Grid 11) := box17503_12_gram943_run16Rows.map Grid.ofRows
private theorem box17503_12_gram943_run16_eq : (box17503_12_gram943_run8.bind (run row17503Orientation.signs 3 0x863086106310)) = box17503_12_gram943_run16 := by decide +kernel

private theorem box17503_12_gram943_run : box17503_12_gram942_left.bind (run row17503Orientation.signs 19 0x8630861063106194608460528671657164a961a975a891a851a850a8a09887a184a1a981a081) = box17503_12_gram943_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8630861063106194608460528671657164a961a975a891a851a850a8a09887a184a1a981a081 box17503_12_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8630861063106194608460528671657164a961a975a8 box17503_12_gram943_run8_eq (box17503_12_gram943_run16_eq))

def box17503_12_gram943 : Tree 11 := .close 19 0x8630861063106194608460528671657164a961a975a891a851a850a8a09887a184a1a981a081
private theorem box17503_12_gram943_checked : box17503_12_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram942_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram943_run (by decide +kernel)

private def box17503_12_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram942_right.bind (run row17503Orientation.signs 8 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043605254a16571519875a195a853a850a8))).map Grid.toRows)
private def box17503_12_gram944_run0 : Option (Grid 11) := box17503_12_gram944_run0Rows.map Grid.ofRows
private theorem box17503_12_gram944_run0_eq : (box17503_12_gram942_right.bind (run row17503Orientation.signs 8 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043605254a16571519875a195a853a850a8)) = box17503_12_gram944_run0 := by decide +kernel

private def box17503_12_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram944_run0.bind (run row17503Orientation.signs 8 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043))).map Grid.toRows)
private def box17503_12_gram944_run8 : Option (Grid 11) := box17503_12_gram944_run8Rows.map Grid.ofRows
private theorem box17503_12_gram944_run8_eq : (box17503_12_gram944_run0.bind (run row17503Orientation.signs 8 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043)) = box17503_12_gram944_run8 := by decide +kernel

private def box17503_12_gram944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram944_run8.bind (run row17503Orientation.signs 8 0x605260816571869061305098619460849062605286716571637164806380612061946084))).map Grid.toRows)
private def box17503_12_gram944_run16 : Option (Grid 11) := box17503_12_gram944_run16Rows.map Grid.ofRows
private theorem box17503_12_gram944_run16_eq : (box17503_12_gram944_run8.bind (run row17503Orientation.signs 8 0x605260816571869061305098619460849062605286716571637164806380612061946084)) = box17503_12_gram944_run16 := by decide +kernel

private def box17503_12_gram944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram944_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613050986194608490626052))).map Grid.toRows)
private def box17503_12_gram944_run24 : Option (Grid 11) := box17503_12_gram944_run24Rows.map Grid.ofRows
private theorem box17503_12_gram944_run24_eq : (box17503_12_gram944_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613050986194608490626052)) = box17503_12_gram944_run24 := by decide +kernel

private def box17503_12_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram944_run24.bind (run row17503Orientation.signs 2 0x60526081))).map Grid.toRows)
private def box17503_12_gram944_run32 : Option (Grid 11) := box17503_12_gram944_run32Rows.map Grid.ofRows
private theorem box17503_12_gram944_run32_eq : (box17503_12_gram944_run24.bind (run row17503Orientation.signs 2 0x60526081)) = box17503_12_gram944_run32 := by decide +kernel

private theorem box17503_12_gram944_run : box17503_12_gram942_right.bind (run row17503Orientation.signs 34 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043605254a16571519875a195a853a850a8) = box17503_12_gram944_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043605254a16571519875a195a853a850a8 box17503_12_gram944_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043 box17503_12_gram944_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x605260816571869061305098619460849062605286716571637164806380612061946084 box17503_12_gram944_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x6052608165718690613050986194608490626052 box17503_12_gram944_run24_eq (box17503_12_gram944_run32_eq))))

def box17503_12_gram944 : Tree 11 := .close 34 0x60526081657186906130509861946084906260528671657163716480638061206194608460528671657164806194605264805043605254a16571519875a195a853a850a8
private theorem box17503_12_gram944_checked : box17503_12_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram942_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram944_run (by decide +kernel)

def box17503_12_gram942 : Tree 11 := .split 25 0x504354a18671519861944381849064a961a995a392a193819081a371a94153a891a891a4718387a184a140a1a081a371a031 8 10 (-137670265682879) box17503_12_gram943 box17503_12_gram944
private theorem box17503_12_gram942_checked : box17503_12_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram934_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram942_run box17503_12_gram942_left_eq box17503_12_gram942_right_eq box17503_12_gram943_checked box17503_12_gram944_checked

def box17503_12_gram934 : Tree 11 := .split 7 0x903175a891a8718387a193818031 1 10 (137670265682877) box17503_12_gram935 box17503_12_gram942
private theorem box17503_12_gram934_checked : box17503_12_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram918_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram934_run box17503_12_gram934_left_eq box17503_12_gram934_right_eq box17503_12_gram935_checked box17503_12_gram942_checked

def box17503_12_gram918 : Tree 11 := .split 4 0x91a882a5a28584a1 1 8 (127412003606019) box17503_12_gram919 box17503_12_gram934
theorem box17503_12_gram918_checked : box17503_12_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram917_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram918_run box17503_12_gram918_left_eq box17503_12_gram918_right_eq box17503_12_gram919_checked box17503_12_gram934_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
