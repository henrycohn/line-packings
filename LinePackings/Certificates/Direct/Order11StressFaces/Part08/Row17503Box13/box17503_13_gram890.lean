module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram856_right.bind (run row17503Orientation.signs 5 0x938191a891a4718387a1))).map Grid.toRows)
private def box17503_13_gram890_run0 : Option (Grid 11) := box17503_13_gram890_run0Rows.map Grid.ofRows
private theorem box17503_13_gram890_run0_eq : (box17503_13_gram856_right.bind (run row17503Orientation.signs 5 0x938191a891a4718387a1)) = box17503_13_gram890_run0 := by decide +kernel

private theorem box17503_13_gram890_run : box17503_13_gram856_right.bind (run row17503Orientation.signs 5 0x938191a891a4718387a1) = box17503_13_gram890_run0 :=
  box17503_13_gram890_run0_eq

private def box17503_13_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram890_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram890_left : Option (Grid 11) := box17503_13_gram890_leftRows.map Grid.ofRows
private theorem box17503_13_gram890_left_eq : splitChild? row17503Orientation.signs box17503_13_gram890_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram890_left := by decide +kernel

private def box17503_13_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram890_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram890_right : Option (Grid 11) := box17503_13_gram890_rightRows.map Grid.ofRows
private theorem box17503_13_gram890_right_eq : splitChild? row17503Orientation.signs box17503_13_gram890_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram890_right := by decide +kernel

private def box17503_13_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram890_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram891_run0 : Option (Grid 11) := box17503_13_gram891_run0Rows.map Grid.ofRows
private theorem box17503_13_gram891_run0_eq : (box17503_13_gram890_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram891_run0 := by decide +kernel

private theorem box17503_13_gram891_run : box17503_13_gram890_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram891_run0 :=
  box17503_13_gram891_run0_eq

def box17503_13_gram891 : Tree 11 := .close 1 0x91a8
private theorem box17503_13_gram891_checked : box17503_13_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram890_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram891_run (by decide +kernel)

private def box17503_13_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram890_right.bind (run row17503Orientation.signs 2 0x9031a285))).map Grid.toRows)
private def box17503_13_gram892_run0 : Option (Grid 11) := box17503_13_gram892_run0Rows.map Grid.ofRows
private theorem box17503_13_gram892_run0_eq : (box17503_13_gram890_right.bind (run row17503Orientation.signs 2 0x9031a285)) = box17503_13_gram892_run0 := by decide +kernel

private theorem box17503_13_gram892_run : box17503_13_gram890_right.bind (run row17503Orientation.signs 2 0x9031a285) = box17503_13_gram892_run0 :=
  box17503_13_gram892_run0_eq

private def box17503_13_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram892_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram892_left : Option (Grid 11) := box17503_13_gram892_leftRows.map Grid.ofRows
private theorem box17503_13_gram892_left_eq : splitChild? row17503Orientation.signs box17503_13_gram892_run0 0 0 1 8 (128102879811978) false = box17503_13_gram892_left := by decide +kernel

private def box17503_13_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram892_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram892_right : Option (Grid 11) := box17503_13_gram892_rightRows.map Grid.ofRows
private theorem box17503_13_gram892_right_eq : splitChild? row17503Orientation.signs box17503_13_gram892_run0 0 0 1 8 (128102879811978) true = box17503_13_gram892_right := by decide +kernel

private def box17503_13_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram892_left.bind (run row17503Orientation.signs 5 0x408184a1a08190818031))).map Grid.toRows)
private def box17503_13_gram893_run0 : Option (Grid 11) := box17503_13_gram893_run0Rows.map Grid.ofRows
private theorem box17503_13_gram893_run0_eq : (box17503_13_gram892_left.bind (run row17503Orientation.signs 5 0x408184a1a08190818031)) = box17503_13_gram893_run0 := by decide +kernel

private theorem box17503_13_gram893_run : box17503_13_gram892_left.bind (run row17503Orientation.signs 5 0x408184a1a08190818031) = box17503_13_gram893_run0 :=
  box17503_13_gram893_run0_eq

private def box17503_13_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram893_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram893_left : Option (Grid 11) := box17503_13_gram893_leftRows.map Grid.ofRows
private theorem box17503_13_gram893_left_eq : splitChild? row17503Orientation.signs box17503_13_gram893_run0 0 0 1 10 (138346814106349) false = box17503_13_gram893_left := by decide +kernel

private def box17503_13_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram893_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram893_right : Option (Grid 11) := box17503_13_gram893_rightRows.map Grid.ofRows
private theorem box17503_13_gram893_right_eq : splitChild? row17503Orientation.signs box17503_13_gram893_run0 0 0 1 10 (138346814106349) true = box17503_13_gram893_right := by decide +kernel

private def box17503_13_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram893_left.bind (run row17503Orientation.signs 5 0x619464a961a992a1a941))).map Grid.toRows)
private def box17503_13_gram894_run0 : Option (Grid 11) := box17503_13_gram894_run0Rows.map Grid.ofRows
private theorem box17503_13_gram894_run0_eq : (box17503_13_gram893_left.bind (run row17503Orientation.signs 5 0x619464a961a992a1a941)) = box17503_13_gram894_run0 := by decide +kernel

private theorem box17503_13_gram894_run : box17503_13_gram893_left.bind (run row17503Orientation.signs 5 0x619464a961a992a1a941) = box17503_13_gram894_run0 :=
  box17503_13_gram894_run0_eq

private def box17503_13_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram894_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram894_left : Option (Grid 11) := box17503_13_gram894_leftRows.map Grid.ofRows
private theorem box17503_13_gram894_left_eq : splitChild? row17503Orientation.signs box17503_13_gram894_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram894_left := by decide +kernel

private def box17503_13_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram894_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram894_right : Option (Grid 11) := box17503_13_gram894_rightRows.map Grid.ofRows
private theorem box17503_13_gram894_right_eq : splitChild? row17503Orientation.signs box17503_13_gram894_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram894_right := by decide +kernel

private def box17503_13_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram894_left.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a890a8a098718387a184a1a381a081a980))).map Grid.toRows)
private def box17503_13_gram895_run0 : Option (Grid 11) := box17503_13_gram895_run0Rows.map Grid.ofRows
private theorem box17503_13_gram895_run0_eq : (box17503_13_gram894_left.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a890a8a098718387a184a1a381a081a980)) = box17503_13_gram895_run0 := by decide +kernel

private def box17503_13_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram895_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a8))).map Grid.toRows)
private def box17503_13_gram895_run8 : Option (Grid 11) := box17503_13_gram895_run8Rows.map Grid.ofRows
private theorem box17503_13_gram895_run8_eq : (box17503_13_gram895_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a8)) = box17503_13_gram895_run8 := by decide +kernel

private def box17503_13_gram895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram895_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371))).map Grid.toRows)
private def box17503_13_gram895_run16 : Option (Grid 11) := box17503_13_gram895_run16Rows.map Grid.ofRows
private theorem box17503_13_gram895_run16_eq : (box17503_13_gram895_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371)) = box17503_13_gram895_run16 := by decide +kernel

private def box17503_13_gram895_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram895_run16.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a9))).map Grid.toRows)
private def box17503_13_gram895_run24 : Option (Grid 11) := box17503_13_gram895_run24Rows.map Grid.ofRows
private theorem box17503_13_gram895_run24_eq : (box17503_13_gram895_run16.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061a9)) = box17503_13_gram895_run24 := by decide +kernel

private theorem box17503_13_gram895_run : box17503_13_gram894_left.bind (run row17503Orientation.signs 32 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a890a8a098718387a184a1a381a081a980) = box17503_13_gram895_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a890a8a098718387a184a1a381a081a980 box17503_13_gram895_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a8 box17503_13_gram895_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371 box17503_13_gram895_run16_eq (box17503_13_gram895_run24_eq)))

def box17503_13_gram895 : Tree 11 := .close 32 0xa852a27182717261a2512180824061a951984296619495a342a140a19381a371a94192a042a021a064a953a891a851a890a8a098718387a184a1a381a081a980
private theorem box17503_13_gram895_checked : box17503_13_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram894_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram895_run (by decide +kernel)

private def box17503_13_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram894_right.bind (run row17503Orientation.signs 5 0x53a882a5a38595a853a8))).map Grid.toRows)
private def box17503_13_gram896_run0 : Option (Grid 11) := box17503_13_gram896_run0Rows.map Grid.ofRows
private theorem box17503_13_gram896_run0_eq : (box17503_13_gram894_right.bind (run row17503Orientation.signs 5 0x53a882a5a38595a853a8)) = box17503_13_gram896_run0 := by decide +kernel

private theorem box17503_13_gram896_run : box17503_13_gram894_right.bind (run row17503Orientation.signs 5 0x53a882a5a38595a853a8) = box17503_13_gram896_run0 :=
  box17503_13_gram896_run0_eq

private def box17503_13_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram896_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram896_left : Option (Grid 11) := box17503_13_gram896_leftRows.map Grid.ofRows
private theorem box17503_13_gram896_left_eq : splitChild? row17503Orientation.signs box17503_13_gram896_run0 0 0 1 8 (116080718971593) false = box17503_13_gram896_left := by decide +kernel

private def box17503_13_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram896_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram896_right : Option (Grid 11) := box17503_13_gram896_rightRows.map Grid.ofRows
private theorem box17503_13_gram896_right_eq : splitChild? row17503Orientation.signs box17503_13_gram896_run0 0 0 1 8 (116080718971593) true = box17503_13_gram896_right := by decide +kernel

private def box17503_13_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram896_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1a3819381a08190814081867180312180))).map Grid.toRows)
private def box17503_13_gram897_run0 : Option (Grid 11) := box17503_13_gram897_run0Rows.map Grid.ofRows
private theorem box17503_13_gram897_run0_eq : (box17503_13_gram896_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1a3819381a08190814081867180312180)) = box17503_13_gram897_run0 := by decide +kernel

private def box17503_13_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram897_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1))).map Grid.toRows)
private def box17503_13_gram897_run8 : Option (Grid 11) := box17503_13_gram897_run8Rows.map Grid.ofRows
private theorem box17503_13_gram897_run8_eq : (box17503_13_gram897_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1)) = box17503_13_gram897_run8 := by decide +kernel

private def box17503_13_gram897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram897_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a2856194605292a14081a251823184906480))).map Grid.toRows)
private def box17503_13_gram897_run16 : Option (Grid 11) := box17503_13_gram897_run16Rows.map Grid.ofRows
private theorem box17503_13_gram897_run16_eq : (box17503_13_gram897_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a2856194605292a14081a251823184906480)) = box17503_13_gram897_run16 := by decide +kernel

private def box17503_13_gram897_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram897_run16.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a285))).map Grid.toRows)
private def box17503_13_gram897_run24 : Option (Grid 11) := box17503_13_gram897_run24Rows.map Grid.ofRows
private theorem box17503_13_gram897_run24_eq : (box17503_13_gram897_run16.bind (run row17503Orientation.signs 8 0xa852a27182717261218082406120429682a5a285)) = box17503_13_gram897_run24 := by decide +kernel

private def box17503_13_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram897_run24.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_13_gram897_run32 : Option (Grid 11) := box17503_13_gram897_run32Rows.map Grid.ofRows
private theorem box17503_13_gram897_run32_eq : (box17503_13_gram897_run24.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_13_gram897_run32 := by decide +kernel

private theorem box17503_13_gram897_run : box17503_13_gram896_left.bind (run row17503Orientation.signs 34 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1a3819381a08190814081867180312180) = box17503_13_gram897_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1a3819381a08190814081867180312180 box17503_13_gram897_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1 box17503_13_gram897_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a27182717261218082406120429682a5a2856194605292a14081a251823184906480 box17503_13_gram897_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a27182717261218082406120429682a5a285 box17503_13_gram897_run24_eq (box17503_13_gram897_run32_eq))))

def box17503_13_gram897 : Tree 11 := .close 34 0xa852a27182717261218082406120429682a5a2856194605292a14081a2518231849064802180321051a850a85198a09895a384a1a3819381a08190814081867180312180
private theorem box17503_13_gram897_checked : box17503_13_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram896_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram897_run (by decide +kernel)

private def box17503_13_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram896_right.bind (run row17503Orientation.signs 8 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a3718387a184a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram898_run0 : Option (Grid 11) := box17503_13_gram898_run0Rows.map Grid.ofRows
private theorem box17503_13_gram898_run0_eq : (box17503_13_gram896_right.bind (run row17503Orientation.signs 8 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a3718387a184a1a981a3819381a08190818031)) = box17503_13_gram898_run0 := by decide +kernel

private def box17503_13_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram898_run0.bind (run row17503Orientation.signs 8 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a37183))).map Grid.toRows)
private def box17503_13_gram898_run8 : Option (Grid 11) := box17503_13_gram898_run8Rows.map Grid.ofRows
private theorem box17503_13_gram898_run8_eq : (box17503_13_gram898_run0.bind (run row17503Orientation.signs 8 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a37183)) = box17503_13_gram898_run8 := by decide +kernel

private def box17503_13_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram898_run8.bind (run row17503Orientation.signs 8 0x906260526571619460846592615275a192a140818671a251849021802150))).map Grid.toRows)
private def box17503_13_gram898_run16 : Option (Grid 11) := box17503_13_gram898_run16Rows.map Grid.ofRows
private theorem box17503_13_gram898_run16_eq : (box17503_13_gram898_run8.bind (run row17503Orientation.signs 8 0x906260526571619460846592615275a192a140818671a251849021802150)) = box17503_13_gram898_run16 := by decide +kernel

private def box17503_13_gram898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram898_run16.bind (run row17503Orientation.signs 7 0x9062605265716194608465926152))).map Grid.toRows)
private def box17503_13_gram898_run24 : Option (Grid 11) := box17503_13_gram898_run24Rows.map Grid.ofRows
private theorem box17503_13_gram898_run24_eq : (box17503_13_gram898_run16.bind (run row17503Orientation.signs 7 0x9062605265716194608465926152)) = box17503_13_gram898_run24 := by decide +kernel

private theorem box17503_13_gram898_run : box17503_13_gram896_right.bind (run row17503Orientation.signs 31 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a3718387a184a1a981a3819381a08190818031) = box17503_13_gram898_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a3718387a184a1a981a3819381a08190818031 box17503_13_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a37183 box17503_13_gram898_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x906260526571619460846592615275a192a140818671a251849021802150 box17503_13_gram898_run16_eq (box17503_13_gram898_run24_eq)))

def box17503_13_gram898 : Tree 11 := .close 31 0x906260526571619460846592615275a192a140818671a25184902180215064a991a851a850a85198a09895a3718387a184a1a981a3819381a08190818031
private theorem box17503_13_gram898_checked : box17503_13_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram896_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram898_run (by decide +kernel)

def box17503_13_gram896 : Tree 11 := .split 5 0x53a882a5a38595a853a8 1 8 (116080718971593) box17503_13_gram897 box17503_13_gram898
private theorem box17503_13_gram896_checked : box17503_13_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram894_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram896_run box17503_13_gram896_left_eq box17503_13_gram896_right_eq box17503_13_gram897_checked box17503_13_gram898_checked

def box17503_13_gram894 : Tree 11 := .split 5 0x619464a961a992a1a941 8 10 (-163102426405526) box17503_13_gram895 box17503_13_gram896
private theorem box17503_13_gram894_checked : box17503_13_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram893_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram894_run box17503_13_gram894_left_eq box17503_13_gram894_right_eq box17503_13_gram895_checked box17503_13_gram896_checked

private def box17503_13_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram893_right.bind (run row17503Orientation.signs 8 0xa285a27182717261218082404296619492a142a021a064a961a9a0989081a94191a891a4718387a1a081))).map Grid.toRows)
private def box17503_13_gram899_run0 : Option (Grid 11) := box17503_13_gram899_run0Rows.map Grid.ofRows
private theorem box17503_13_gram899_run0_eq : (box17503_13_gram893_right.bind (run row17503Orientation.signs 8 0xa285a27182717261218082404296619492a142a021a064a961a9a0989081a94191a891a4718387a1a081)) = box17503_13_gram899_run0 := by decide +kernel

private def box17503_13_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram899_run0.bind (run row17503Orientation.signs 8 0xa285a27182717261218082404296619492a142a021a064a961a9))).map Grid.toRows)
private def box17503_13_gram899_run8 : Option (Grid 11) := box17503_13_gram899_run8Rows.map Grid.ofRows
private theorem box17503_13_gram899_run8_eq : (box17503_13_gram899_run0.bind (run row17503Orientation.signs 8 0xa285a27182717261218082404296619492a142a021a064a961a9)) = box17503_13_gram899_run8 := by decide +kernel

private def box17503_13_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram899_run8.bind (run row17503Orientation.signs 5 0xa285a271827172612180))).map Grid.toRows)
private def box17503_13_gram899_run16 : Option (Grid 11) := box17503_13_gram899_run16Rows.map Grid.ofRows
private theorem box17503_13_gram899_run16_eq : (box17503_13_gram899_run8.bind (run row17503Orientation.signs 5 0xa285a271827172612180)) = box17503_13_gram899_run16 := by decide +kernel

private theorem box17503_13_gram899_run : box17503_13_gram893_right.bind (run row17503Orientation.signs 21 0xa285a27182717261218082404296619492a142a021a064a961a9a0989081a94191a891a4718387a1a081) = box17503_13_gram899_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa285a27182717261218082404296619492a142a021a064a961a9a0989081a94191a891a4718387a1a081 box17503_13_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa285a27182717261218082404296619492a142a021a064a961a9 box17503_13_gram899_run8_eq (box17503_13_gram899_run16_eq))

def box17503_13_gram899 : Tree 11 := .close 21 0xa285a27182717261218082404296619492a142a021a064a961a9a0989081a94191a891a4718387a1a081
private theorem box17503_13_gram899_checked : box17503_13_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram893_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram899_run (by decide +kernel)

def box17503_13_gram893 : Tree 11 := .split 5 0x408184a1a08190818031 1 10 (138346814106349) box17503_13_gram894 box17503_13_gram899
private theorem box17503_13_gram893_checked : box17503_13_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram892_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram893_run box17503_13_gram893_left_eq box17503_13_gram893_right_eq box17503_13_gram894_checked box17503_13_gram899_checked

private def box17503_13_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram892_right.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram900_run0 : Option (Grid 11) := box17503_13_gram900_run0Rows.map Grid.ofRows
private theorem box17503_13_gram900_run0_eq : (box17503_13_gram892_right.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098718387a1a981a3819381a08190818031)) = box17503_13_gram900_run0 := by decide +kernel

private def box17503_13_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram900_run0.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098))).map Grid.toRows)
private def box17503_13_gram900_run8 : Option (Grid 11) := box17503_13_gram900_run8Rows.map Grid.ofRows
private theorem box17503_13_gram900_run8_eq : (box17503_13_gram900_run0.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098)) = box17503_13_gram900_run8 := by decide +kernel

private def box17503_13_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram900_run8.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381))).map Grid.toRows)
private def box17503_13_gram900_run16 : Option (Grid 11) := box17503_13_gram900_run16Rows.map Grid.ofRows
private theorem box17503_13_gram900_run16_eq : (box17503_13_gram900_run8.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381)) = box17503_13_gram900_run16 := by decide +kernel

private def box17503_13_gram900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram900_run16.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a19461945084))).map Grid.toRows)
private def box17503_13_gram900_run24 : Option (Grid 11) := box17503_13_gram900_run24Rows.map Grid.ofRows
private theorem box17503_13_gram900_run24_eq : (box17503_13_gram900_run16.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a19461945084)) = box17503_13_gram900_run24 := by decide +kernel

private def box17503_13_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram900_run24.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a9))).map Grid.toRows)
private def box17503_13_gram900_run32 : Option (Grid 11) := box17503_13_gram900_run32Rows.map Grid.ofRows
private theorem box17503_13_gram900_run32_eq : (box17503_13_gram900_run24.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a9)) = box17503_13_gram900_run32 := by decide +kernel

private def box17503_13_gram900_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram900_run32.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671))).map Grid.toRows)
private def box17503_13_gram900_run40 : Option (Grid 11) := box17503_13_gram900_run40Rows.map Grid.ofRows
private theorem box17503_13_gram900_run40_eq : (box17503_13_gram900_run32.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671)) = box17503_13_gram900_run40 := by decide +kernel

private def box17503_13_gram900_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram900_run40.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a37183))).map Grid.toRows)
private def box17503_13_gram900_run48 : Option (Grid 11) := box17503_13_gram900_run48Rows.map Grid.ofRows
private theorem box17503_13_gram900_run48_eq : (box17503_13_gram900_run40.bind (run row17503Orientation.signs 8 0x51606520512060a9a09850982176619495a37183)) = box17503_13_gram900_run48 := by decide +kernel

private def box17503_13_gram900_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram900_run48.bind (run row17503Orientation.signs 2 0x51606520))).map Grid.toRows)
private def box17503_13_gram900_run56 : Option (Grid 11) := box17503_13_gram900_run56Rows.map Grid.ofRows
private theorem box17503_13_gram900_run56_eq : (box17503_13_gram900_run48.bind (run row17503Orientation.signs 2 0x51606520)) = box17503_13_gram900_run56 := by decide +kernel

private theorem box17503_13_gram900_run : box17503_13_gram892_right.bind (run row17503Orientation.signs 58 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098718387a1a981a3819381a08190818031) = box17503_13_gram900_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098718387a1a981a3819381a08190818031 box17503_13_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098 box17503_13_gram900_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381 box17503_13_gram900_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a19461945084 box17503_13_gram900_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a9 box17503_13_gram900_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671 box17503_13_gram900_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x51606520512060a9a09850982176619495a37183 box17503_13_gram900_run48_eq (box17503_13_gram900_run56_eq)))))))

def box17503_13_gram900 : Tree 11 := .close 58 0x51606520512060a9a09850982176619495a3718390625062605292a1a39193816081a671867165717251a9419031803121a064a981a961a9a3985198a697a1946194508495a354a354a140a18491a39143919381a94164a975a853a891a851a8a398a098718387a1a981a3819381a08190818031
private theorem box17503_13_gram900_checked : box17503_13_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram892_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram900_run (by decide +kernel)

def box17503_13_gram892 : Tree 11 := .split 2 0x9031a285 1 8 (128102879811978) box17503_13_gram893 box17503_13_gram900
private theorem box17503_13_gram892_checked : box17503_13_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram890_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram892_run box17503_13_gram892_left_eq box17503_13_gram892_right_eq box17503_13_gram893_checked box17503_13_gram900_checked

def box17503_13_gram890 : Tree 11 := .split 5 0x938191a891a4718387a1 8 10 (-175480232555113) box17503_13_gram891 box17503_13_gram892
theorem box17503_13_gram890_checked : box17503_13_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram856_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram890_run box17503_13_gram890_left_eq box17503_13_gram890_right_eq box17503_13_gram891_checked box17503_13_gram892_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
