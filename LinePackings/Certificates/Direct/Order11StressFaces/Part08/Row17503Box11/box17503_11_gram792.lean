module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram760_right.bind (run row17503Orientation.signs 6 0x90a1a941903191a891a4a081))).map Grid.toRows)
private def box17503_11_gram792_run0 : Option (Grid 11) := box17503_11_gram792_run0Rows.map Grid.ofRows
private theorem box17503_11_gram792_run0_eq : (box17503_11_gram760_right.bind (run row17503Orientation.signs 6 0x90a1a941903191a891a4a081)) = box17503_11_gram792_run0 := by decide +kernel

private theorem box17503_11_gram792_run : box17503_11_gram760_right.bind (run row17503Orientation.signs 6 0x90a1a941903191a891a4a081) = box17503_11_gram792_run0 :=
  box17503_11_gram792_run0_eq

private def box17503_11_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram792_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram792_left : Option (Grid 11) := box17503_11_gram792_leftRows.map Grid.ofRows
private theorem box17503_11_gram792_left_eq : splitChild? row17503Orientation.signs box17503_11_gram792_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram792_left := by decide +kernel

private def box17503_11_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram792_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram792_right : Option (Grid 11) := box17503_11_gram792_rightRows.map Grid.ofRows
private theorem box17503_11_gram792_right_eq : splitChild? row17503Orientation.signs box17503_11_gram792_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram792_right := by decide +kernel

private def box17503_11_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram792_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram793_run0 : Option (Grid 11) := box17503_11_gram793_run0Rows.map Grid.ofRows
private theorem box17503_11_gram793_run0_eq : (box17503_11_gram792_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram793_run0 := by decide +kernel

private theorem box17503_11_gram793_run : box17503_11_gram792_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_11_gram793_run0 :=
  box17503_11_gram793_run0_eq

def box17503_11_gram793 : Tree 11 := .close 1 0x91a8
private theorem box17503_11_gram793_checked : box17503_11_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram792_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram793_run (by decide +kernel)

private theorem box17503_11_gram794_run : box17503_11_gram792_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram792_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram792_right

private def box17503_11_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram792_right 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram794_left : Option (Grid 11) := box17503_11_gram794_leftRows.map Grid.ofRows
private theorem box17503_11_gram794_left_eq : splitChild? row17503Orientation.signs box17503_11_gram792_right 0 0 1 8 (126722505192529) false = box17503_11_gram794_left := by decide +kernel

private def box17503_11_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram792_right 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram794_right : Option (Grid 11) := box17503_11_gram794_rightRows.map Grid.ofRows
private theorem box17503_11_gram794_right_eq : splitChild? row17503Orientation.signs box17503_11_gram792_right 0 0 1 8 (126722505192529) true = box17503_11_gram794_right := by decide +kernel

private def box17503_11_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram794_left.bind (run row17503Orientation.signs 3 0xa08190818031))).map Grid.toRows)
private def box17503_11_gram795_run0 : Option (Grid 11) := box17503_11_gram795_run0Rows.map Grid.ofRows
private theorem box17503_11_gram795_run0_eq : (box17503_11_gram794_left.bind (run row17503Orientation.signs 3 0xa08190818031)) = box17503_11_gram795_run0 := by decide +kernel

private theorem box17503_11_gram795_run : box17503_11_gram794_left.bind (run row17503Orientation.signs 3 0xa08190818031) = box17503_11_gram795_run0 :=
  box17503_11_gram795_run0_eq

private def box17503_11_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram795_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram795_left : Option (Grid 11) := box17503_11_gram795_leftRows.map Grid.ofRows
private theorem box17503_11_gram795_left_eq : splitChild? row17503Orientation.signs box17503_11_gram795_run0 0 0 1 10 (136994537865100) false = box17503_11_gram795_left := by decide +kernel

private def box17503_11_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram795_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram795_right : Option (Grid 11) := box17503_11_gram795_rightRows.map Grid.ofRows
private theorem box17503_11_gram795_right_eq : splitChild? row17503Orientation.signs box17503_11_gram795_run0 0 0 1 10 (136994537865100) true = box17503_11_gram795_right := by decide +kernel

private def box17503_11_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram795_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_11_gram796_run0 : Option (Grid 11) := box17503_11_gram796_run0Rows.map Grid.ofRows
private theorem box17503_11_gram796_run0_eq : (box17503_11_gram795_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_11_gram796_run0 := by decide +kernel

private theorem box17503_11_gram796_run : box17503_11_gram795_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_11_gram796_run0 :=
  box17503_11_gram796_run0_eq

private def box17503_11_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram796_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram796_left : Option (Grid 11) := box17503_11_gram796_leftRows.map Grid.ofRows
private theorem box17503_11_gram796_left_eq : splitChild? row17503Orientation.signs box17503_11_gram796_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram796_left := by decide +kernel

private def box17503_11_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram796_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram796_right : Option (Grid 11) := box17503_11_gram796_rightRows.map Grid.ofRows
private theorem box17503_11_gram796_right_eq : splitChild? row17503Orientation.signs box17503_11_gram796_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram796_right := by decide +kernel

private def box17503_11_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram796_left.bind (run row17503Orientation.signs 8 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a875a853a891a8a098718387a1a081a980))).map Grid.toRows)
private def box17503_11_gram797_run0 : Option (Grid 11) := box17503_11_gram797_run0Rows.map Grid.ofRows
private theorem box17503_11_gram797_run0_eq : (box17503_11_gram796_left.bind (run row17503Orientation.signs 8 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a875a853a891a8a098718387a1a081a980)) = box17503_11_gram797_run0 := by decide +kernel

private def box17503_11_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram797_run0.bind (run row17503Orientation.signs 8 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a8))).map Grid.toRows)
private def box17503_11_gram797_run8 : Option (Grid 11) := box17503_11_gram797_run8Rows.map Grid.ofRows
private theorem box17503_11_gram797_run8_eq : (box17503_11_gram797_run0.bind (run row17503Orientation.signs 8 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a8)) = box17503_11_gram797_run8 := by decide +kernel

private def box17503_11_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram797_run8.bind (run row17503Orientation.signs 8 0x21a721a5a285517275a1a27182717261218061a951987296619495a3))).map Grid.toRows)
private def box17503_11_gram797_run16 : Option (Grid 11) := box17503_11_gram797_run16Rows.map Grid.ofRows
private theorem box17503_11_gram797_run16_eq : (box17503_11_gram797_run8.bind (run row17503Orientation.signs 8 0x21a721a5a285517275a1a27182717261218061a951987296619495a3)) = box17503_11_gram797_run16 := by decide +kernel

private def box17503_11_gram797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram797_run16.bind (run row17503Orientation.signs 6 0x21a721a5a285517275a1a271))).map Grid.toRows)
private def box17503_11_gram797_run24 : Option (Grid 11) := box17503_11_gram797_run24Rows.map Grid.ofRows
private theorem box17503_11_gram797_run24_eq : (box17503_11_gram797_run16.bind (run row17503Orientation.signs 6 0x21a721a5a285517275a1a271)) = box17503_11_gram797_run24 := by decide +kernel

private theorem box17503_11_gram797_run : box17503_11_gram796_left.bind (run row17503Orientation.signs 30 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a875a853a891a8a098718387a1a081a980) = box17503_11_gram797_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a875a853a891a8a098718387a1a081a980 box17503_11_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a8 box17503_11_gram797_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a721a5a285517275a1a27182717261218061a951987296619495a3 box17503_11_gram797_run16_eq (box17503_11_gram797_run24_eq)))

def box17503_11_gram797 : Tree 11 := .close 30 0x21a721a5a285517275a1a27182717261218061a951987296619495a397a192a19381a371a94121a064a995a875a853a891a8a098718387a1a081a980
private theorem box17503_11_gram797_checked : box17503_11_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram796_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram797_run (by decide +kernel)

private def box17503_11_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram796_right.bind (run row17503Orientation.signs 4 0x53a8619464a9a980))).map Grid.toRows)
private def box17503_11_gram798_run0 : Option (Grid 11) := box17503_11_gram798_run0Rows.map Grid.ofRows
private theorem box17503_11_gram798_run0_eq : (box17503_11_gram796_right.bind (run row17503Orientation.signs 4 0x53a8619464a9a980)) = box17503_11_gram798_run0 := by decide +kernel

private theorem box17503_11_gram798_run : box17503_11_gram796_right.bind (run row17503Orientation.signs 4 0x53a8619464a9a980) = box17503_11_gram798_run0 :=
  box17503_11_gram798_run0_eq

private def box17503_11_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram798_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram798_left : Option (Grid 11) := box17503_11_gram798_leftRows.map Grid.ofRows
private theorem box17503_11_gram798_left_eq : splitChild? row17503Orientation.signs box17503_11_gram798_run0 0 0 1 8 (114613570270901) false = box17503_11_gram798_left := by decide +kernel

private def box17503_11_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram798_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram798_right : Option (Grid 11) := box17503_11_gram798_rightRows.map Grid.ofRows
private theorem box17503_11_gram798_right_eq : splitChild? row17503Orientation.signs box17503_11_gram798_run0 0 0 1 8 (114613570270901) true = box17503_11_gram798_right := by decide +kernel

private def box17503_11_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram798_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a28560524081867182312180321050a8a098718387a184a1a081908180312180))).map Grid.toRows)
private def box17503_11_gram799_run0 : Option (Grid 11) := box17503_11_gram799_run0Rows.map Grid.ofRows
private theorem box17503_11_gram799_run0_eq : (box17503_11_gram798_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a28560524081867182312180321050a8a098718387a184a1a081908180312180)) = box17503_11_gram799_run0 := by decide +kernel

private def box17503_11_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram799_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a28560524081867182312180321050a8))).map Grid.toRows)
private def box17503_11_gram799_run8 : Option (Grid 11) := box17503_11_gram799_run8Rows.map Grid.ofRows
private theorem box17503_11_gram799_run8_eq : (box17503_11_gram799_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a28560524081867182312180321050a8)) = box17503_11_gram799_run8 := by decide +kernel

private def box17503_11_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram799_run8.bind (run row17503Orientation.signs 7 0x2176619491a272a1648021806120))).map Grid.toRows)
private def box17503_11_gram799_run16 : Option (Grid 11) := box17503_11_gram799_run16Rows.map Grid.ofRows
private theorem box17503_11_gram799_run16_eq : (box17503_11_gram799_run8.bind (run row17503Orientation.signs 7 0x2176619491a272a1648021806120)) = box17503_11_gram799_run16 := by decide +kernel

private theorem box17503_11_gram799_run : box17503_11_gram798_left.bind (run row17503Orientation.signs 23 0x2176619491a272a1648021806120a28560524081867182312180321050a8a098718387a184a1a081908180312180) = box17503_11_gram799_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x2176619491a272a1648021806120a28560524081867182312180321050a8a098718387a184a1a081908180312180 box17503_11_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619491a272a1648021806120a28560524081867182312180321050a8 box17503_11_gram799_run8_eq (box17503_11_gram799_run16_eq))

def box17503_11_gram799 : Tree 11 := .close 23 0x2176619491a272a1648021806120a28560524081867182312180321050a8a098718387a184a1a081908180312180
private theorem box17503_11_gram799_checked : box17503_11_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram798_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram799_run (by decide +kernel)

private def box17503_11_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram798_right.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a184a1a981a3819381a081908140818031))).map Grid.toRows)
private def box17503_11_gram800_run0 : Option (Grid 11) := box17503_11_gram800_run0Rows.map Grid.ofRows
private theorem box17503_11_gram800_run0_eq : (box17503_11_gram798_right.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a184a1a981a3819381a081908140818031)) = box17503_11_gram800_run0 := by decide +kernel

private def box17503_11_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram800_run0.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a1))).map Grid.toRows)
private def box17503_11_gram800_run8 : Option (Grid 11) := box17503_11_gram800_run8Rows.map Grid.ofRows
private theorem box17503_11_gram800_run8_eq : (box17503_11_gram800_run0.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a1)) = box17503_11_gram800_run8 := by decide +kernel

private def box17503_11_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram800_run8.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a8))).map Grid.toRows)
private def box17503_11_gram800_run16 : Option (Grid 11) := box17503_11_gram800_run16Rows.map Grid.ofRows
private theorem box17503_11_gram800_run16_eq : (box17503_11_gram800_run8.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a8)) = box17503_11_gram800_run16 := by decide +kernel

private def box17503_11_gram800_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram800_run16.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a1))).map Grid.toRows)
private def box17503_11_gram800_run24 : Option (Grid 11) := box17503_11_gram800_run24Rows.map Grid.ofRows
private theorem box17503_11_gram800_run24_eq : (box17503_11_gram800_run16.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a1)) = box17503_11_gram800_run24 := by decide +kernel

private def box17503_11_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram800_run24.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490))).map Grid.toRows)
private def box17503_11_gram800_run32 : Option (Grid 11) := box17503_11_gram800_run32Rows.map Grid.ofRows
private theorem box17503_11_gram800_run32_eq : (box17503_11_gram800_run24.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a271a2518490)) = box17503_11_gram800_run32 := by decide +kernel

private def box17503_11_gram800_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram800_run32.bind (run row17503Orientation.signs 2 0x60946092))).map Grid.toRows)
private def box17503_11_gram800_run40 : Option (Grid 11) := box17503_11_gram800_run40Rows.map Grid.ofRows
private theorem box17503_11_gram800_run40_eq : (box17503_11_gram800_run32.bind (run row17503Orientation.signs 2 0x60946092)) = box17503_11_gram800_run40 := by decide +kernel

private theorem box17503_11_gram800_run : box17503_11_gram798_right.bind (run row17503Orientation.signs 42 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a184a1a981a3819381a081908140818031) = box17503_11_gram800_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a184a1a981a3819381a081908140818031 box17503_11_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a1 box17503_11_gram800_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a8 box17503_11_gram800_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a1 box17503_11_gram800_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x609460929062605292a140816571a271a2518490 box17503_11_gram800_run32_eq (box17503_11_gram800_run40_eq)))))

def box17503_11_gram800 : Tree 11 := .close 42 0x609460929062605292a140816571a271a2518490648061207296927661946084605297a175a192a1867172512180215064a975a891a851a850a85198a09895a3718387a184a1a981a3819381a081908140818031
private theorem box17503_11_gram800_checked : box17503_11_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram798_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram800_run (by decide +kernel)

def box17503_11_gram798 : Tree 11 := .split 4 0x53a8619464a9a980 1 8 (114613570270901) box17503_11_gram799 box17503_11_gram800
private theorem box17503_11_gram798_checked : box17503_11_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram796_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram798_run box17503_11_gram798_left_eq box17503_11_gram798_right_eq box17503_11_gram799_checked box17503_11_gram800_checked

def box17503_11_gram796 : Tree 11 := .split 1 0xa371 8 10 (-161947168607979) box17503_11_gram797 box17503_11_gram798
private theorem box17503_11_gram796_checked : box17503_11_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram795_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram796_run box17503_11_gram796_left_eq box17503_11_gram796_right_eq box17503_11_gram797_checked box17503_11_gram798_checked

private def box17503_11_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram795_right.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371a94191a891a451a4718387a184a1a081))).map Grid.toRows)
private def box17503_11_gram801_run0 : Option (Grid 11) := box17503_11_gram801_run0Rows.map Grid.ofRows
private theorem box17503_11_gram801_run0_eq : (box17503_11_gram795_right.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371a94191a891a451a4718387a184a1a081)) = box17503_11_gram801_run0 := by decide +kernel

private def box17503_11_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram801_run0.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371))).map Grid.toRows)
private def box17503_11_gram801_run8 : Option (Grid 11) := box17503_11_gram801_run8Rows.map Grid.ofRows
private theorem box17503_11_gram801_run8_eq : (box17503_11_gram801_run0.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371)) = box17503_11_gram801_run8 := by decide +kernel

private def box17503_11_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram801_run8.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a8))).map Grid.toRows)
private def box17503_11_gram801_run16 : Option (Grid 11) := box17503_11_gram801_run16Rows.map Grid.ofRows
private theorem box17503_11_gram801_run16_eq : (box17503_11_gram801_run8.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a8)) = box17503_11_gram801_run16 := by decide +kernel

private def box17503_11_gram801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram801_run16.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a36052))).map Grid.toRows)
private def box17503_11_gram801_run24 : Option (Grid 11) := box17503_11_gram801_run24Rows.map Grid.ofRows
private theorem box17503_11_gram801_run24_eq : (box17503_11_gram801_run16.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a36052)) = box17503_11_gram801_run24 := by decide +kernel

private def box17503_11_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram801_run24.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251))).map Grid.toRows)
private def box17503_11_gram801_run32 : Option (Grid 11) := box17503_11_gram801_run32Rows.map Grid.ofRows
private theorem box17503_11_gram801_run32_eq : (box17503_11_gram801_run24.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251)) = box17503_11_gram801_run32 := by decide +kernel

private def box17503_11_gram801_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram801_run32.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a28560846052867182404296))).map Grid.toRows)
private def box17503_11_gram801_run40 : Option (Grid 11) := box17503_11_gram801_run40Rows.map Grid.ofRows
private theorem box17503_11_gram801_run40_eq : (box17503_11_gram801_run32.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a921a982a5a28560846052867182404296)) = box17503_11_gram801_run40 := by decide +kernel

private def box17503_11_gram801_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram801_run40.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a9))).map Grid.toRows)
private def box17503_11_gram801_run48 : Option (Grid 11) := box17503_11_gram801_run48Rows.map Grid.ofRows
private theorem box17503_11_gram801_run48_eq : (box17503_11_gram801_run40.bind (run row17503Orientation.signs 8 0xa852a2718271726121306120321032a9)) = box17503_11_gram801_run48 := by decide +kernel

private theorem box17503_11_gram801_run : box17503_11_gram795_right.bind (run row17503Orientation.signs 56 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371a94191a891a451a4718387a184a1a081) = box17503_11_gram801_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371a94191a891a451a4718387a184a1a081 box17503_11_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371 box17503_11_gram801_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a8 box17503_11_gram801_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a36052 box17503_11_gram801_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251 box17503_11_gram801_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a2718271726121306120321032a921a982a5a28560846052867182404296 box17503_11_gram801_run40_eq (box17503_11_gram801_run48_eq))))))

def box17503_11_gram801 : Tree 11 := .close 56 0xa852a2718271726121306120321032a921a982a5a285608460528671824042966194508454a364804381408186714251849053a85198a385619495a354a3605254a192a1903121a064a961a993a853a850a8a09850a19381438190814081a371a94191a891a451a4718387a184a1a081
private theorem box17503_11_gram801_checked : box17503_11_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram795_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram801_run (by decide +kernel)

def box17503_11_gram795 : Tree 11 := .split 3 0xa08190818031 1 10 (136994537865100) box17503_11_gram796 box17503_11_gram801
private theorem box17503_11_gram795_checked : box17503_11_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram794_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram795_run box17503_11_gram795_left_eq box17503_11_gram795_right_eq box17503_11_gram796_checked box17503_11_gram801_checked

private def box17503_11_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram794_right.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8a098718387a184a1a981a08190818031))).map Grid.toRows)
private def box17503_11_gram802_run0 : Option (Grid 11) := box17503_11_gram802_run0Rows.map Grid.ofRows
private theorem box17503_11_gram802_run0_eq : (box17503_11_gram794_right.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8a098718387a184a1a981a08190818031)) = box17503_11_gram802_run0 := by decide +kernel

private def box17503_11_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram802_run0.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8))).map Grid.toRows)
private def box17503_11_gram802_run8 : Option (Grid 11) := box17503_11_gram802_run8Rows.map Grid.ofRows
private theorem box17503_11_gram802_run8_eq : (box17503_11_gram802_run0.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8)) = box17503_11_gram802_run8 := by decide +kernel

private def box17503_11_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram802_run8.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a1))).map Grid.toRows)
private def box17503_11_gram802_run16 : Option (Grid 11) := box17503_11_gram802_run16Rows.map Grid.ofRows
private theorem box17503_11_gram802_run16_eq : (box17503_11_gram802_run8.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a1)) = box17503_11_gram802_run16 := by decide +kernel

private def box17503_11_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram802_run16.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671))).map Grid.toRows)
private def box17503_11_gram802_run24 : Option (Grid 11) := box17503_11_gram802_run24Rows.map Grid.ofRows
private theorem box17503_11_gram802_run24_eq : (box17503_11_gram802_run16.bind (run row17503Orientation.signs 8 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671)) = box17503_11_gram802_run24 := by decide +kernel

private def box17503_11_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram802_run24.bind (run row17503Orientation.signs 8 0x107670a5a08561945062605260816571869064806130631050986084906260528671))).map Grid.toRows)
private def box17503_11_gram802_run32 : Option (Grid 11) := box17503_11_gram802_run32Rows.map Grid.ofRows
private theorem box17503_11_gram802_run32_eq : (box17503_11_gram802_run24.bind (run row17503Orientation.signs 8 0x107670a5a08561945062605260816571869064806130631050986084906260528671)) = box17503_11_gram802_run32 := by decide +kernel

private def box17503_11_gram802_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram802_run32.bind (run row17503Orientation.signs 8 0x107670a5a085619450626052608165718690))).map Grid.toRows)
private def box17503_11_gram802_run40 : Option (Grid 11) := box17503_11_gram802_run40Rows.map Grid.ofRows
private theorem box17503_11_gram802_run40_eq : (box17503_11_gram802_run32.bind (run row17503Orientation.signs 8 0x107670a5a085619450626052608165718690)) = box17503_11_gram802_run40 := by decide +kernel

private def box17503_11_gram802_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram802_run40.bind (run row17503Orientation.signs 1 0x1076))).map Grid.toRows)
private def box17503_11_gram802_run48 : Option (Grid 11) := box17503_11_gram802_run48Rows.map Grid.ofRows
private theorem box17503_11_gram802_run48_eq : (box17503_11_gram802_run40.bind (run row17503Orientation.signs 1 0x1076)) = box17503_11_gram802_run48 := by decide +kernel

private theorem box17503_11_gram802_run : box17503_11_gram794_right.bind (run row17503Orientation.signs 49 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8a098718387a184a1a981a08190818031) = box17503_11_gram802_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8a098718387a184a1a981a08190818031 box17503_11_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8 box17503_11_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a1 box17503_11_gram802_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671 box17503_11_gram802_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x107670a5a08561945062605260816571869064806130631050986084906260528671 box17503_11_gram802_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x107670a5a085619450626052608165718690 box17503_11_gram802_run40_eq (box17503_11_gram802_run48_eq))))))

def box17503_11_gram802 : Tree 11 := .close 49 0x107670a5a0856194506260526081657186906480613063105098608490626052867165716371519850986194608495a38671903164a961a993a853a8a398619492a140a19381a371a94121a064a975a891a8a098718387a184a1a981a08190818031
private theorem box17503_11_gram802_checked : box17503_11_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram794_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram802_run (by decide +kernel)

def box17503_11_gram794 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram795 box17503_11_gram802
private theorem box17503_11_gram794_checked : box17503_11_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram792_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram794_run box17503_11_gram794_left_eq box17503_11_gram794_right_eq box17503_11_gram795_checked box17503_11_gram802_checked

def box17503_11_gram792 : Tree 11 := .split 6 0x90a1a941903191a891a4a081 8 10 (-174423483979418) box17503_11_gram793 box17503_11_gram794
theorem box17503_11_gram792_checked : box17503_11_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram760_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram792_run box17503_11_gram792_left_eq box17503_11_gram792_right_eq box17503_11_gram793_checked box17503_11_gram794_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
