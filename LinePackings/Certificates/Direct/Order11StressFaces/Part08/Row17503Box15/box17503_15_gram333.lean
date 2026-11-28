module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram333_run : box17503_15_gram315_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram315_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram315_right

private def box17503_15_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram315_right 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram333_left : Option (Grid 11) := box17503_15_gram333_leftRows.map Grid.ofRows
private theorem box17503_15_gram333_left_eq : splitChild? row17503Orientation.signs box17503_15_gram315_right 0 0 8 10 (-127423732327198) false = box17503_15_gram333_left := by decide +kernel

private def box17503_15_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram315_right 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram333_right : Option (Grid 11) := box17503_15_gram333_rightRows.map Grid.ofRows
private theorem box17503_15_gram333_right_eq : splitChild? row17503Orientation.signs box17503_15_gram315_right 0 0 8 10 (-127423732327198) true = box17503_15_gram333_right := by decide +kernel

private def box17503_15_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram333_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_15_gram334_run0 : Option (Grid 11) := box17503_15_gram334_run0Rows.map Grid.ofRows
private theorem box17503_15_gram334_run0_eq : (box17503_15_gram333_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_15_gram334_run0 := by decide +kernel

private theorem box17503_15_gram334_run : box17503_15_gram333_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_15_gram334_run0 :=
  box17503_15_gram334_run0_eq

private def box17503_15_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram334_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram334_left : Option (Grid 11) := box17503_15_gram334_leftRows.map Grid.ofRows
private theorem box17503_15_gram334_left_eq : splitChild? row17503Orientation.signs box17503_15_gram334_run0 0 0 1 8 (129488755795221) false = box17503_15_gram334_left := by decide +kernel

private def box17503_15_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram334_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram334_right : Option (Grid 11) := box17503_15_gram334_rightRows.map Grid.ofRows
private theorem box17503_15_gram334_right_eq : splitChild? row17503Orientation.signs box17503_15_gram334_run0 0 0 1 8 (129488755795221) true = box17503_15_gram334_right := by decide +kernel

private def box17503_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram334_left.bind (run row17503Orientation.signs 5 0x5183a04153a840818031))).map Grid.toRows)
private def box17503_15_gram335_run0 : Option (Grid 11) := box17503_15_gram335_run0Rows.map Grid.ofRows
private theorem box17503_15_gram335_run0_eq : (box17503_15_gram334_left.bind (run row17503Orientation.signs 5 0x5183a04153a840818031)) = box17503_15_gram335_run0 := by decide +kernel

private theorem box17503_15_gram335_run : box17503_15_gram334_left.bind (run row17503Orientation.signs 5 0x5183a04153a840818031) = box17503_15_gram335_run0 :=
  box17503_15_gram335_run0_eq

private def box17503_15_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram335_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram335_left : Option (Grid 11) := box17503_15_gram335_leftRows.map Grid.ofRows
private theorem box17503_15_gram335_left_eq : splitChild? row17503Orientation.signs box17503_15_gram335_run0 0 0 1 10 (90587810997658) false = box17503_15_gram335_left := by decide +kernel

private def box17503_15_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram335_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram335_right : Option (Grid 11) := box17503_15_gram335_rightRows.map Grid.ofRows
private theorem box17503_15_gram335_right_eq : splitChild? row17503Orientation.signs box17503_15_gram335_run0 0 0 1 10 (90587810997658) true = box17503_15_gram335_right := by decide +kernel

private def box17503_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram335_left.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_15_gram336_run0 : Option (Grid 11) := box17503_15_gram336_run0Rows.map Grid.ofRows
private theorem box17503_15_gram336_run0_eq : (box17503_15_gram335_left.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_15_gram336_run0 := by decide +kernel

private theorem box17503_15_gram336_run : box17503_15_gram335_left.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_15_gram336_run0 :=
  box17503_15_gram336_run0_eq

private def box17503_15_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram336_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram336_left : Option (Grid 11) := box17503_15_gram336_leftRows.map Grid.ofRows
private theorem box17503_15_gram336_left_eq : splitChild? row17503Orientation.signs box17503_15_gram336_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram336_left := by decide +kernel

private def box17503_15_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram336_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram336_right : Option (Grid 11) := box17503_15_gram336_rightRows.map Grid.ofRows
private theorem box17503_15_gram336_right_eq : splitChild? row17503Orientation.signs box17503_15_gram336_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram336_right := by decide +kernel

private def box17503_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram336_left.bind (run row17503Orientation.signs 8 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a2802180213032a8a28582a0a25151a882a5a381a081))).map Grid.toRows)
private def box17503_15_gram337_run0 : Option (Grid 11) := box17503_15_gram337_run0Rows.map Grid.ofRows
private theorem box17503_15_gram337_run0_eq : (box17503_15_gram336_left.bind (run row17503Orientation.signs 8 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a2802180213032a8a28582a0a25151a882a5a381a081)) = box17503_15_gram337_run0 := by decide +kernel

private def box17503_15_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram337_run0.bind (run row17503Orientation.signs 8 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a28021802130))).map Grid.toRows)
private def box17503_15_gram337_run8 : Option (Grid 11) := box17503_15_gram337_run8Rows.map Grid.ofRows
private theorem box17503_15_gram337_run8_eq : (box17503_15_gram337_run0.bind (run row17503Orientation.signs 8 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a28021802130)) = box17503_15_gram337_run8 := by decide +kernel

private def box17503_15_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram337_run8.bind (run row17503Orientation.signs 8 0x926464926482645254a192a182a142a121a0a9809276a28590a4))).map Grid.toRows)
private def box17503_15_gram337_run16 : Option (Grid 11) := box17503_15_gram337_run16Rows.map Grid.ofRows
private theorem box17503_15_gram337_run16_eq : (box17503_15_gram337_run8.bind (run row17503Orientation.signs 8 0x926464926482645254a192a182a142a121a0a9809276a28590a4)) = box17503_15_gram337_run16 := by decide +kernel

private def box17503_15_gram337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram337_run16.bind (run row17503Orientation.signs 5 0x926464926482645254a1))).map Grid.toRows)
private def box17503_15_gram337_run24 : Option (Grid 11) := box17503_15_gram337_run24Rows.map Grid.ofRows
private theorem box17503_15_gram337_run24_eq : (box17503_15_gram337_run16.bind (run row17503Orientation.signs 5 0x926464926482645254a1)) = box17503_15_gram337_run24 := by decide +kernel

private theorem box17503_15_gram337_run : box17503_15_gram336_left.bind (run row17503Orientation.signs 29 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a2802180213032a8a28582a0a25151a882a5a381a081) = box17503_15_gram337_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a2802180213032a8a28582a0a25151a882a5a381a081 box17503_15_gram337_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a28021802130 box17503_15_gram337_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x926464926482645254a192a182a142a121a0a9809276a28590a4 box17503_15_gram337_run16_eq (box17503_15_gram337_run24_eq)))

def box17503_15_gram337 : Tree 11 := .close 29 0x926464926482645254a192a182a142a121a0a9809276a28590a46582a08272a182a042a0a2802180213032a8a28582a0a25151a882a5a381a081
private theorem box17503_15_gram337_checked : box17503_15_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram336_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram337_run (by decide +kernel)

private def box17503_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram336_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a075a851a870a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram338_run0 : Option (Grid 11) := box17503_15_gram338_run0Rows.map Grid.ofRows
private theorem box17503_15_gram338_run0_eq : (box17503_15_gram336_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a075a851a870a8718387a184a1a381a081)) = box17503_15_gram338_run0 := by decide +kernel

private def box17503_15_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram338_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a0))).map Grid.toRows)
private def box17503_15_gram338_run8 : Option (Grid 11) := box17503_15_gram338_run8Rows.map Grid.ofRows
private theorem box17503_15_gram338_run8_eq : (box17503_15_gram338_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a0)) = box17503_15_gram338_run8 := by decide +kernel

private def box17503_15_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram338_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a1))).map Grid.toRows)
private def box17503_15_gram338_run16 : Option (Grid 11) := box17503_15_gram338_run16Rows.map Grid.ofRows
private theorem box17503_15_gram338_run16_eq : (box17503_15_gram338_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a1)) = box17503_15_gram338_run16 := by decide +kernel

private def box17503_15_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram338_run16.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728591849781))).map Grid.toRows)
private def box17503_15_gram338_run24 : Option (Grid 11) := box17503_15_gram338_run24Rows.map Grid.ofRows
private theorem box17503_15_gram338_run24_eq : (box17503_15_gram338_run16.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728591849781)) = box17503_15_gram338_run24 := by decide +kernel

private theorem box17503_15_gram338_run : box17503_15_gram336_right.bind (run row17503Orientation.signs 32 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a075a851a870a8718387a184a1a381a081) = box17503_15_gram338_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a075a851a870a8718387a184a1a381a081 box17503_15_gram338_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a0 box17503_15_gram338_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a1 box17503_15_gram338_run16_eq (box17503_15_gram338_run24_eq)))

def box17503_15_gram338 : Tree 11 := .close 32 0x312021a932a89276a28572859184978184a082a0a980a087a2859184908475a182a14081a371a25190418731703184a075a851a870a8718387a184a1a381a081
private theorem box17503_15_gram338_checked : box17503_15_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram336_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram338_run (by decide +kernel)

def box17503_15_gram336 : Tree 11 := .split 2 0x408184a1 8 10 (-139702372770378) box17503_15_gram337 box17503_15_gram338
private theorem box17503_15_gram336_checked : box17503_15_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram335_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram336_run box17503_15_gram336_left_eq box17503_15_gram336_right_eq box17503_15_gram337_checked box17503_15_gram338_checked

private def box17503_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram335_right.bind (run row17503Orientation.signs 7 0x9041408151a050a891a484a1a081))).map Grid.toRows)
private def box17503_15_gram339_run0 : Option (Grid 11) := box17503_15_gram339_run0Rows.map Grid.ofRows
private theorem box17503_15_gram339_run0_eq : (box17503_15_gram335_right.bind (run row17503Orientation.signs 7 0x9041408151a050a891a484a1a081)) = box17503_15_gram339_run0 := by decide +kernel

private theorem box17503_15_gram339_run : box17503_15_gram335_right.bind (run row17503Orientation.signs 7 0x9041408151a050a891a484a1a081) = box17503_15_gram339_run0 :=
  box17503_15_gram339_run0_eq

private def box17503_15_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram339_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram339_left : Option (Grid 11) := box17503_15_gram339_leftRows.map Grid.ofRows
private theorem box17503_15_gram339_left_eq : splitChild? row17503Orientation.signs box17503_15_gram339_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram339_left := by decide +kernel

private def box17503_15_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram339_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram339_right : Option (Grid 11) := box17503_15_gram339_rightRows.map Grid.ofRows
private theorem box17503_15_gram339_right_eq : splitChild? row17503Orientation.signs box17503_15_gram339_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram339_right := by decide +kernel

private def box17503_15_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram339_left.bind (run row17503Orientation.signs 6 0xa98082a5a2859184a08184a0))).map Grid.toRows)
private def box17503_15_gram340_run0 : Option (Grid 11) := box17503_15_gram340_run0Rows.map Grid.ofRows
private theorem box17503_15_gram340_run0_eq : (box17503_15_gram339_left.bind (run row17503Orientation.signs 6 0xa98082a5a2859184a08184a0)) = box17503_15_gram340_run0 := by decide +kernel

private theorem box17503_15_gram340_run : box17503_15_gram339_left.bind (run row17503Orientation.signs 6 0xa98082a5a2859184a08184a0) = box17503_15_gram340_run0 :=
  box17503_15_gram340_run0_eq

private def box17503_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram340_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram340_left : Option (Grid 11) := box17503_15_gram340_leftRows.map Grid.ofRows
private theorem box17503_15_gram340_left_eq : splitChild? row17503Orientation.signs box17503_15_gram340_run0 0 0 1 8 (117554285930045) false = box17503_15_gram340_left := by decide +kernel

private def box17503_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram340_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram340_right : Option (Grid 11) := box17503_15_gram340_rightRows.map Grid.ofRows
private theorem box17503_15_gram340_right_eq : splitChild? row17503Orientation.signs box17503_15_gram340_run0 0 0 1 8 (117554285930045) true = box17503_15_gram340_right := by decide +kernel

private def box17503_15_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram340_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram341_run0 : Option (Grid 11) := box17503_15_gram341_run0Rows.map Grid.ofRows
private theorem box17503_15_gram341_run0_eq : (box17503_15_gram340_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180215051a850a8918484a1a0818031)) = box17503_15_gram341_run0 := by decide +kernel

private def box17503_15_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram341_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a980))).map Grid.toRows)
private def box17503_15_gram341_run8 : Option (Grid 11) := box17503_15_gram341_run8Rows.map Grid.ofRows
private theorem box17503_15_gram341_run8_eq : (box17503_15_gram341_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a980)) = box17503_15_gram341_run8 := by decide +kernel

private theorem box17503_15_gram341_run : box17503_15_gram340_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a182a1a251a9802180215051a850a8918484a1a0818031) = box17503_15_gram341_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a182a1a251a9802180215051a850a8918484a1a0818031 box17503_15_gram341_run0_eq (box17503_15_gram341_run8_eq)

def box17503_15_gram341 : Tree 11 := .close 16 0x21a77296a28597a192a182a1a251a9802180215051a850a8918484a1a0818031
private theorem box17503_15_gram341_checked : box17503_15_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram340_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram341_run (by decide +kernel)

private def box17503_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram340_right.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a2859184908184a082a0918484a190a1a0818031))).map Grid.toRows)
private def box17503_15_gram342_run0 : Option (Grid 11) := box17503_15_gram342_run0Rows.map Grid.ofRows
private theorem box17503_15_gram342_run0_eq : (box17503_15_gram340_right.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a2859184908184a082a0918484a190a1a0818031)) = box17503_15_gram342_run0 := by decide +kernel

private def box17503_15_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram342_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a2859184))).map Grid.toRows)
private def box17503_15_gram342_run8 : Option (Grid 11) := box17503_15_gram342_run8Rows.map Grid.ofRows
private theorem box17503_15_gram342_run8_eq : (box17503_15_gram342_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a2859184)) = box17503_15_gram342_run8 := by decide +kernel

private def box17503_15_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram342_run8.bind (run row17503Orientation.signs 5 0x21a772969276a2859762))).map Grid.toRows)
private def box17503_15_gram342_run16 : Option (Grid 11) := box17503_15_gram342_run16Rows.map Grid.ofRows
private theorem box17503_15_gram342_run16_eq : (box17503_15_gram342_run8.bind (run row17503Orientation.signs 5 0x21a772969276a2859762)) = box17503_15_gram342_run16 := by decide +kernel

private theorem box17503_15_gram342_run : box17503_15_gram340_right.bind (run row17503Orientation.signs 21 0x21a772969276a285976297a192a172a182a021a0a980a2859184908184a082a0918484a190a1a0818031) = box17503_15_gram342_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a772969276a285976297a192a172a182a021a0a980a2859184908184a082a0918484a190a1a0818031 box17503_15_gram342_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a285976297a192a172a182a021a0a980a2859184 box17503_15_gram342_run8_eq (box17503_15_gram342_run16_eq))

def box17503_15_gram342 : Tree 11 := .close 21 0x21a772969276a285976297a192a172a182a021a0a980a2859184908184a082a0918484a190a1a0818031
private theorem box17503_15_gram342_checked : box17503_15_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram340_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram342_run (by decide +kernel)

def box17503_15_gram340 : Tree 11 := .split 6 0xa98082a5a2859184a08184a0 1 8 (117554285930045) box17503_15_gram341 box17503_15_gram342
private theorem box17503_15_gram340_checked : box17503_15_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram339_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram340_run box17503_15_gram340_left_eq box17503_15_gram340_right_eq box17503_15_gram341_checked box17503_15_gram342_checked

private def box17503_15_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram339_right.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081a251873175a851a8718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram343_run0 : Option (Grid 11) := box17503_15_gram343_run0Rows.map Grid.ofRows
private theorem box17503_15_gram343_run0_eq : (box17503_15_gram339_right.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081a251873175a851a8718387a184a1a081)) = box17503_15_gram343_run0 := by decide +kernel

private def box17503_15_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram343_run0.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081))).map Grid.toRows)
private def box17503_15_gram343_run8 : Option (Grid 11) := box17503_15_gram343_run8Rows.map Grid.ofRows
private theorem box17503_15_gram343_run8_eq : (box17503_15_gram343_run0.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081)) = box17503_15_gram343_run8 := by decide +kernel

private def box17503_15_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram343_run8.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a2857285a08292a19781))).map Grid.toRows)
private def box17503_15_gram343_run16 : Option (Grid 11) := box17503_15_gram343_run16Rows.map Grid.ofRows
private theorem box17503_15_gram343_run16_eq : (box17503_15_gram343_run8.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a2857285a08292a19781)) = box17503_15_gram343_run16 := by decide +kernel

private def box17503_15_gram343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram343_run16.bind (run row17503Orientation.signs 2 0xa14242a0))).map Grid.toRows)
private def box17503_15_gram343_run24 : Option (Grid 11) := box17503_15_gram343_run24Rows.map Grid.ofRows
private theorem box17503_15_gram343_run24_eq : (box17503_15_gram343_run16.bind (run row17503Orientation.signs 2 0xa14242a0)) = box17503_15_gram343_run24 := by decide +kernel

private theorem box17503_15_gram343_run : box17503_15_gram339_right.bind (run row17503Orientation.signs 26 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081a251873175a851a8718387a184a1a081) = box17503_15_gram343_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081a251873175a851a8718387a184a1a081 box17503_15_gram343_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081 box17503_15_gram343_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa14242a021a042989276a2857285a08292a19781 box17503_15_gram343_run16_eq (box17503_15_gram343_run24_eq)))

def box17503_15_gram343 : Tree 11 := .close 26 0xa14242a021a042989276a2857285a08292a1978182a0a285918484a082a0a98075a14081a251873175a851a8718387a184a1a081
private theorem box17503_15_gram343_checked : box17503_15_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram339_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram343_run (by decide +kernel)

def box17503_15_gram339 : Tree 11 := .split 7 0x9041408151a050a891a484a1a081 8 10 (-139702372770378) box17503_15_gram340 box17503_15_gram343
private theorem box17503_15_gram339_checked : box17503_15_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram335_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram339_run box17503_15_gram339_left_eq box17503_15_gram339_right_eq box17503_15_gram340_checked box17503_15_gram343_checked

def box17503_15_gram335 : Tree 11 := .split 5 0x5183a04153a840818031 1 10 (90587810997658) box17503_15_gram336 box17503_15_gram339
private theorem box17503_15_gram335_checked : box17503_15_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram334_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram335_run box17503_15_gram335_left_eq box17503_15_gram335_right_eq box17503_15_gram336_checked box17503_15_gram339_checked

private def box17503_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram334_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram344_run0 : Option (Grid 11) := box17503_15_gram344_run0Rows.map Grid.ofRows
private theorem box17503_15_gram344_run0_eq : (box17503_15_gram334_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram344_run0 := by decide +kernel

private theorem box17503_15_gram344_run : box17503_15_gram334_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram344_run0 :=
  box17503_15_gram344_run0_eq

private def box17503_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram344_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram344_left : Option (Grid 11) := box17503_15_gram344_leftRows.map Grid.ofRows
private theorem box17503_15_gram344_left_eq : splitChild? row17503Orientation.signs box17503_15_gram344_run0 0 0 1 10 (90587810997658) false = box17503_15_gram344_left := by decide +kernel

private def box17503_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram344_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram344_right : Option (Grid 11) := box17503_15_gram344_rightRows.map Grid.ofRows
private theorem box17503_15_gram344_right_eq : splitChild? row17503Orientation.signs box17503_15_gram344_run0 0 0 1 10 (90587810997658) true = box17503_15_gram344_right := by decide +kernel

private def box17503_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram344_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_15_gram345_run0 : Option (Grid 11) := box17503_15_gram345_run0Rows.map Grid.ofRows
private theorem box17503_15_gram345_run0_eq : (box17503_15_gram344_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_15_gram345_run0 := by decide +kernel

private theorem box17503_15_gram345_run : box17503_15_gram344_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_15_gram345_run0 :=
  box17503_15_gram345_run0_eq

private def box17503_15_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram345_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram345_left : Option (Grid 11) := box17503_15_gram345_leftRows.map Grid.ofRows
private theorem box17503_15_gram345_left_eq : splitChild? row17503Orientation.signs box17503_15_gram345_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram345_left := by decide +kernel

private def box17503_15_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram345_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram345_right : Option (Grid 11) := box17503_15_gram345_rightRows.map Grid.ofRows
private theorem box17503_15_gram345_right_eq : splitChild? row17503Orientation.signs box17503_15_gram345_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram345_right := by decide +kernel

private def box17503_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram345_left.bind (run row17503Orientation.signs 8 0x9041512050a882a5a285918484a140a1a081))).map Grid.toRows)
private def box17503_15_gram346_run0 : Option (Grid 11) := box17503_15_gram346_run0Rows.map Grid.ofRows
private theorem box17503_15_gram346_run0_eq : (box17503_15_gram345_left.bind (run row17503Orientation.signs 8 0x9041512050a882a5a285918484a140a1a081)) = box17503_15_gram346_run0 := by decide +kernel

private def box17503_15_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram346_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_15_gram346_run8 : Option (Grid 11) := box17503_15_gram346_run8Rows.map Grid.ofRows
private theorem box17503_15_gram346_run8_eq : (box17503_15_gram346_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_15_gram346_run8 := by decide +kernel

private theorem box17503_15_gram346_run : box17503_15_gram345_left.bind (run row17503Orientation.signs 9 0x9041512050a882a5a285918484a140a1a081) = box17503_15_gram346_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9041512050a882a5a285918484a140a1a081 box17503_15_gram346_run0_eq (box17503_15_gram346_run8_eq)

private def box17503_15_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram346_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram346_left : Option (Grid 11) := box17503_15_gram346_leftRows.map Grid.ofRows
private theorem box17503_15_gram346_left_eq : splitChild? row17503Orientation.signs box17503_15_gram346_run8 0 0 1 8 (141423225660397) false = box17503_15_gram346_left := by decide +kernel

private def box17503_15_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram346_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram346_right : Option (Grid 11) := box17503_15_gram346_rightRows.map Grid.ofRows
private theorem box17503_15_gram346_right_eq : splitChild? row17503Orientation.signs box17503_15_gram346_run8 0 0 1 8 (141423225660397) true = box17503_15_gram346_right := by decide +kernel

private def box17503_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram346_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a28582a0a9809184908384a19381a0818031))).map Grid.toRows)
private def box17503_15_gram347_run0 : Option (Grid 11) := box17503_15_gram347_run0Rows.map Grid.ofRows
private theorem box17503_15_gram347_run0_eq : (box17503_15_gram346_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a28582a0a9809184908384a19381a0818031)) = box17503_15_gram347_run0 := by decide +kernel

private def box17503_15_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram347_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a285))).map Grid.toRows)
private def box17503_15_gram347_run8 : Option (Grid 11) := box17503_15_gram347_run8Rows.map Grid.ofRows
private theorem box17503_15_gram347_run8_eq : (box17503_15_gram347_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a285)) = box17503_15_gram347_run8 := by decide +kernel

private theorem box17503_15_gram347_run : box17503_15_gram346_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a182a021a0a28582a0a9809184908384a19381a0818031) = box17503_15_gram347_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a182a021a0a28582a0a9809184908384a19381a0818031 box17503_15_gram347_run0_eq (box17503_15_gram347_run8_eq)

def box17503_15_gram347 : Tree 11 := .close 16 0x21a77296a28597a192a182a021a0a28582a0a9809184908384a19381a0818031
private theorem box17503_15_gram347_checked : box17503_15_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram347_run (by decide +kernel)

private def box17503_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram346_right.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a051a8918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram348_run0 : Option (Grid 11) := box17503_15_gram348_run0Rows.map Grid.ofRows
private theorem box17503_15_gram348_run0_eq : (box17503_15_gram346_right.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a051a8918484a190a1a981a381a0818031)) = box17503_15_gram348_run0 := by decide +kernel

private def box17503_15_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram348_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a0))).map Grid.toRows)
private def box17503_15_gram348_run8 : Option (Grid 11) := box17503_15_gram348_run8Rows.map Grid.ofRows
private theorem box17503_15_gram348_run8_eq : (box17503_15_gram348_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a0)) = box17503_15_gram348_run8 := by decide +kernel

private def box17503_15_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram348_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a980))).map Grid.toRows)
private def box17503_15_gram348_run16 : Option (Grid 11) := box17503_15_gram348_run16Rows.map Grid.ofRows
private theorem box17503_15_gram348_run16_eq : (box17503_15_gram348_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a980)) = box17503_15_gram348_run16 := by decide +kernel

private def box17503_15_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram348_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a285))).map Grid.toRows)
private def box17503_15_gram348_run24 : Option (Grid 11) := box17503_15_gram348_run24Rows.map Grid.ofRows
private theorem box17503_15_gram348_run24_eq : (box17503_15_gram348_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a285)) = box17503_15_gram348_run24 := by decide +kernel

private def box17503_15_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram348_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a1))).map Grid.toRows)
private def box17503_15_gram348_run32 : Option (Grid 11) := box17503_15_gram348_run32Rows.map Grid.ofRows
private theorem box17503_15_gram348_run32_eq : (box17503_15_gram348_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a1)) = box17503_15_gram348_run32 := by decide +kernel

private def box17503_15_gram348_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram348_run32.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_15_gram348_run40 : Option (Grid 11) := box17503_15_gram348_run40Rows.map Grid.ofRows
private theorem box17503_15_gram348_run40_eq : (box17503_15_gram348_run32.bind (run row17503Orientation.signs 1 0x2176)) = box17503_15_gram348_run40 := by decide +kernel

private theorem box17503_15_gram348_run : box17503_15_gram346_right.bind (run row17503Orientation.signs 41 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a051a8918484a190a1a981a381a0818031) = box17503_15_gram348_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a051a8918484a190a1a981a381a0818031 box17503_15_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a0 box17503_15_gram348_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a980 box17503_15_gram348_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a285 box17503_15_gram348_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x217661947183645387a291a26592637292a1 box17503_15_gram348_run32_eq (box17503_15_gram348_run40_eq)))))

def box17503_15_gram348 : Tree 11 := .close 41 0x217661947183645387a291a26592637292a172a121a0321053a832a872969276a28597a192a1a2517251a32182a021a0a98032a8a28587a175a154a14381908182a051a8918484a190a1a981a381a0818031
private theorem box17503_15_gram348_checked : box17503_15_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram346_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram348_run (by decide +kernel)

def box17503_15_gram346 : Tree 11 := .split 9 0x9041512050a882a5a285918484a140a1a081 1 8 (141423225660397) box17503_15_gram347 box17503_15_gram348
private theorem box17503_15_gram346_checked : box17503_15_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram346_run box17503_15_gram346_left_eq box17503_15_gram346_right_eq box17503_15_gram347_checked box17503_15_gram348_checked

private def box17503_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram345_right.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a251904151a8518353a8a98484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram349_run0 : Option (Grid 11) := box17503_15_gram349_run0Rows.map Grid.ofRows
private theorem box17503_15_gram349_run0_eq : (box17503_15_gram345_right.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a251904151a8518353a8a98484a140a1a381a081)) = box17503_15_gram349_run0 := by decide +kernel

private def box17503_15_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram349_run0.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a2519041))).map Grid.toRows)
private def box17503_15_gram349_run8 : Option (Grid 11) := box17503_15_gram349_run8Rows.map Grid.ofRows
private theorem box17503_15_gram349_run8_eq : (box17503_15_gram349_run0.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a2519041)) = box17503_15_gram349_run8 := by decide +kernel

private def box17503_15_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram349_run8.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a0))).map Grid.toRows)
private def box17503_15_gram349_run16 : Option (Grid 11) := box17503_15_gram349_run16Rows.map Grid.ofRows
private theorem box17503_15_gram349_run16_eq : (box17503_15_gram349_run8.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a0)) = box17503_15_gram349_run16 := by decide +kernel

private def box17503_15_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram349_run16.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a0))).map Grid.toRows)
private def box17503_15_gram349_run24 : Option (Grid 11) := box17503_15_gram349_run24Rows.map Grid.ofRows
private theorem box17503_15_gram349_run24_eq : (box17503_15_gram349_run16.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a0)) = box17503_15_gram349_run24 := by decide +kernel

private def box17503_15_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram349_run24.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a941))).map Grid.toRows)
private def box17503_15_gram349_run32 : Option (Grid 11) := box17503_15_gram349_run32Rows.map Grid.ofRows
private theorem box17503_15_gram349_run32_eq : (box17503_15_gram349_run24.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a941)) = box17503_15_gram349_run32 := by decide +kernel

private def box17503_15_gram349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram349_run32.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762))).map Grid.toRows)
private def box17503_15_gram349_run40 : Option (Grid 11) := box17503_15_gram349_run40Rows.map Grid.ofRows
private theorem box17503_15_gram349_run40_eq : (box17503_15_gram349_run32.bind (run row17503Orientation.signs 8 0xa941a921a98091402140421021a94098927691a290a29762)) = box17503_15_gram349_run40 := by decide +kernel

private def box17503_15_gram349_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram349_run40.bind (run row17503Orientation.signs 4 0xa941a921a9809140))).map Grid.toRows)
private def box17503_15_gram349_run48 : Option (Grid 11) := box17503_15_gram349_run48Rows.map Grid.ofRows
private theorem box17503_15_gram349_run48_eq : (box17503_15_gram349_run40.bind (run row17503Orientation.signs 4 0xa941a921a9809140)) = box17503_15_gram349_run48 := by decide +kernel

private theorem box17503_15_gram349_run : box17503_15_gram345_right.bind (run row17503Orientation.signs 52 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a251904151a8518353a8a98484a140a1a381a081) = box17503_15_gram349_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a251904151a8518353a8a98484a140a1a381a081 box17503_15_gram349_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a2519041 box17503_15_gram349_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a0 box17503_15_gram349_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a0 box17503_15_gram349_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a941 box17503_15_gram349_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a921a98091402140421021a94098927691a290a29762 box17503_15_gram349_run40_eq (box17503_15_gram349_run48_eq))))))

def box17503_15_gram349 : Tree 11 := .close 52 0xa941a921a98091402140421021a94098927691a290a29762a94297a192a172a142a190a140a1a94121a042989276a28591a2a08272a182a021a0a9809276a285a08292a172a182a021a0a28582a042a0a28582a0a251904151a8518353a8a98484a140a1a381a081
private theorem box17503_15_gram349_checked : box17503_15_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram345_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram349_run (by decide +kernel)

def box17503_15_gram345 : Tree 11 := .split 2 0xa031a381 8 10 (-139702372770378) box17503_15_gram346 box17503_15_gram349
private theorem box17503_15_gram345_checked : box17503_15_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram344_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram345_run box17503_15_gram345_left_eq box17503_15_gram345_right_eq box17503_15_gram346_checked box17503_15_gram349_checked

private def box17503_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram344_right.bind (run row17503Orientation.signs 3 0xa041408191a4))).map Grid.toRows)
private def box17503_15_gram350_run0 : Option (Grid 11) := box17503_15_gram350_run0Rows.map Grid.ofRows
private theorem box17503_15_gram350_run0_eq : (box17503_15_gram344_right.bind (run row17503Orientation.signs 3 0xa041408191a4)) = box17503_15_gram350_run0 := by decide +kernel

private theorem box17503_15_gram350_run : box17503_15_gram344_right.bind (run row17503Orientation.signs 3 0xa041408191a4) = box17503_15_gram350_run0 :=
  box17503_15_gram350_run0_eq

private def box17503_15_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram350_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram350_left : Option (Grid 11) := box17503_15_gram350_leftRows.map Grid.ofRows
private theorem box17503_15_gram350_left_eq : splitChild? row17503Orientation.signs box17503_15_gram350_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram350_left := by decide +kernel

private def box17503_15_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram350_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram350_right : Option (Grid 11) := box17503_15_gram350_rightRows.map Grid.ofRows
private theorem box17503_15_gram350_right_eq : splitChild? row17503Orientation.signs box17503_15_gram350_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram350_right := by decide +kernel

private def box17503_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram350_left.bind (run row17503Orientation.signs 6 0x9083938182a5a285918484a1))).map Grid.toRows)
private def box17503_15_gram351_run0 : Option (Grid 11) := box17503_15_gram351_run0Rows.map Grid.ofRows
private theorem box17503_15_gram351_run0_eq : (box17503_15_gram350_left.bind (run row17503Orientation.signs 6 0x9083938182a5a285918484a1)) = box17503_15_gram351_run0 := by decide +kernel

private theorem box17503_15_gram351_run : box17503_15_gram350_left.bind (run row17503Orientation.signs 6 0x9083938182a5a285918484a1) = box17503_15_gram351_run0 :=
  box17503_15_gram351_run0_eq

private def box17503_15_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram351_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram351_left : Option (Grid 11) := box17503_15_gram351_leftRows.map Grid.ofRows
private theorem box17503_15_gram351_left_eq : splitChild? row17503Orientation.signs box17503_15_gram351_run0 0 0 1 8 (141423225660397) false = box17503_15_gram351_left := by decide +kernel

private def box17503_15_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram351_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram351_right : Option (Grid 11) := box17503_15_gram351_rightRows.map Grid.ofRows
private theorem box17503_15_gram351_right_eq : splitChild? row17503Orientation.signs box17503_15_gram351_run0 0 0 1 8 (141423225660397) true = box17503_15_gram351_right := by decide +kernel

private def box17503_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram351_left.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0918487a384a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram352_run0 : Option (Grid 11) := box17503_15_gram352_run0Rows.map Grid.ofRows
private theorem box17503_15_gram352_run0_eq : (box17503_15_gram351_left.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0918487a384a190a1a981a381a0818031)) = box17503_15_gram352_run0 := by decide +kernel

private def box17503_15_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram352_run0.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0))).map Grid.toRows)
private def box17503_15_gram352_run8 : Option (Grid 11) := box17503_15_gram352_run8Rows.map Grid.ofRows
private theorem box17503_15_gram352_run8_eq : (box17503_15_gram352_run0.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0)) = box17503_15_gram352_run8 := by decide +kernel

private def box17503_15_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram352_run8.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a0))).map Grid.toRows)
private def box17503_15_gram352_run16 : Option (Grid 11) := box17503_15_gram352_run16Rows.map Grid.ofRows
private theorem box17503_15_gram352_run16_eq : (box17503_15_gram352_run8.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a0)) = box17503_15_gram352_run16 := by decide +kernel

private def box17503_15_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram352_run16.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2))).map Grid.toRows)
private def box17503_15_gram352_run24 : Option (Grid 11) := box17503_15_gram352_run24Rows.map Grid.ofRows
private theorem box17503_15_gram352_run24_eq : (box17503_15_gram352_run16.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2)) = box17503_15_gram352_run24 := by decide +kernel

private def box17503_15_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram352_run24.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a143818490))).map Grid.toRows)
private def box17503_15_gram352_run32 : Option (Grid 11) := box17503_15_gram352_run32Rows.map Grid.ofRows
private theorem box17503_15_gram352_run32_eq : (box17503_15_gram352_run24.bind (run row17503Orientation.signs 8 0x7264426374a264927462643292a143818490)) = box17503_15_gram352_run32 := by decide +kernel

private def box17503_15_gram352_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram352_run32.bind (run row17503Orientation.signs 1 0x7264))).map Grid.toRows)
private def box17503_15_gram352_run40 : Option (Grid 11) := box17503_15_gram352_run40Rows.map Grid.ofRows
private theorem box17503_15_gram352_run40_eq : (box17503_15_gram352_run32.bind (run row17503Orientation.signs 1 0x7264)) = box17503_15_gram352_run40 := by decide +kernel

private theorem box17503_15_gram352_run : box17503_15_gram351_left.bind (run row17503Orientation.signs 41 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0918487a384a190a1a981a381a0818031) = box17503_15_gram352_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0918487a384a190a1a981a381a0818031 box17503_15_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0 box17503_15_gram352_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a0 box17503_15_gram352_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2 box17503_15_gram352_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x7264426374a264927462643292a143818490 box17503_15_gram352_run32_eq (box17503_15_gram352_run40_eq)))))

def box17503_15_gram352 : Tree 11 := .close 41 0x7264426374a264927462643292a1438184909180429864a763a732a77296927690a2a692976292a172a142a121a0a28582a042a0a980a28574a174819081408182a0918487a384a190a1a981a381a0818031
private theorem box17503_15_gram352_checked : box17503_15_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram351_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram352_run (by decide +kernel)

private def box17503_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram351_right.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a081918474837183a08387a184a1a981a38143818031))).map Grid.toRows)
private def box17503_15_gram353_run0 : Option (Grid 11) := box17503_15_gram353_run0Rows.map Grid.ofRows
private theorem box17503_15_gram353_run0_eq : (box17503_15_gram351_right.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a081918474837183a08387a184a1a981a38143818031)) = box17503_15_gram353_run0 := by decide +kernel

private def box17503_15_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram353_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a08191847483))).map Grid.toRows)
private def box17503_15_gram353_run8 : Option (Grid 11) := box17503_15_gram353_run8Rows.map Grid.ofRows
private theorem box17503_15_gram353_run8_eq : (box17503_15_gram353_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a08191847483)) = box17503_15_gram353_run8 := by decide +kernel

private def box17503_15_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram353_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a0))).map Grid.toRows)
private def box17503_15_gram353_run16 : Option (Grid 11) := box17503_15_gram353_run16Rows.map Grid.ofRows
private theorem box17503_15_gram353_run16_eq : (box17503_15_gram353_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a0)) = box17503_15_gram353_run16 := by decide +kernel

private def box17503_15_gram353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram353_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5))).map Grid.toRows)
private def box17503_15_gram353_run24 : Option (Grid 11) := box17503_15_gram353_run24Rows.map Grid.ofRows
private theorem box17503_15_gram353_run24_eq : (box17503_15_gram353_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5)) = box17503_15_gram353_run24 := by decide +kernel

private def box17503_15_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram353_run24.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a03210))).map Grid.toRows)
private def box17503_15_gram353_run32 : Option (Grid 11) := box17503_15_gram353_run32Rows.map Grid.ofRows
private theorem box17503_15_gram353_run32_eq : (box17503_15_gram353_run24.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a03210)) = box17503_15_gram353_run32 := by decide +kernel

private def box17503_15_gram353_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram353_run32.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2))).map Grid.toRows)
private def box17503_15_gram353_run40 : Option (Grid 11) := box17503_15_gram353_run40Rows.map Grid.ofRows
private theorem box17503_15_gram353_run40_eq : (box17503_15_gram353_run32.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2)) = box17503_15_gram353_run40 := by decide +kernel

private def box17503_15_gram353_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram353_run40.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941))).map Grid.toRows)
private def box17503_15_gram353_run48 : Option (Grid 11) := box17503_15_gram353_run48Rows.map Grid.ofRows
private theorem box17503_15_gram353_run48_eq : (box17503_15_gram353_run40.bind (run row17503Orientation.signs 8 0xa4212130321032a9429692762176a285619472a19381a941)) = box17503_15_gram353_run48 := by decide +kernel

private def box17503_15_gram353_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram353_run48.bind (run row17503Orientation.signs 4 0xa4212130321032a9))).map Grid.toRows)
private def box17503_15_gram353_run56 : Option (Grid 11) := box17503_15_gram353_run56Rows.map Grid.ofRows
private theorem box17503_15_gram353_run56_eq : (box17503_15_gram353_run48.bind (run row17503Orientation.signs 4 0xa4212130321032a9)) = box17503_15_gram353_run56 := by decide +kernel

private theorem box17503_15_gram353_run : box17503_15_gram351_right.bind (run row17503Orientation.signs 60 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a081918474837183a08387a184a1a981a38143818031) = box17503_15_gram353_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a081918474837183a08387a184a1a981a38143818031 box17503_15_gram353_run0_eq (run_from_eq row17503Orientation.signs 8 44 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a08191847483 box17503_15_gram353_run8_eq (run_from_eq row17503Orientation.signs 8 36 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a0 box17503_15_gram353_run16_eq (run_from_eq row17503Orientation.signs 8 28 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5 box17503_15_gram353_run24_eq (run_from_eq row17503Orientation.signs 8 20 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a03210 box17503_15_gram353_run32_eq (run_from_eq row17503Orientation.signs 8 12 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2 box17503_15_gram353_run40_eq (run_from_eq row17503Orientation.signs 8 4 0xa4212130321032a9429692762176a285619472a19381a941 box17503_15_gram353_run48_eq (box17503_15_gram353_run56_eq)))))))

def box17503_15_gram353 : Tree 11 := .close 60 0xa4212130321032a9429692762176a285619472a19381a941823121a09180321064a77296a28590a2a692905297a174a192a1823121a032109276a285718397a1725182a021a087a5a28575a182a0a98051a8a285908182a042a0512050a890a140a1a081918474837183a08387a184a1a981a38143818031
private theorem box17503_15_gram353_checked : box17503_15_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram351_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram353_run (by decide +kernel)

def box17503_15_gram351 : Tree 11 := .split 6 0x9083938182a5a285918484a1 1 8 (141423225660397) box17503_15_gram352 box17503_15_gram353
private theorem box17503_15_gram351_checked : box17503_15_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram350_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram351_run box17503_15_gram351_left_eq box17503_15_gram351_right_eq box17503_15_gram352_checked box17503_15_gram353_checked

private def box17503_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram350_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_15_gram354_run0 : Option (Grid 11) := box17503_15_gram354_run0Rows.map Grid.ofRows
private theorem box17503_15_gram354_run0_eq : (box17503_15_gram350_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_15_gram354_run0 := by decide +kernel

private theorem box17503_15_gram354_run : box17503_15_gram350_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_15_gram354_run0 :=
  box17503_15_gram354_run0_eq

private def box17503_15_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram354_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram354_left : Option (Grid 11) := box17503_15_gram354_leftRows.map Grid.ofRows
private theorem box17503_15_gram354_left_eq : splitChild? row17503Orientation.signs box17503_15_gram354_run0 0 0 1 8 (141423225660397) false = box17503_15_gram354_left := by decide +kernel

private def box17503_15_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram354_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram354_right : Option (Grid 11) := box17503_15_gram354_rightRows.map Grid.ofRows
private theorem box17503_15_gram354_right_eq : splitChild? row17503Orientation.signs box17503_15_gram354_run0 0 0 1 8 (141423225660397) true = box17503_15_gram354_right := by decide +kernel

private def box17503_15_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram354_left.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a850a893849184518384a14381a0818031))).map Grid.toRows)
private def box17503_15_gram355_run0 : Option (Grid 11) := box17503_15_gram355_run0Rows.map Grid.ofRows
private theorem box17503_15_gram355_run0_eq : (box17503_15_gram354_left.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a850a893849184518384a14381a0818031)) = box17503_15_gram355_run0 := by decide +kernel

private def box17503_15_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram355_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a8))).map Grid.toRows)
private def box17503_15_gram355_run8 : Option (Grid 11) := box17503_15_gram355_run8Rows.map Grid.ofRows
private theorem box17503_15_gram355_run8_eq : (box17503_15_gram355_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a8)) = box17503_15_gram355_run8 := by decide +kernel

private def box17503_15_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram355_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a1))).map Grid.toRows)
private def box17503_15_gram355_run16 : Option (Grid 11) := box17503_15_gram355_run16Rows.map Grid.ofRows
private theorem box17503_15_gram355_run16_eq : (box17503_15_gram355_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a1)) = box17503_15_gram355_run16 := by decide +kernel

private def box17503_15_gram355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram355_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a1))).map Grid.toRows)
private def box17503_15_gram355_run24 : Option (Grid 11) := box17503_15_gram355_run24Rows.map Grid.ofRows
private theorem box17503_15_gram355_run24_eq : (box17503_15_gram355_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a121a0a92072969276a28597a1)) = box17503_15_gram355_run24 := by decide +kernel

private def box17503_15_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram355_run24.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_15_gram355_run32 : Option (Grid 11) := box17503_15_gram355_run32Rows.map Grid.ofRows
private theorem box17503_15_gram355_run32_eq : (box17503_15_gram355_run24.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_15_gram355_run32 := by decide +kernel

private theorem box17503_15_gram355_run : box17503_15_gram354_left.bind (run row17503Orientation.signs 34 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a850a893849184518384a14381a0818031) = box17503_15_gram355_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a850a893849184518384a14381a0818031 box17503_15_gram355_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a8 box17503_15_gram355_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a1 box17503_15_gram355_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a172a121a0a92072969276a28597a1 box17503_15_gram355_run24_eq (box17503_15_gram355_run32_eq))))

def box17503_15_gram355 : Tree 11 := .close 34 0x976297a192a172a121a0a92072969276a28597a192a1a251725182a021a0a980908475a190a1a9814081a2519031215075a851a850a893849184518384a14381a0818031
private theorem box17503_15_gram355_checked : box17503_15_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram354_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram355_run (by decide +kernel)

private def box17503_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram354_right.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a981408182a091a850a8908384a19381a0818031))).map Grid.toRows)
private def box17503_15_gram356_run0 : Option (Grid 11) := box17503_15_gram356_run0Rows.map Grid.ofRows
private theorem box17503_15_gram356_run0_eq : (box17503_15_gram354_right.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a981408182a091a850a8908384a19381a0818031)) = box17503_15_gram356_run0 := by decide +kernel

private def box17503_15_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram356_run0.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a9814081))).map Grid.toRows)
private def box17503_15_gram356_run8 : Option (Grid 11) := box17503_15_gram356_run8Rows.map Grid.ofRows
private theorem box17503_15_gram356_run8_eq : (box17503_15_gram356_run0.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a9814081)) = box17503_15_gram356_run8 := by decide +kernel

private def box17503_15_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram356_run8.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a285))).map Grid.toRows)
private def box17503_15_gram356_run16 : Option (Grid 11) := box17503_15_gram356_run16Rows.map Grid.ofRows
private theorem box17503_15_gram356_run16_eq : (box17503_15_gram356_run8.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a285)) = box17503_15_gram356_run16 := by decide +kernel

private def box17503_15_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram356_run16.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276))).map Grid.toRows)
private def box17503_15_gram356_run24 : Option (Grid 11) := box17503_15_gram356_run24Rows.map Grid.ofRows
private theorem box17503_15_gram356_run24_eq : (box17503_15_gram356_run16.bind (run row17503Orientation.signs 8 0xa9419140a920409892769184908490a272a1a94121a08490918040989276)) = box17503_15_gram356_run24 := by decide +kernel

private def box17503_15_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram356_run24.bind (run row17503Orientation.signs 7 0xa9419140a9204098927691849084))).map Grid.toRows)
private def box17503_15_gram356_run32 : Option (Grid 11) := box17503_15_gram356_run32Rows.map Grid.ofRows
private theorem box17503_15_gram356_run32_eq : (box17503_15_gram356_run24.bind (run row17503Orientation.signs 7 0xa9419140a9204098927691849084)) = box17503_15_gram356_run32 := by decide +kernel

private theorem box17503_15_gram356_run : box17503_15_gram354_right.bind (run row17503Orientation.signs 39 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a981408182a091a850a8908384a19381a0818031) = box17503_15_gram356_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a981408182a091a850a8908384a19381a0818031 box17503_15_gram356_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a9814081 box17503_15_gram356_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a285 box17503_15_gram356_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa9419140a920409892769184908490a272a1a94121a08490918040989276 box17503_15_gram356_run24_eq (box17503_15_gram356_run32_eq))))

def box17503_15_gram356 : Tree 11 := .close 39 0xa9419140a920409892769184908490a272a1a94121a08490918040989276a28590a2905292a172a182a021a0a28582a0a9809580a285908490a1a981408182a091a850a8908384a19381a0818031
private theorem box17503_15_gram356_checked : box17503_15_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram354_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram356_run (by decide +kernel)

def box17503_15_gram354 : Tree 11 := .split 2 0x53a8a381 1 8 (141423225660397) box17503_15_gram355 box17503_15_gram356
private theorem box17503_15_gram354_checked : box17503_15_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram350_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram354_run box17503_15_gram354_left_eq box17503_15_gram354_right_eq box17503_15_gram355_checked box17503_15_gram356_checked

def box17503_15_gram350 : Tree 11 := .split 3 0xa041408191a4 8 10 (-139702372770378) box17503_15_gram351 box17503_15_gram354
private theorem box17503_15_gram350_checked : box17503_15_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram344_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram350_run box17503_15_gram350_left_eq box17503_15_gram350_right_eq box17503_15_gram351_checked box17503_15_gram354_checked

def box17503_15_gram344 : Tree 11 := .split 1 0x8031 1 10 (90587810997658) box17503_15_gram345 box17503_15_gram350
private theorem box17503_15_gram344_checked : box17503_15_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram334_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram344_run box17503_15_gram344_left_eq box17503_15_gram344_right_eq box17503_15_gram345_checked box17503_15_gram350_checked

def box17503_15_gram334 : Tree 11 := .split 2 0x82a5a285 1 8 (129488755795221) box17503_15_gram335 box17503_15_gram344
private theorem box17503_15_gram334_checked : box17503_15_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram333_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram334_run box17503_15_gram334_left_eq box17503_15_gram334_right_eq box17503_15_gram335_checked box17503_15_gram344_checked

private def box17503_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram333_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_15_gram357_run0 : Option (Grid 11) := box17503_15_gram357_run0Rows.map Grid.ofRows
private theorem box17503_15_gram357_run0_eq : (box17503_15_gram333_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_15_gram357_run0 := by decide +kernel

private theorem box17503_15_gram357_run : box17503_15_gram333_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_15_gram357_run0 :=
  box17503_15_gram357_run0_eq

private def box17503_15_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram357_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram357_left : Option (Grid 11) := box17503_15_gram357_leftRows.map Grid.ofRows
private theorem box17503_15_gram357_left_eq : splitChild? row17503Orientation.signs box17503_15_gram357_run0 0 0 1 8 (129488755795221) false = box17503_15_gram357_left := by decide +kernel

private def box17503_15_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram357_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram357_right : Option (Grid 11) := box17503_15_gram357_rightRows.map Grid.ofRows
private theorem box17503_15_gram357_right_eq : splitChild? row17503Orientation.signs box17503_15_gram357_run0 0 0 1 8 (129488755795221) true = box17503_15_gram357_right := by decide +kernel

private def box17503_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram357_left.bind (run row17503Orientation.signs 5 0x51a050a8a08187318031))).map Grid.toRows)
private def box17503_15_gram358_run0 : Option (Grid 11) := box17503_15_gram358_run0Rows.map Grid.ofRows
private theorem box17503_15_gram358_run0_eq : (box17503_15_gram357_left.bind (run row17503Orientation.signs 5 0x51a050a8a08187318031)) = box17503_15_gram358_run0 := by decide +kernel

private theorem box17503_15_gram358_run : box17503_15_gram357_left.bind (run row17503Orientation.signs 5 0x51a050a8a08187318031) = box17503_15_gram358_run0 :=
  box17503_15_gram358_run0_eq

private def box17503_15_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram358_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram358_left : Option (Grid 11) := box17503_15_gram358_leftRows.map Grid.ofRows
private theorem box17503_15_gram358_left_eq : splitChild? row17503Orientation.signs box17503_15_gram358_run0 0 0 1 10 (90587810997658) false = box17503_15_gram358_left := by decide +kernel

private def box17503_15_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram358_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram358_right : Option (Grid 11) := box17503_15_gram358_rightRows.map Grid.ofRows
private theorem box17503_15_gram358_right_eq : splitChild? row17503Orientation.signs box17503_15_gram358_run0 0 0 1 10 (90587810997658) true = box17503_15_gram358_right := by decide +kernel

private def box17503_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram358_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram359_run0 : Option (Grid 11) := box17503_15_gram359_run0Rows.map Grid.ofRows
private theorem box17503_15_gram359_run0_eq : (box17503_15_gram358_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081a25175a851a8918487a384a1a381a081)) = box17503_15_gram359_run0 := by decide +kernel

private def box17503_15_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram359_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081))).map Grid.toRows)
private def box17503_15_gram359_run8 : Option (Grid 11) := box17503_15_gram359_run8Rows.map Grid.ofRows
private theorem box17503_15_gram359_run8_eq : (box17503_15_gram359_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081)) = box17503_15_gram359_run8 := by decide +kernel

private def box17503_15_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram359_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187))).map Grid.toRows)
private def box17503_15_gram359_run16 : Option (Grid 11) := box17503_15_gram359_run16Rows.map Grid.ofRows
private theorem box17503_15_gram359_run16_eq : (box17503_15_gram359_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187)) = box17503_15_gram359_run16 := by decide +kernel

private def box17503_15_gram359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram359_run16.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a28572859184))).map Grid.toRows)
private def box17503_15_gram359_run24 : Option (Grid 11) := box17503_15_gram359_run24Rows.map Grid.ofRows
private theorem box17503_15_gram359_run24_eq : (box17503_15_gram359_run16.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a28572859184)) = box17503_15_gram359_run24 := by decide +kernel

private theorem box17503_15_gram359_run : box17503_15_gram358_left.bind (run row17503Orientation.signs 31 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081a25175a851a8918487a384a1a381a081) = box17503_15_gram359_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081a25175a851a8918487a384a1a381a081 box17503_15_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081 box17503_15_gram359_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187 box17503_15_gram359_run16_eq (box17503_15_gram359_run24_eq)))

def box17503_15_gram359 : Tree 11 := .close 31 0xa21021a9a0879276a2857285918475a197818731703184a082a0a9805187a087a2857183708387a175a182a14081a25175a851a8918487a384a1a381a081
private theorem box17503_15_gram359_checked : box17503_15_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram358_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram359_run (by decide +kernel)

private def box17503_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram358_right.bind (run row17503Orientation.signs 8 0x8731a087718387a14081a25151a870a887a384a1a381a37151a0))).map Grid.toRows)
private def box17503_15_gram360_run0 : Option (Grid 11) := box17503_15_gram360_run0Rows.map Grid.ofRows
private theorem box17503_15_gram360_run0_eq : (box17503_15_gram358_right.bind (run row17503Orientation.signs 8 0x8731a087718387a14081a25151a870a887a384a1a381a37151a0)) = box17503_15_gram360_run0 := by decide +kernel

private def box17503_15_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram360_run0.bind (run row17503Orientation.signs 5 0x8731a087718387a14081))).map Grid.toRows)
private def box17503_15_gram360_run8 : Option (Grid 11) := box17503_15_gram360_run8Rows.map Grid.ofRows
private theorem box17503_15_gram360_run8_eq : (box17503_15_gram360_run0.bind (run row17503Orientation.signs 5 0x8731a087718387a14081)) = box17503_15_gram360_run8 := by decide +kernel

private theorem box17503_15_gram360_run : box17503_15_gram358_right.bind (run row17503Orientation.signs 13 0x8731a087718387a14081a25151a870a887a384a1a381a37151a0) = box17503_15_gram360_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8731a087718387a14081a25151a870a887a384a1a381a37151a0 box17503_15_gram360_run0_eq (box17503_15_gram360_run8_eq)

private def box17503_15_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram360_run8 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram360_left : Option (Grid 11) := box17503_15_gram360_leftRows.map Grid.ofRows
private theorem box17503_15_gram360_left_eq : splitChild? row17503Orientation.signs box17503_15_gram360_run8 0 0 8 10 (-115145091884018) false = box17503_15_gram360_left := by decide +kernel

private def box17503_15_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram360_run8 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram360_right : Option (Grid 11) := box17503_15_gram360_rightRows.map Grid.ofRows
private theorem box17503_15_gram360_right_eq : splitChild? row17503Orientation.signs box17503_15_gram360_run8 0 0 8 10 (-115145091884018) true = box17503_15_gram360_right := by decide +kernel

private def box17503_15_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram360_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1a25184a075a851a870a882a5408184a0))).map Grid.toRows)
private def box17503_15_gram361_run0 : Option (Grid 11) := box17503_15_gram361_run0Rows.map Grid.ofRows
private theorem box17503_15_gram361_run0_eq : (box17503_15_gram360_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1a25184a075a851a870a882a5408184a0)) = box17503_15_gram361_run0 := by decide +kernel

private def box17503_15_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram361_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1))).map Grid.toRows)
private def box17503_15_gram361_run8 : Option (Grid 11) := box17503_15_gram361_run8Rows.map Grid.ofRows
private theorem box17503_15_gram361_run8_eq : (box17503_15_gram361_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1)) = box17503_15_gram361_run8 := by decide +kernel

private def box17503_15_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram361_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a28572859184a981))).map Grid.toRows)
private def box17503_15_gram361_run16 : Option (Grid 11) := box17503_15_gram361_run16Rows.map Grid.ofRows
private theorem box17503_15_gram361_run16_eq : (box17503_15_gram361_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a28572859184a981)) = box17503_15_gram361_run16 := by decide +kernel

private def box17503_15_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram361_run16.bind (run row17503Orientation.signs 3 0x92a1a291a921))).map Grid.toRows)
private def box17503_15_gram361_run24 : Option (Grid 11) := box17503_15_gram361_run24Rows.map Grid.ofRows
private theorem box17503_15_gram361_run24_eq : (box17503_15_gram361_run16.bind (run row17503Orientation.signs 3 0x92a1a291a921)) = box17503_15_gram361_run24 := by decide +kernel

private theorem box17503_15_gram361_run : box17503_15_gram360_left.bind (run row17503Orientation.signs 27 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1a25184a075a851a870a882a5408184a0) = box17503_15_gram361_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1a25184a075a851a870a882a5408184a0 box17503_15_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1 box17503_15_gram361_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x92a1a291a9212130321021a99276a28572859184a981 box17503_15_gram361_run16_eq (box17503_15_gram361_run24_eq)))

def box17503_15_gram361 : Tree 11 := .close 27 0x92a1a291a9212130321021a99276a28572859184a981978184a082a0a087a285918475a182a1a25184a075a851a870a882a5408184a0
private theorem box17503_15_gram361_checked : box17503_15_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram361_run (by decide +kernel)

private def box17503_15_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram360_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a28591847183708387a184a182a1a081408184a0))).map Grid.toRows)
private def box17503_15_gram362_run0 : Option (Grid 11) := box17503_15_gram362_run0Rows.map Grid.ofRows
private theorem box17503_15_gram362_run0_eq : (box17503_15_gram360_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a28591847183708387a184a182a1a081408184a0)) = box17503_15_gram362_run0 := by decide +kernel

private def box17503_15_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram362_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a2859184))).map Grid.toRows)
private def box17503_15_gram362_run8 : Option (Grid 11) := box17503_15_gram362_run8Rows.map Grid.ofRows
private theorem box17503_15_gram362_run8_eq : (box17503_15_gram362_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a2859184)) = box17503_15_gram362_run8 := by decide +kernel

private def box17503_15_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram362_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781))).map Grid.toRows)
private def box17503_15_gram362_run16 : Option (Grid 11) := box17503_15_gram362_run16Rows.map Grid.ofRows
private theorem box17503_15_gram362_run16_eq : (box17503_15_gram362_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781)) = box17503_15_gram362_run16 := by decide +kernel

private def box17503_15_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram362_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_15_gram362_run24 : Option (Grid 11) := box17503_15_gram362_run24Rows.map Grid.ofRows
private theorem box17503_15_gram362_run24_eq : (box17503_15_gram362_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_15_gram362_run24 := by decide +kernel

private theorem box17503_15_gram362_run : box17503_15_gram360_right.bind (run row17503Orientation.signs 25 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a28591847183708387a184a182a1a081408184a0) = box17503_15_gram362_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a28591847183708387a184a182a1a081408184a0 box17503_15_gram362_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a2859184 box17503_15_gram362_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9a0879276a28572859184a9819781 box17503_15_gram362_run16_eq (box17503_15_gram362_run24_eq)))

def box17503_15_gram362 : Tree 11 := .close 25 0xa21021a9a0879276a28572859184a98197818731703184a082a075a8a087a28591847183708387a184a182a1a081408184a0
private theorem box17503_15_gram362_checked : box17503_15_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram362_run (by decide +kernel)

def box17503_15_gram360 : Tree 11 := .split 13 0x8731a087718387a14081a25151a870a887a384a1a381a37151a0 8 10 (-115145091884018) box17503_15_gram361 box17503_15_gram362
private theorem box17503_15_gram360_checked : box17503_15_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram358_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram360_run box17503_15_gram360_left_eq box17503_15_gram360_right_eq box17503_15_gram361_checked box17503_15_gram362_checked

def box17503_15_gram358 : Tree 11 := .split 5 0x51a050a8a08187318031 1 10 (90587810997658) box17503_15_gram359 box17503_15_gram360
private theorem box17503_15_gram358_checked : box17503_15_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram357_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram358_run box17503_15_gram358_left_eq box17503_15_gram358_right_eq box17503_15_gram359_checked box17503_15_gram360_checked

private def box17503_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram357_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram363_run0 : Option (Grid 11) := box17503_15_gram363_run0Rows.map Grid.ofRows
private theorem box17503_15_gram363_run0_eq : (box17503_15_gram357_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram363_run0 := by decide +kernel

private theorem box17503_15_gram363_run : box17503_15_gram357_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram363_run0 :=
  box17503_15_gram363_run0_eq

private def box17503_15_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram363_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram363_left : Option (Grid 11) := box17503_15_gram363_leftRows.map Grid.ofRows
private theorem box17503_15_gram363_left_eq : splitChild? row17503Orientation.signs box17503_15_gram363_run0 0 0 1 10 (90587810997658) false = box17503_15_gram363_left := by decide +kernel

private def box17503_15_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram363_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram363_right : Option (Grid 11) := box17503_15_gram363_rightRows.map Grid.ofRows
private theorem box17503_15_gram363_right_eq : splitChild? row17503Orientation.signs box17503_15_gram363_run0 0 0 1 10 (90587810997658) true = box17503_15_gram363_right := by decide +kernel

private def box17503_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram363_left.bind (run row17503Orientation.signs 5 0x5183408153a884a1a381))).map Grid.toRows)
private def box17503_15_gram364_run0 : Option (Grid 11) := box17503_15_gram364_run0Rows.map Grid.ofRows
private theorem box17503_15_gram364_run0_eq : (box17503_15_gram363_left.bind (run row17503Orientation.signs 5 0x5183408153a884a1a381)) = box17503_15_gram364_run0 := by decide +kernel

private theorem box17503_15_gram364_run : box17503_15_gram363_left.bind (run row17503Orientation.signs 5 0x5183408153a884a1a381) = box17503_15_gram364_run0 :=
  box17503_15_gram364_run0_eq

private def box17503_15_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram364_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram364_left : Option (Grid 11) := box17503_15_gram364_leftRows.map Grid.ofRows
private theorem box17503_15_gram364_left_eq : splitChild? row17503Orientation.signs box17503_15_gram364_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram364_left := by decide +kernel

private def box17503_15_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram364_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram364_right : Option (Grid 11) := box17503_15_gram364_rightRows.map Grid.ofRows
private theorem box17503_15_gram364_right_eq : splitChild? row17503Orientation.signs box17503_15_gram364_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram364_right := by decide +kernel

private def box17503_15_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram364_left.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041a98051a882a5918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram365_run0 : Option (Grid 11) := box17503_15_gram365_run0Rows.map Grid.ofRows
private theorem box17503_15_gram365_run0_eq : (box17503_15_gram364_left.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041a98051a882a5918487a384a1a381a081)) = box17503_15_gram365_run0 := by decide +kernel

private def box17503_15_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram365_run0.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041))).map Grid.toRows)
private def box17503_15_gram365_run8 : Option (Grid 11) := box17503_15_gram365_run8Rows.map Grid.ofRows
private theorem box17503_15_gram365_run8_eq : (box17503_15_gram365_run0.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041)) = box17503_15_gram365_run8 := by decide +kernel

private def box17503_15_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram365_run8.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a0))).map Grid.toRows)
private def box17503_15_gram365_run16 : Option (Grid 11) := box17503_15_gram365_run16Rows.map Grid.ofRows
private theorem box17503_15_gram365_run16_eq : (box17503_15_gram365_run8.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a0)) = box17503_15_gram365_run16 := by decide +kernel

private def box17503_15_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram365_run16.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a98032404298))).map Grid.toRows)
private def box17503_15_gram365_run24 : Option (Grid 11) := box17503_15_gram365_run24Rows.map Grid.ofRows
private theorem box17503_15_gram365_run24_eq : (box17503_15_gram365_run16.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a19381a32121a0a98032404298)) = box17503_15_gram365_run24 := by decide +kernel

private def box17503_15_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram365_run24.bind (run row17503Orientation.signs 3 0x918393a2a942))).map Grid.toRows)
private def box17503_15_gram365_run32 : Option (Grid 11) := box17503_15_gram365_run32Rows.map Grid.ofRows
private theorem box17503_15_gram365_run32_eq : (box17503_15_gram365_run24.bind (run row17503Orientation.signs 3 0x918393a2a942)) = box17503_15_gram365_run32 := by decide +kernel

private theorem box17503_15_gram365_run : box17503_15_gram364_left.bind (run row17503Orientation.signs 35 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041a98051a882a5918487a384a1a381a081) = box17503_15_gram365_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041a98051a882a5918487a384a1a381a081 box17503_15_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041 box17503_15_gram365_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a0 box17503_15_gram365_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x918393a2a94292a142a19381a32121a0a98032404298 box17503_15_gram365_run24_eq (box17503_15_gram365_run32_eq))))

def box17503_15_gram365 : Tree 11 := .close 35 0x918393a2a94292a142a19381a32121a0a980324042989276a28592a172a182a021a0a28582a042a0a285978182a087a14381a2519041a98051a882a5918487a384a1a381a081
private theorem box17503_15_gram365_checked : box17503_15_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram364_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram365_run (by decide +kernel)

private def box17503_15_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram364_right.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a14081a25184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram366_run0 : Option (Grid 11) := box17503_15_gram366_run0Rows.map Grid.ofRows
private theorem box17503_15_gram366_run0_eq : (box17503_15_gram364_right.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a14081a25184a051a887a384a1a381a081)) = box17503_15_gram366_run0 := by decide +kernel

private def box17503_15_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram366_run0.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a1))).map Grid.toRows)
private def box17503_15_gram366_run8 : Option (Grid 11) := box17503_15_gram366_run8Rows.map Grid.ofRows
private theorem box17503_15_gram366_run8_eq : (box17503_15_gram366_run0.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a1)) = box17503_15_gram366_run8 := by decide +kernel

private def box17503_15_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram366_run8.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981))).map Grid.toRows)
private def box17503_15_gram366_run16 : Option (Grid 11) := box17503_15_gram366_run16Rows.map Grid.ofRows
private theorem box17503_15_gram366_run16_eq : (box17503_15_gram366_run8.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981)) = box17503_15_gram366_run16 := by decide +kernel

private def box17503_15_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram366_run16.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a03210))).map Grid.toRows)
private def box17503_15_gram366_run24 : Option (Grid 11) := box17503_15_gram366_run24Rows.map Grid.ofRows
private theorem box17503_15_gram366_run24_eq : (box17503_15_gram366_run16.bind (run row17503Orientation.signs 8 0xa1949183934242a14381a92142a021a03210)) = box17503_15_gram366_run24 := by decide +kernel

private def box17503_15_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram366_run24.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_15_gram366_run32 : Option (Grid 11) := box17503_15_gram366_run32Rows.map Grid.ofRows
private theorem box17503_15_gram366_run32_eq : (box17503_15_gram366_run24.bind (run row17503Orientation.signs 1 0xa194)) = box17503_15_gram366_run32 := by decide +kernel

private theorem box17503_15_gram366_run : box17503_15_gram364_right.bind (run row17503Orientation.signs 33 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a14081a25184a051a887a384a1a381a081) = box17503_15_gram366_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a14081a25184a051a887a384a1a381a081 box17503_15_gram366_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a1 box17503_15_gram366_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981 box17503_15_gram366_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa1949183934242a14381a92142a021a03210 box17503_15_gram366_run24_eq (box17503_15_gram366_run32_eq))))

def box17503_15_gram366 : Tree 11 := .close 33 0xa1949183934242a14381a92142a021a0321021a942989276a2857285918475a1a981978184a082a0a08791847183708387a14081a25184a051a887a384a1a381a081
private theorem box17503_15_gram366_checked : box17503_15_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram364_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram366_run (by decide +kernel)

def box17503_15_gram364 : Tree 11 := .split 5 0x5183408153a884a1a381 8 10 (-115145091884018) box17503_15_gram365 box17503_15_gram366
private theorem box17503_15_gram364_checked : box17503_15_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram363_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram364_run box17503_15_gram364_left_eq box17503_15_gram364_right_eq box17503_15_gram365_checked box17503_15_gram366_checked

private def box17503_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram363_right.bind (run row17503Orientation.signs 4 0x408151a484a1a371))).map Grid.toRows)
private def box17503_15_gram367_run0 : Option (Grid 11) := box17503_15_gram367_run0Rows.map Grid.ofRows
private theorem box17503_15_gram367_run0_eq : (box17503_15_gram363_right.bind (run row17503Orientation.signs 4 0x408151a484a1a371)) = box17503_15_gram367_run0 := by decide +kernel

private theorem box17503_15_gram367_run : box17503_15_gram363_right.bind (run row17503Orientation.signs 4 0x408151a484a1a371) = box17503_15_gram367_run0 :=
  box17503_15_gram367_run0_eq

private def box17503_15_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram367_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram367_left : Option (Grid 11) := box17503_15_gram367_leftRows.map Grid.ofRows
private theorem box17503_15_gram367_left_eq : splitChild? row17503Orientation.signs box17503_15_gram367_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram367_left := by decide +kernel

private def box17503_15_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram367_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram367_right : Option (Grid 11) := box17503_15_gram367_rightRows.map Grid.ofRows
private theorem box17503_15_gram367_right_eq : splitChild? row17503Orientation.signs box17503_15_gram367_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram367_right := by decide +kernel

private def box17503_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram367_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a85183904153a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram368_run0 : Option (Grid 11) := box17503_15_gram368_run0Rows.map Grid.ofRows
private theorem box17503_15_gram368_run0_eq : (box17503_15_gram367_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a85183904153a850a8918484a1a381a081)) = box17503_15_gram368_run0 := by decide +kernel

private def box17503_15_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram368_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a8))).map Grid.toRows)
private def box17503_15_gram368_run8 : Option (Grid 11) := box17503_15_gram368_run8Rows.map Grid.ofRows
private theorem box17503_15_gram368_run8_eq : (box17503_15_gram368_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a8)) = box17503_15_gram368_run8 := by decide +kernel

private def box17503_15_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram368_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram368_run16 : Option (Grid 11) := box17503_15_gram368_run16Rows.map Grid.ofRows
private theorem box17503_15_gram368_run16_eq : (box17503_15_gram368_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a285)) = box17503_15_gram368_run16 := by decide +kernel

private def box17503_15_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram368_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2))).map Grid.toRows)
private def box17503_15_gram368_run24 : Option (Grid 11) := box17503_15_gram368_run24Rows.map Grid.ofRows
private theorem box17503_15_gram368_run24_eq : (box17503_15_gram368_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2)) = box17503_15_gram368_run24 := by decide +kernel

private def box17503_15_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram368_run24.bind (run row17503Orientation.signs 7 0x908490a240a1a941a0418490a980))).map Grid.toRows)
private def box17503_15_gram368_run32 : Option (Grid 11) := box17503_15_gram368_run32Rows.map Grid.ofRows
private theorem box17503_15_gram368_run32_eq : (box17503_15_gram368_run24.bind (run row17503Orientation.signs 7 0x908490a240a1a941a0418490a980)) = box17503_15_gram368_run32 := by decide +kernel

private theorem box17503_15_gram368_run : box17503_15_gram367_left.bind (run row17503Orientation.signs 39 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a85183904153a850a8918484a1a381a081) = box17503_15_gram368_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a85183904153a850a8918484a1a381a081 box17503_15_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a8 box17503_15_gram368_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a285 box17503_15_gram368_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2 box17503_15_gram368_run24_eq (box17503_15_gram368_run32_eq))))

def box17503_15_gram368 : Tree 11 := .close 39 0x908490a240a1a941a0418490a980409891a290a2905292a190a1a94191a2a94191a2927672a121a0a28582a0a28582a0a28582a0a28582a0a251a98051a85183904153a850a8918484a1a381a081
private theorem box17503_15_gram368_checked : box17503_15_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram367_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram368_run (by decide +kernel)

private def box17503_15_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram367_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a14081a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram369_run0 : Option (Grid 11) := box17503_15_gram369_run0Rows.map Grid.ofRows
private theorem box17503_15_gram369_run0_eq : (box17503_15_gram367_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a14081a25151a8918487a384a1a381a081)) = box17503_15_gram369_run0 := by decide +kernel

private def box17503_15_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram369_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a1))).map Grid.toRows)
private def box17503_15_gram369_run8 : Option (Grid 11) := box17503_15_gram369_run8Rows.map Grid.ofRows
private theorem box17503_15_gram369_run8_eq : (box17503_15_gram369_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a1)) = box17503_15_gram369_run8 := by decide +kernel

private def box17503_15_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram369_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a0))).map Grid.toRows)
private def box17503_15_gram369_run16 : Option (Grid 11) := box17503_15_gram369_run16Rows.map Grid.ofRows
private theorem box17503_15_gram369_run16_eq : (box17503_15_gram369_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a0)) = box17503_15_gram369_run16 := by decide +kernel

private def box17503_15_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram369_run16.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0))).map Grid.toRows)
private def box17503_15_gram369_run24 : Option (Grid 11) := box17503_15_gram369_run24Rows.map Grid.ofRows
private theorem box17503_15_gram369_run24_eq : (box17503_15_gram369_run16.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1978182a091a221a0)) = box17503_15_gram369_run24 := by decide +kernel

private def box17503_15_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram369_run24.bind (run row17503Orientation.signs 3 0xa14221a04298))).map Grid.toRows)
private def box17503_15_gram369_run32 : Option (Grid 11) := box17503_15_gram369_run32Rows.map Grid.ofRows
private theorem box17503_15_gram369_run32_eq : (box17503_15_gram369_run24.bind (run row17503Orientation.signs 3 0xa14221a04298)) = box17503_15_gram369_run32 := by decide +kernel

private theorem box17503_15_gram369_run : box17503_15_gram367_right.bind (run row17503Orientation.signs 35 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a14081a25151a8918487a384a1a381a081) = box17503_15_gram369_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a14081a25151a8918487a384a1a381a081 box17503_15_gram369_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a1 box17503_15_gram369_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a0 box17503_15_gram369_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa14221a042989276a28592a172a1978182a091a221a0 box17503_15_gram369_run24_eq (box17503_15_gram369_run32_eq))))

def box17503_15_gram369 : Tree 11 := .close 35 0xa14221a042989276a28592a172a1978182a091a221a0a9809276a285904372a184a082a042a021a0a28582a0a2854381904182a087a14081a25151a8918487a384a1a381a081
private theorem box17503_15_gram369_checked : box17503_15_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram367_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram369_run (by decide +kernel)

def box17503_15_gram367 : Tree 11 := .split 4 0x408151a484a1a371 8 10 (-115145091884018) box17503_15_gram368 box17503_15_gram369
private theorem box17503_15_gram367_checked : box17503_15_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram363_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram367_run box17503_15_gram367_left_eq box17503_15_gram367_right_eq box17503_15_gram368_checked box17503_15_gram369_checked

def box17503_15_gram363 : Tree 11 := .split 1 0x8031 1 10 (90587810997658) box17503_15_gram364 box17503_15_gram367
private theorem box17503_15_gram363_checked : box17503_15_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram357_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram363_run box17503_15_gram363_left_eq box17503_15_gram363_right_eq box17503_15_gram364_checked box17503_15_gram367_checked

def box17503_15_gram357 : Tree 11 := .split 3 0xa041408184a1 1 8 (129488755795221) box17503_15_gram358 box17503_15_gram363
private theorem box17503_15_gram357_checked : box17503_15_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram333_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram357_run box17503_15_gram357_left_eq box17503_15_gram357_right_eq box17503_15_gram358_checked box17503_15_gram363_checked

def box17503_15_gram333 : Tree 11 := .split 0 0x0 8 10 (-127423732327198) box17503_15_gram334 box17503_15_gram357
theorem box17503_15_gram333_checked : box17503_15_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram315_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram333_run box17503_15_gram333_left_eq box17503_15_gram333_right_eq box17503_15_gram334_checked box17503_15_gram357_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
