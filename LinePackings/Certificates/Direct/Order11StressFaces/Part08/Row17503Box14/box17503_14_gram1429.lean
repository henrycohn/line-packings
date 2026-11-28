module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram1429_run : box17503_14_gram1401_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1401_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1401_right

private def box17503_14_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1401_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1429_left : Option (Grid 11) := box17503_14_gram1429_leftRows.map Grid.ofRows
private theorem box17503_14_gram1429_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1401_right 0 0 1 8 (128795131357800) false = box17503_14_gram1429_left := by decide +kernel

private def box17503_14_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1401_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1429_right : Option (Grid 11) := box17503_14_gram1429_rightRows.map Grid.ofRows
private theorem box17503_14_gram1429_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1401_right 0 0 1 8 (128795131357800) true = box17503_14_gram1429_right := by decide +kernel

private def box17503_14_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1429_left.bind (run row17503Orientation.signs 8 0x90844081904184a0408184a0a08140818031))).map Grid.toRows)
private def box17503_14_gram1430_run0 : Option (Grid 11) := box17503_14_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1430_run0_eq : (box17503_14_gram1429_left.bind (run row17503Orientation.signs 8 0x90844081904184a0408184a0a08140818031)) = box17503_14_gram1430_run0 := by decide +kernel

private def box17503_14_gram1430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1430_run0.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_14_gram1430_run8 : Option (Grid 11) := box17503_14_gram1430_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1430_run8_eq : (box17503_14_gram1430_run0.bind (run row17503Orientation.signs 1 0x9084)) = box17503_14_gram1430_run8 := by decide +kernel

private theorem box17503_14_gram1430_run : box17503_14_gram1429_left.bind (run row17503Orientation.signs 9 0x90844081904184a0408184a0a08140818031) = box17503_14_gram1430_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90844081904184a0408184a0a08140818031 box17503_14_gram1430_run0_eq (box17503_14_gram1430_run8_eq)

private def box17503_14_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1430_run8 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1430_left : Option (Grid 11) := box17503_14_gram1430_leftRows.map Grid.ofRows
private theorem box17503_14_gram1430_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1430_run8 0 0 1 10 (139024183135517) false = box17503_14_gram1430_left := by decide +kernel

private def box17503_14_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1430_run8 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1430_right : Option (Grid 11) := box17503_14_gram1430_rightRows.map Grid.ofRows
private theorem box17503_14_gram1430_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1430_run8 0 0 1 10 (139024183135517) true = box17503_14_gram1430_right := by decide +kernel

private def box17503_14_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1430_left.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580a28582a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_14_gram1431_run0 : Option (Grid 11) := box17503_14_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1431_run0_eq : (box17503_14_gram1430_left.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580a28582a04081a25184a051a850a8a081)) = box17503_14_gram1431_run0 := by decide +kernel

private def box17503_14_gram1431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1431_run0.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580))).map Grid.toRows)
private def box17503_14_gram1431_run8 : Option (Grid 11) := box17503_14_gram1431_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1431_run8_eq : (box17503_14_gram1431_run0.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580)) = box17503_14_gram1431_run8 := by decide +kernel

private def box17503_14_gram1431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1431_run8.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298))).map Grid.toRows)
private def box17503_14_gram1431_run16 : Option (Grid 11) := box17503_14_gram1431_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1431_run16_eq : (box17503_14_gram1431_run8.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298)) = box17503_14_gram1431_run16 := by decide +kernel

private def box17503_14_gram1431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1431_run16.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1))).map Grid.toRows)
private def box17503_14_gram1431_run24 : Option (Grid 11) := box17503_14_gram1431_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1431_run24_eq : (box17503_14_gram1431_run16.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1)) = box17503_14_gram1431_run24 := by decide +kernel

private def box17503_14_gram1431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1431_run24.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a09580))).map Grid.toRows)
private def box17503_14_gram1431_run32 : Option (Grid 11) := box17503_14_gram1431_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1431_run32_eq : (box17503_14_gram1431_run24.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a09580)) = box17503_14_gram1431_run32 := by decide +kernel

private def box17503_14_gram1431_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1431_run32.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a49762))).map Grid.toRows)
private def box17503_14_gram1431_run40 : Option (Grid 11) := box17503_14_gram1431_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1431_run40_eq : (box17503_14_gram1431_run32.bind (run row17503Orientation.signs 8 0x729192719761726121a0918061206198a28591a421a49762)) = box17503_14_gram1431_run40 := by decide +kernel

private def box17503_14_gram1431_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1431_run40.bind (run row17503Orientation.signs 4 0x7291927197617261))).map Grid.toRows)
private def box17503_14_gram1431_run48 : Option (Grid 11) := box17503_14_gram1431_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1431_run48_eq : (box17503_14_gram1431_run40.bind (run row17503Orientation.signs 4 0x7291927197617261)) = box17503_14_gram1431_run48 := by decide +kernel

private theorem box17503_14_gram1431_run : box17503_14_gram1430_left.bind (run row17503Orientation.signs 52 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580a28582a04081a25184a051a850a8a081) = box17503_14_gram1431_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580a28582a04081a25184a051a850a8a081 box17503_14_gram1431_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580 box17503_14_gram1431_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298 box17503_14_gram1431_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1 box17503_14_gram1431_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a09580 box17503_14_gram1431_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x729192719761726121a0918061206198a28591a421a49762 box17503_14_gram1431_run40_eq (box17503_14_gram1431_run48_eq))))))

def box17503_14_gram1431 : Tree 11 := .close 52 0x729192719761726121a0918061206198a28591a421a4976286529052603292a172a182a021a095803240a92042987296a28521a4905292a1a98143819081408182a042a021a04298a285928582a0a285918484a082a09580a28582a04081a25184a051a850a8a081
private theorem box17503_14_gram1431_checked : box17503_14_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1430_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1431_run (by decide +kernel)

private def box17503_14_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1430_right.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a09580a28582a0a25151a850a851a4a041))).map Grid.toRows)
private def box17503_14_gram1432_run0 : Option (Grid 11) := box17503_14_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1432_run0_eq : (box17503_14_gram1430_right.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a09580a28582a0a25151a850a851a4a041)) = box17503_14_gram1432_run0 := by decide +kernel

private def box17503_14_gram1432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1432_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a0))).map Grid.toRows)
private def box17503_14_gram1432_run8 : Option (Grid 11) := box17503_14_gram1432_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1432_run8_eq : (box17503_14_gram1432_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a0)) = box17503_14_gram1432_run8 := by decide +kernel

private def box17503_14_gram1432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1432_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a28592859184))).map Grid.toRows)
private def box17503_14_gram1432_run16 : Option (Grid 11) := box17503_14_gram1432_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1432_run16_eq : (box17503_14_gram1432_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a28592859184)) = box17503_14_gram1432_run16 := by decide +kernel

private def box17503_14_gram1432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1432_run16.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981))).map Grid.toRows)
private def box17503_14_gram1432_run24 : Option (Grid 11) := box17503_14_gram1432_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1432_run24_eq : (box17503_14_gram1432_run16.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981)) = box17503_14_gram1432_run24 := by decide +kernel

private def box17503_14_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1432_run24.bind (run row17503Orientation.signs 6 0xa941a921918091a4905292a1))).map Grid.toRows)
private def box17503_14_gram1432_run32 : Option (Grid 11) := box17503_14_gram1432_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1432_run32_eq : (box17503_14_gram1432_run24.bind (run row17503Orientation.signs 6 0xa941a921918091a4905292a1)) = box17503_14_gram1432_run32 := by decide +kernel

private theorem box17503_14_gram1432_run : box17503_14_gram1430_right.bind (run row17503Orientation.signs 38 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a09580a28582a0a25151a850a851a4a041) = box17503_14_gram1432_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a09580a28582a0a25151a850a851a4a041 box17503_14_gram1432_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a0 box17503_14_gram1432_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a28592859184 box17503_14_gram1432_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981 box17503_14_gram1432_run24_eq (box17503_14_gram1432_run32_eq))))

def box17503_14_gram1432 : Tree 11 := .close 38 0xa941a921918091a4905292a19580a920a28521a49582905292a1a981908182a042a021a04298a2859285918484a082a0a28582a0a285408184a082a09580a28582a0a25151a850a851a4a041
private theorem box17503_14_gram1432_checked : box17503_14_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1430_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1432_run (by decide +kernel)

def box17503_14_gram1430 : Tree 11 := .split 9 0x90844081904184a0408184a0a08140818031 1 10 (139024183135517) box17503_14_gram1431 box17503_14_gram1432
private theorem box17503_14_gram1430_checked : box17503_14_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1429_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1430_run box17503_14_gram1430_left_eq box17503_14_gram1430_right_eq box17503_14_gram1431_checked box17503_14_gram1432_checked

private def box17503_14_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1429_right.bind (run row17503Orientation.signs 3 0xa081a0838031))).map Grid.toRows)
private def box17503_14_gram1433_run0 : Option (Grid 11) := box17503_14_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1433_run0_eq : (box17503_14_gram1429_right.bind (run row17503Orientation.signs 3 0xa081a0838031)) = box17503_14_gram1433_run0 := by decide +kernel

private theorem box17503_14_gram1433_run : box17503_14_gram1429_right.bind (run row17503Orientation.signs 3 0xa081a0838031) = box17503_14_gram1433_run0 :=
  box17503_14_gram1433_run0_eq

private def box17503_14_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1433_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1433_left : Option (Grid 11) := box17503_14_gram1433_leftRows.map Grid.ofRows
private theorem box17503_14_gram1433_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1433_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1433_left := by decide +kernel

private def box17503_14_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1433_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1433_right : Option (Grid 11) := box17503_14_gram1433_rightRows.map Grid.ofRows
private theorem box17503_14_gram1433_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1433_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1433_right := by decide +kernel

private def box17503_14_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1433_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_14_gram1434_run0 : Option (Grid 11) := box17503_14_gram1434_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1434_run0_eq : (box17503_14_gram1433_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_14_gram1434_run0 := by decide +kernel

private theorem box17503_14_gram1434_run : box17503_14_gram1433_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_14_gram1434_run0 :=
  box17503_14_gram1434_run0_eq

private def box17503_14_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1434_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1434_left : Option (Grid 11) := box17503_14_gram1434_leftRows.map Grid.ofRows
private theorem box17503_14_gram1434_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1434_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1434_left := by decide +kernel

private def box17503_14_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1434_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1434_right : Option (Grid 11) := box17503_14_gram1434_rightRows.map Grid.ofRows
private theorem box17503_14_gram1434_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1434_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1434_right := by decide +kernel

private def box17503_14_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1434_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a04081a25151a884a1))).map Grid.toRows)
private def box17503_14_gram1435_run0 : Option (Grid 11) := box17503_14_gram1435_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1435_run0_eq : (box17503_14_gram1434_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a04081a25151a884a1)) = box17503_14_gram1435_run0 := by decide +kernel

private def box17503_14_gram1435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1435_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1435_run8 : Option (Grid 11) := box17503_14_gram1435_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1435_run8_eq : (box17503_14_gram1435_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1435_run8 := by decide +kernel

private theorem box17503_14_gram1435_run : box17503_14_gram1434_left.bind (run row17503Orientation.signs 9 0xa28582a0a285904182a04081a25151a884a1) = box17503_14_gram1435_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a285904182a04081a25151a884a1 box17503_14_gram1435_run0_eq (box17503_14_gram1435_run8_eq)

private def box17503_14_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1435_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1435_left : Option (Grid 11) := box17503_14_gram1435_leftRows.map Grid.ofRows
private theorem box17503_14_gram1435_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1435_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1435_left := by decide +kernel

private def box17503_14_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1435_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1435_right : Option (Grid 11) := box17503_14_gram1435_rightRows.map Grid.ofRows
private theorem box17503_14_gram1435_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1435_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1435_right := by decide +kernel

private def box17503_14_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1435_left.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1436_run0 : Option (Grid 11) := box17503_14_gram1436_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1436_run0_eq : (box17503_14_gram1435_left.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0)) = box17503_14_gram1436_run0 := by decide +kernel

private def box17503_14_gram1436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1436_run0.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1436_run8 : Option (Grid 11) := box17503_14_gram1436_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1436_run8_eq : (box17503_14_gram1436_run0.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a285)) = box17503_14_gram1436_run8 := by decide +kernel

private def box17503_14_gram1436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1436_run8.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a2859184908495439582905254a192a1a981938143814081))).map Grid.toRows)
private def box17503_14_gram1436_run16 : Option (Grid 11) := box17503_14_gram1436_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1436_run16_eq : (box17503_14_gram1436_run8.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a2859184908495439582905254a192a1a981938143814081)) = box17503_14_gram1436_run16 := by decide +kernel

private def box17503_14_gram1436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1436_run16.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a285918490849543))).map Grid.toRows)
private def box17503_14_gram1436_run24 : Option (Grid 11) := box17503_14_gram1436_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1436_run24_eq : (box17503_14_gram1436_run16.bind (run row17503Orientation.signs 8 0x905292a1908121a09180a940a285918490849543)) = box17503_14_gram1436_run24 := by decide +kernel

private def box17503_14_gram1436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1436_run24.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_14_gram1436_run32 : Option (Grid 11) := box17503_14_gram1436_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1436_run32_eq : (box17503_14_gram1436_run24.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_14_gram1436_run32 := by decide +kernel

private theorem box17503_14_gram1436_run : box17503_14_gram1435_left.bind (run row17503Orientation.signs 34 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0) = box17503_14_gram1436_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0 box17503_14_gram1436_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a285 box17503_14_gram1436_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1908121a09180a940a2859184908495439582905254a192a1a981938143814081 box17503_14_gram1436_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1908121a09180a940a285918490849543 box17503_14_gram1436_run24_eq (box17503_14_gram1436_run32_eq))))

def box17503_14_gram1436 : Tree 11 := .close 34 0x905292a1908121a09180a940a2859184908495439582905254a192a1a98193814381408184a082a021a0958053a851a850a8a2859184908484a1a381a0814081803182a0
private theorem box17503_14_gram1436_checked : box17503_14_gram1436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1435_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1436_run (by decide +kernel)

private def box17503_14_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1435_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8a2859184908484a1a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1437_run0 : Option (Grid 11) := box17503_14_gram1437_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1437_run0_eq : (box17503_14_gram1435_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8a2859184908484a1a0814081803182a0)) = box17503_14_gram1437_run0 := by decide +kernel

private def box17503_14_gram1437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1437_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8))).map Grid.toRows)
private def box17503_14_gram1437_run8 : Option (Grid 11) := box17503_14_gram1437_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1437_run8_eq : (box17503_14_gram1437_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8)) = box17503_14_gram1437_run8 := by decide +kernel

private def box17503_14_gram1437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1437_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a940a920a28590849052))).map Grid.toRows)
private def box17503_14_gram1437_run16 : Option (Grid 11) := box17503_14_gram1437_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1437_run16_eq : (box17503_14_gram1437_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a940a920a28590849052)) = box17503_14_gram1437_run16 := by decide +kernel

private def box17503_14_gram1437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1437_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_14_gram1437_run24 : Option (Grid 11) := box17503_14_gram1437_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1437_run24_eq : (box17503_14_gram1437_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_14_gram1437_run24 := by decide +kernel

private theorem box17503_14_gram1437_run : box17503_14_gram1435_right.bind (run row17503Orientation.signs 26 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8a2859184908484a1a0814081803182a0) = box17503_14_gram1437_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8a2859184908484a1a0814081803182a0 box17503_14_gram1437_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8 box17503_14_gram1437_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a121a0a940a920a28590849052 box17503_14_gram1437_run16_eq (box17503_14_gram1437_run24_eq)))

def box17503_14_gram1437 : Tree 11 := .close 26 0x809490a2905292a121a0a940a920a2859084905292a1a981408182a021a0958091a850a8a2859184908484a1a0814081803182a0
private theorem box17503_14_gram1437_checked : box17503_14_gram1437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1435_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1437_run (by decide +kernel)

def box17503_14_gram1435 : Tree 11 := .split 9 0xa28582a0a285904182a04081a25151a884a1 1 8 (140773561118213) box17503_14_gram1436 box17503_14_gram1437
private theorem box17503_14_gram1435_checked : box17503_14_gram1435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1434_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1435_run box17503_14_gram1435_left_eq box17503_14_gram1435_right_eq box17503_14_gram1436_checked box17503_14_gram1437_checked

private def box17503_14_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1434_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408184a082a0a25151a884a140a1a081))).map Grid.toRows)
private def box17503_14_gram1438_run0 : Option (Grid 11) := box17503_14_gram1438_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1438_run0_eq : (box17503_14_gram1434_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408184a082a0a25151a884a140a1a081)) = box17503_14_gram1438_run0 := by decide +kernel

private def box17503_14_gram1438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1438_run0.bind (run row17503Orientation.signs 4 0xa28584a082a0a285))).map Grid.toRows)
private def box17503_14_gram1438_run8 : Option (Grid 11) := box17503_14_gram1438_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1438_run8_eq : (box17503_14_gram1438_run0.bind (run row17503Orientation.signs 4 0xa28584a082a0a285)) = box17503_14_gram1438_run8 := by decide +kernel

private theorem box17503_14_gram1438_run : box17503_14_gram1434_right.bind (run row17503Orientation.signs 12 0xa28584a082a0a285408184a082a0a25151a884a140a1a081) = box17503_14_gram1438_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28584a082a0a285408184a082a0a25151a884a140a1a081 box17503_14_gram1438_run0_eq (box17503_14_gram1438_run8_eq)

private def box17503_14_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1438_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1438_left : Option (Grid 11) := box17503_14_gram1438_leftRows.map Grid.ofRows
private theorem box17503_14_gram1438_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1438_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1438_left := by decide +kernel

private def box17503_14_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1438_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1438_right : Option (Grid 11) := box17503_14_gram1438_rightRows.map Grid.ofRows
private theorem box17503_14_gram1438_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1438_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1438_right := by decide +kernel

private def box17503_14_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1438_left.bind (run row17503Orientation.signs 8 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1439_run0 : Option (Grid 11) := box17503_14_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1439_run0_eq : (box17503_14_gram1438_left.bind (run row17503Orientation.signs 8 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0)) = box17503_14_gram1439_run0 := by decide +kernel

private def box17503_14_gram1439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1439_run0.bind (run row17503Orientation.signs 8 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8))).map Grid.toRows)
private def box17503_14_gram1439_run8 : Option (Grid 11) := box17503_14_gram1439_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1439_run8_eq : (box17503_14_gram1439_run0.bind (run row17503Orientation.signs 8 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8)) = box17503_14_gram1439_run8 := by decide +kernel

private def box17503_14_gram1439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1439_run8.bind (run row17503Orientation.signs 8 0x91839342438184a042a032404298a2859285954354a1))).map Grid.toRows)
private def box17503_14_gram1439_run16 : Option (Grid 11) := box17503_14_gram1439_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1439_run16_eq : (box17503_14_gram1439_run8.bind (run row17503Orientation.signs 8 0x91839342438184a042a032404298a2859285954354a1)) = box17503_14_gram1439_run16 := by decide +kernel

private def box17503_14_gram1439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1439_run16.bind (run row17503Orientation.signs 3 0x918393424381))).map Grid.toRows)
private def box17503_14_gram1439_run24 : Option (Grid 11) := box17503_14_gram1439_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1439_run24_eq : (box17503_14_gram1439_run16.bind (run row17503Orientation.signs 3 0x918393424381)) = box17503_14_gram1439_run24 := by decide +kernel

private theorem box17503_14_gram1439_run : box17503_14_gram1438_left.bind (run row17503Orientation.signs 27 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0) = box17503_14_gram1439_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0 box17503_14_gram1439_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8 box17503_14_gram1439_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x91839342438184a042a032404298a2859285954354a1 box17503_14_gram1439_run16_eq (box17503_14_gram1439_run24_eq)))

def box17503_14_gram1439 : Tree 11 := .close 27 0x91839342438184a042a032404298a2859285954354a193814381408184a082a042a053a851a8a285918484a1a381a0814081803182a0
private theorem box17503_14_gram1439_checked : box17503_14_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1438_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1439_run (by decide +kernel)

private def box17503_14_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1438_right.bind (run row17503Orientation.signs 8 0x40988094905284a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1440_run0 : Option (Grid 11) := box17503_14_gram1440_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1440_run0_eq : (box17503_14_gram1438_right.bind (run row17503Orientation.signs 8 0x40988094905284a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_14_gram1440_run0 := by decide +kernel

private def box17503_14_gram1440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1440_run0.bind (run row17503Orientation.signs 8 0x40988094905284a09285954354a193814381408184a082a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram1440_run8 : Option (Grid 11) := box17503_14_gram1440_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1440_run8_eq : (box17503_14_gram1440_run0.bind (run row17503Orientation.signs 8 0x40988094905284a09285954354a193814381408184a082a053a851a850a8)) = box17503_14_gram1440_run8 := by decide +kernel

private def box17503_14_gram1440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1440_run8.bind (run row17503Orientation.signs 7 0x40988094905284a09285954354a1))).map Grid.toRows)
private def box17503_14_gram1440_run16 : Option (Grid 11) := box17503_14_gram1440_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1440_run16_eq : (box17503_14_gram1440_run8.bind (run row17503Orientation.signs 7 0x40988094905284a09285954354a1)) = box17503_14_gram1440_run16 := by decide +kernel

private theorem box17503_14_gram1440_run : box17503_14_gram1438_right.bind (run row17503Orientation.signs 23 0x40988094905284a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_14_gram1440_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x40988094905284a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0 box17503_14_gram1440_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094905284a09285954354a193814381408184a082a053a851a850a8 box17503_14_gram1440_run8_eq (box17503_14_gram1440_run16_eq))

def box17503_14_gram1440 : Tree 11 := .close 23 0x40988094905284a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_14_gram1440_checked : box17503_14_gram1440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1438_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1440_run (by decide +kernel)

def box17503_14_gram1438 : Tree 11 := .split 12 0xa28584a082a0a285408184a082a0a25151a884a140a1a081 1 8 (140773561118213) box17503_14_gram1439 box17503_14_gram1440
private theorem box17503_14_gram1438_checked : box17503_14_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1434_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1438_run box17503_14_gram1438_left_eq box17503_14_gram1438_right_eq box17503_14_gram1439_checked box17503_14_gram1440_checked

def box17503_14_gram1434 : Tree 11 := .split 1 0xa081 8 10 (-65054350993799) box17503_14_gram1435 box17503_14_gram1438
private theorem box17503_14_gram1434_checked : box17503_14_gram1434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1433_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1434_run box17503_14_gram1434_left_eq box17503_14_gram1434_right_eq box17503_14_gram1435_checked box17503_14_gram1438_checked

private def box17503_14_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1433_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram1441_run0 : Option (Grid 11) := box17503_14_gram1441_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1441_run0_eq : (box17503_14_gram1433_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram1441_run0 := by decide +kernel

private theorem box17503_14_gram1441_run : box17503_14_gram1433_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram1441_run0 :=
  box17503_14_gram1441_run0_eq

private def box17503_14_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1441_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1441_left : Option (Grid 11) := box17503_14_gram1441_leftRows.map Grid.ofRows
private theorem box17503_14_gram1441_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1441_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1441_left := by decide +kernel

private def box17503_14_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1441_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1441_right : Option (Grid 11) := box17503_14_gram1441_rightRows.map Grid.ofRows
private theorem box17503_14_gram1441_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1441_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1441_right := by decide +kernel

private def box17503_14_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1441_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1))).map Grid.toRows)
private def box17503_14_gram1442_run0 : Option (Grid 11) := box17503_14_gram1442_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1442_run0_eq : (box17503_14_gram1441_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1)) = box17503_14_gram1442_run0 := by decide +kernel

private def box17503_14_gram1442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1442_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1442_run8 : Option (Grid 11) := box17503_14_gram1442_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1442_run8_eq : (box17503_14_gram1442_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_14_gram1442_run8 := by decide +kernel

private theorem box17503_14_gram1442_run : box17503_14_gram1441_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1) = box17503_14_gram1442_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1 box17503_14_gram1442_run0_eq (box17503_14_gram1442_run8_eq)

private def box17503_14_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1442_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1442_left : Option (Grid 11) := box17503_14_gram1442_leftRows.map Grid.ofRows
private theorem box17503_14_gram1442_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1442_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1442_left := by decide +kernel

private def box17503_14_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1442_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1442_right : Option (Grid 11) := box17503_14_gram1442_rightRows.map Grid.ofRows
private theorem box17503_14_gram1442_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1442_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1442_right := by decide +kernel

private def box17503_14_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1442_left.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1443_run0 : Option (Grid 11) := box17503_14_gram1443_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1443_run0_eq : (box17503_14_gram1442_left.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031)) = box17503_14_gram1443_run0 := by decide +kernel

private def box17503_14_gram1443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1443_run0.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a0))).map Grid.toRows)
private def box17503_14_gram1443_run8 : Option (Grid 11) := box17503_14_gram1443_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1443_run8_eq : (box17503_14_gram1443_run0.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a0)) = box17503_14_gram1443_run8 := by decide +kernel

private def box17503_14_gram1443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1443_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram1443_run16 : Option (Grid 11) := box17503_14_gram1443_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1443_run16_eq : (box17503_14_gram1443_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram1443_run16 := by decide +kernel

private theorem box17503_14_gram1443_run : box17503_14_gram1442_left.bind (run row17503Orientation.signs 17 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031) = box17503_14_gram1443_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031 box17503_14_gram1443_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905240819285954354a19381438182a0 box17503_14_gram1443_run8_eq (box17503_14_gram1443_run16_eq))

def box17503_14_gram1443 : Tree 11 := .close 17 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031
private theorem box17503_14_gram1443_checked : box17503_14_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1442_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1443_run (by decide +kernel)

private def box17503_14_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1442_right.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_14_gram1444_run0 : Option (Grid 11) := box17503_14_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1444_run0_eq : (box17503_14_gram1442_right.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a850a89184908484a1a381a08140818031)) = box17503_14_gram1444_run0 := by decide +kernel

private def box17503_14_gram1444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1444_run0.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1444_run8 : Option (Grid 11) := box17503_14_gram1444_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1444_run8_eq : (box17503_14_gram1444_run0.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a8)) = box17503_14_gram1444_run8 := by decide +kernel

private def box17503_14_gram1444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1444_run8.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a2859285954354a1))).map Grid.toRows)
private def box17503_14_gram1444_run16 : Option (Grid 11) := box17503_14_gram1444_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1444_run16_eq : (box17503_14_gram1444_run8.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a2859285954354a1)) = box17503_14_gram1444_run16 := by decide +kernel

private def box17503_14_gram1444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1444_run16.bind (run row17503Orientation.signs 3 0x908490a2a041))).map Grid.toRows)
private def box17503_14_gram1444_run24 : Option (Grid 11) := box17503_14_gram1444_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1444_run24_eq : (box17503_14_gram1444_run16.bind (run row17503Orientation.signs 3 0x908490a2a041)) = box17503_14_gram1444_run24 := by decide +kernel

private theorem box17503_14_gram1444_run : box17503_14_gram1442_right.bind (run row17503Orientation.signs 27 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a850a89184908484a1a381a08140818031) = box17503_14_gram1444_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a850a89184908484a1a381a08140818031 box17503_14_gram1444_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a8 box17503_14_gram1444_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a2a0418490a94040989052a2859285954354a1 box17503_14_gram1444_run16_eq (box17503_14_gram1444_run24_eq)))

def box17503_14_gram1444 : Tree 11 := .close 27 0x908490a2a0418490a94040989052a2859285954354a1a98193814381408182a053a891a851a850a89184908484a1a381a08140818031
private theorem box17503_14_gram1444_checked : box17503_14_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1442_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1444_run (by decide +kernel)

def box17503_14_gram1442 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1 1 8 (140773561118213) box17503_14_gram1443 box17503_14_gram1444
private theorem box17503_14_gram1442_checked : box17503_14_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1441_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1442_run box17503_14_gram1442_left_eq box17503_14_gram1442_right_eq box17503_14_gram1443_checked box17503_14_gram1444_checked

private def box17503_14_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1441_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a8a081))).map Grid.toRows)
private def box17503_14_gram1445_run0 : Option (Grid 11) := box17503_14_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1445_run0_eq : (box17503_14_gram1441_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a8a081)) = box17503_14_gram1445_run0 := by decide +kernel

private def box17503_14_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1445_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1445_run8 : Option (Grid 11) := box17503_14_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1445_run8_eq : (box17503_14_gram1445_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram1445_run8 := by decide +kernel

private theorem box17503_14_gram1445_run : box17503_14_gram1441_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28582a0a251904151a8a081) = box17503_14_gram1445_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a251904151a8a081 box17503_14_gram1445_run0_eq (box17503_14_gram1445_run8_eq)

private def box17503_14_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1445_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1445_left : Option (Grid 11) := box17503_14_gram1445_leftRows.map Grid.ofRows
private theorem box17503_14_gram1445_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1445_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1445_left := by decide +kernel

private def box17503_14_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1445_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1445_right : Option (Grid 11) := box17503_14_gram1445_rightRows.map Grid.ofRows
private theorem box17503_14_gram1445_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1445_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1445_right := by decide +kernel

private def box17503_14_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1445_left.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1446_run0 : Option (Grid 11) := box17503_14_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1446_run0_eq : (box17503_14_gram1445_left.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031)) = box17503_14_gram1446_run0 := by decide +kernel

private def box17503_14_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1446_run0.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a0))).map Grid.toRows)
private def box17503_14_gram1446_run8 : Option (Grid 11) := box17503_14_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1446_run8_eq : (box17503_14_gram1446_run0.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a0)) = box17503_14_gram1446_run8 := by decide +kernel

private def box17503_14_gram1446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1446_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram1446_run16 : Option (Grid 11) := box17503_14_gram1446_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1446_run16_eq : (box17503_14_gram1446_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram1446_run16 := by decide +kernel

private theorem box17503_14_gram1446_run : box17503_14_gram1445_left.bind (run row17503Orientation.signs 17 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031) = box17503_14_gram1446_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031 box17503_14_gram1446_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905240819285954354a19381438182a0 box17503_14_gram1446_run8_eq (box17503_14_gram1446_run16_eq))

def box17503_14_gram1446 : Tree 11 := .close 17 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a0818031
private theorem box17503_14_gram1446_checked : box17503_14_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1445_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1446_run (by decide +kernel)

private def box17503_14_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1445_right.bind (run row17503Orientation.signs 8 0x4310409890529285954354a193814381408182a053a851a850a8a285918484a1a381a081803182a0))).map Grid.toRows)
private def box17503_14_gram1447_run0 : Option (Grid 11) := box17503_14_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1447_run0_eq : (box17503_14_gram1445_right.bind (run row17503Orientation.signs 8 0x4310409890529285954354a193814381408182a053a851a850a8a285918484a1a381a081803182a0)) = box17503_14_gram1447_run0 := by decide +kernel

private def box17503_14_gram1447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1447_run0.bind (run row17503Orientation.signs 8 0x4310409890529285954354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_14_gram1447_run8 : Option (Grid 11) := box17503_14_gram1447_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1447_run8_eq : (box17503_14_gram1447_run0.bind (run row17503Orientation.signs 8 0x4310409890529285954354a193814381408182a053a851a8)) = box17503_14_gram1447_run8 := by decide +kernel

private def box17503_14_gram1447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1447_run8.bind (run row17503Orientation.signs 4 0x4310409890529285))).map Grid.toRows)
private def box17503_14_gram1447_run16 : Option (Grid 11) := box17503_14_gram1447_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1447_run16_eq : (box17503_14_gram1447_run8.bind (run row17503Orientation.signs 4 0x4310409890529285)) = box17503_14_gram1447_run16 := by decide +kernel

private theorem box17503_14_gram1447_run : box17503_14_gram1445_right.bind (run row17503Orientation.signs 20 0x4310409890529285954354a193814381408182a053a851a850a8a285918484a1a381a081803182a0) = box17503_14_gram1447_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4310409890529285954354a193814381408182a053a851a850a8a285918484a1a381a081803182a0 box17503_14_gram1447_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4310409890529285954354a193814381408182a053a851a8 box17503_14_gram1447_run8_eq (box17503_14_gram1447_run16_eq))

def box17503_14_gram1447 : Tree 11 := .close 20 0x4310409890529285954354a193814381408182a053a851a850a8a285918484a1a381a081803182a0
private theorem box17503_14_gram1447_checked : box17503_14_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1445_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1447_run (by decide +kernel)

def box17503_14_gram1445 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28582a0a251904151a8a081 1 8 (140773561118213) box17503_14_gram1446 box17503_14_gram1447
private theorem box17503_14_gram1445_checked : box17503_14_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1441_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1445_run box17503_14_gram1445_left_eq box17503_14_gram1445_right_eq box17503_14_gram1446_checked box17503_14_gram1447_checked

def box17503_14_gram1441 : Tree 11 := .split 1 0xa041 8 10 (-65054350993799) box17503_14_gram1442 box17503_14_gram1445
private theorem box17503_14_gram1441_checked : box17503_14_gram1441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1433_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1441_run box17503_14_gram1441_left_eq box17503_14_gram1441_right_eq box17503_14_gram1442_checked box17503_14_gram1445_checked

def box17503_14_gram1433 : Tree 11 := .split 3 0xa081a0838031 1 10 (139024183135517) box17503_14_gram1434 box17503_14_gram1441
private theorem box17503_14_gram1433_checked : box17503_14_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1429_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1433_run box17503_14_gram1433_left_eq box17503_14_gram1433_right_eq box17503_14_gram1434_checked box17503_14_gram1441_checked

def box17503_14_gram1429 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram1430 box17503_14_gram1433
theorem box17503_14_gram1429_checked : box17503_14_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1401_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1429_run box17503_14_gram1429_left_eq box17503_14_gram1429_right_eq box17503_14_gram1430_checked box17503_14_gram1433_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
