module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

/-! # Gram checks for row 11439 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052))).map Grid.toRows)
private def box11439_3_gram58_run0 : Option (Grid 12) := box11439_3_gram58_run0Rows.map Grid.ofRows
private theorem box11439_3_gram58_run0_eq : (box11439_3_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052)) = box11439_3_gram58_run0 := by decide +kernel

private theorem box11439_3_gram58_run : box11439_3_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052) = box11439_3_gram58_run0 :=
  box11439_3_gram58_run0_eq

private def box11439_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram58_run0 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box11439_3_gram58_left : Option (Grid 12) := box11439_3_gram58_leftRows.map Grid.ofRows
private theorem box11439_3_gram58_left_eq : splitChild? row11439Orientation.signs box11439_3_gram58_run0 0 0 3 10 (-111046945961444) false = box11439_3_gram58_left := by decide +kernel

private def box11439_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram58_run0 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box11439_3_gram58_right : Option (Grid 12) := box11439_3_gram58_rightRows.map Grid.ofRows
private theorem box11439_3_gram58_right_eq : splitChild? row11439Orientation.signs box11439_3_gram58_run0 0 0 3 10 (-111046945961444) true = box11439_3_gram58_right := by decide +kernel

private theorem box11439_3_gram59_run : box11439_3_gram58_left.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram58_left :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram58_left

private def box11439_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram58_left 0 0 3 5 (-77195144695124) false).map Grid.toRows)
private def box11439_3_gram59_left : Option (Grid 12) := box11439_3_gram59_leftRows.map Grid.ofRows
private theorem box11439_3_gram59_left_eq : splitChild? row11439Orientation.signs box11439_3_gram58_left 0 0 3 5 (-77195144695124) false = box11439_3_gram59_left := by decide +kernel

private def box11439_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram58_left 0 0 3 5 (-77195144695124) true).map Grid.toRows)
private def box11439_3_gram59_right : Option (Grid 12) := box11439_3_gram59_rightRows.map Grid.ofRows
private theorem box11439_3_gram59_right_eq : splitChild? row11439Orientation.signs box11439_3_gram58_left 0 0 3 5 (-77195144695124) true = box11439_3_gram59_right := by decide +kernel

private def box11439_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_3_gram60_run0 : Option (Grid 12) := box11439_3_gram60_run0Rows.map Grid.ofRows
private theorem box11439_3_gram60_run0_eq : (box11439_3_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_3_gram60_run0 := by decide +kernel

private theorem box11439_3_gram60_run : box11439_3_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_3_gram60_run0 :=
  box11439_3_gram60_run0_eq

def box11439_3_gram60 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_3_gram60_checked : box11439_3_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram60_run (by decide +kernel)

private theorem box11439_3_gram61_run : box11439_3_gram59_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram59_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram59_right

private def box11439_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram59_right 0 0 0 5 (158156286363844) false).map Grid.toRows)
private def box11439_3_gram61_left : Option (Grid 12) := box11439_3_gram61_leftRows.map Grid.ofRows
private theorem box11439_3_gram61_left_eq : splitChild? row11439Orientation.signs box11439_3_gram59_right 0 0 0 5 (158156286363844) false = box11439_3_gram61_left := by decide +kernel

private def box11439_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram59_right 0 0 0 5 (158156286363844) true).map Grid.toRows)
private def box11439_3_gram61_right : Option (Grid 12) := box11439_3_gram61_rightRows.map Grid.ofRows
private theorem box11439_3_gram61_right_eq : splitChild? row11439Orientation.signs box11439_3_gram59_right 0 0 0 5 (158156286363844) true = box11439_3_gram61_right := by decide +kernel

private theorem box11439_3_gram62_run : box11439_3_gram61_left.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram61_left :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram61_left

private def box11439_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram61_left 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box11439_3_gram62_left : Option (Grid 12) := box11439_3_gram62_leftRows.map Grid.ofRows
private theorem box11439_3_gram62_left_eq : splitChild? row11439Orientation.signs box11439_3_gram61_left 0 0 3 10 (-158156286363845) false = box11439_3_gram62_left := by decide +kernel

private def box11439_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram61_left 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box11439_3_gram62_right : Option (Grid 12) := box11439_3_gram62_rightRows.map Grid.ofRows
private theorem box11439_3_gram62_right_eq : splitChild? row11439Orientation.signs box11439_3_gram61_left 0 0 3 10 (-158156286363845) true = box11439_3_gram62_right := by decide +kernel

private def box11439_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram62_left.bind (run row11439Orientation.signs 2 0x87a3a753))).map Grid.toRows)
private def box11439_3_gram63_run0 : Option (Grid 12) := box11439_3_gram63_run0Rows.map Grid.ofRows
private theorem box11439_3_gram63_run0_eq : (box11439_3_gram62_left.bind (run row11439Orientation.signs 2 0x87a3a753)) = box11439_3_gram63_run0 := by decide +kernel

private theorem box11439_3_gram63_run : box11439_3_gram62_left.bind (run row11439Orientation.signs 2 0x87a3a753) = box11439_3_gram63_run0 :=
  box11439_3_gram63_run0_eq

private def box11439_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram63_run0 0 0 3 5 (-47503323128645) false).map Grid.toRows)
private def box11439_3_gram63_left : Option (Grid 12) := box11439_3_gram63_leftRows.map Grid.ofRows
private theorem box11439_3_gram63_left_eq : splitChild? row11439Orientation.signs box11439_3_gram63_run0 0 0 3 5 (-47503323128645) false = box11439_3_gram63_left := by decide +kernel

private def box11439_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram63_run0 0 0 3 5 (-47503323128645) true).map Grid.toRows)
private def box11439_3_gram63_right : Option (Grid 12) := box11439_3_gram63_rightRows.map Grid.ofRows
private theorem box11439_3_gram63_right_eq : splitChild? row11439Orientation.signs box11439_3_gram63_run0 0 0 3 5 (-47503323128645) true = box11439_3_gram63_right := by decide +kernel

private def box11439_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram63_left.bind (run row11439Orientation.signs 5 0x53a8853053a885a38530))).map Grid.toRows)
private def box11439_3_gram64_run0 : Option (Grid 12) := box11439_3_gram64_run0Rows.map Grid.ofRows
private theorem box11439_3_gram64_run0_eq : (box11439_3_gram63_left.bind (run row11439Orientation.signs 5 0x53a8853053a885a38530)) = box11439_3_gram64_run0 := by decide +kernel

private theorem box11439_3_gram64_run : box11439_3_gram63_left.bind (run row11439Orientation.signs 5 0x53a8853053a885a38530) = box11439_3_gram64_run0 :=
  box11439_3_gram64_run0_eq

def box11439_3_gram64 : Tree 12 := .close 5 0x53a8853053a885a38530
private theorem box11439_3_gram64_checked : box11439_3_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram64_run (by decide +kernel)

private def box11439_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram63_right.bind (run row11439Orientation.signs 32 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053a05276a1a0718130612053a8a087a276a38587a3a1838573a0738073a75381302130a38587a3708385738073817076a5a37587a3705353a8a3758573a7538753))).map Grid.toRows)
private def box11439_3_gram65_run0 : Option (Grid 12) := box11439_3_gram65_run0Rows.map Grid.ofRows
private theorem box11439_3_gram65_run0_eq : (box11439_3_gram63_right.bind (run row11439Orientation.signs 32 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053a05276a1a0718130612053a8a087a276a38587a3a1838573a0738073a75381302130a38587a3708385738073817076a5a37587a3705353a8a3758573a7538753)) = box11439_3_gram65_run0 := by decide +kernel

private def box11439_3_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram65_run0.bind (run row11439Orientation.signs 32 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053))).map Grid.toRows)
private def box11439_3_gram65_run32 : Option (Grid 12) := box11439_3_gram65_run32Rows.map Grid.ofRows
private theorem box11439_3_gram65_run32_eq : (box11439_3_gram65_run0.bind (run row11439Orientation.signs 32 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053)) = box11439_3_gram65_run32 := by decide +kernel

private def box11439_3_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram65_run32.bind (run row11439Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box11439_3_gram65_run64 : Option (Grid 12) := box11439_3_gram65_run64Rows.map Grid.ofRows
private theorem box11439_3_gram65_run64_eq : (box11439_3_gram65_run32.bind (run row11439Orientation.signs 1 0x53a8)) = box11439_3_gram65_run64 := by decide +kernel

private theorem box11439_3_gram65_run : box11439_3_gram63_right.bind (run row11439Orientation.signs 65 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053a05276a1a0718130612053a8a087a276a38587a3a1838573a0738073a75381302130a38587a3708385738073817076a5a37587a3705353a8a3758573a7538753) = box11439_3_gram65_run64 :=
  run_from_eq row11439Orientation.signs 32 33 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053a05276a1a0718130612053a8a087a276a38587a3a1838573a0738073a75381302130a38587a3708385738073817076a5a37587a3705353a8a3758573a7538753 box11439_3_gram65_run0_eq (run_from_eq row11439Orientation.signs 32 1 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053 box11439_3_gram65_run32_eq (box11439_3_gram65_run64_eq))

private def box11439_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram65_run64 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box11439_3_gram65_left : Option (Grid 12) := box11439_3_gram65_leftRows.map Grid.ofRows
private theorem box11439_3_gram65_left_eq : splitChild? row11439Orientation.signs box11439_3_gram65_run64 0 0 0 5 (134601616162643) false = box11439_3_gram65_left := by decide +kernel

private def box11439_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram65_run64 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box11439_3_gram65_right : Option (Grid 12) := box11439_3_gram65_rightRows.map Grid.ofRows
private theorem box11439_3_gram65_right_eq : splitChild? row11439Orientation.signs box11439_3_gram65_run64 0 0 0 5 (134601616162643) true = box11439_3_gram65_right := by decide +kernel

private def box11439_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram65_left.bind (run row11439Orientation.signs 23 0x852082a68073867276a187a06170612060a882a670838073705386726172a05276a1a07186708250215051306120))).map Grid.toRows)
private def box11439_3_gram66_run0 : Option (Grid 12) := box11439_3_gram66_run0Rows.map Grid.ofRows
private theorem box11439_3_gram66_run0_eq : (box11439_3_gram65_left.bind (run row11439Orientation.signs 23 0x852082a68073867276a187a06170612060a882a670838073705386726172a05276a1a07186708250215051306120)) = box11439_3_gram66_run0 := by decide +kernel

private theorem box11439_3_gram66_run : box11439_3_gram65_left.bind (run row11439Orientation.signs 23 0x852082a68073867276a187a06170612060a882a670838073705386726172a05276a1a07186708250215051306120) = box11439_3_gram66_run0 :=
  box11439_3_gram66_run0_eq

def box11439_3_gram66 : Tree 12 := .close 23 0x852082a68073867276a187a06170612060a882a670838073705386726172a05276a1a07186708250215051306120
private theorem box11439_3_gram66_checked : box11439_3_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram66_run (by decide +kernel)

private def box11439_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram65_right.bind (run row11439Orientation.signs 4 0x1075708387a07053))).map Grid.toRows)
private def box11439_3_gram67_run0 : Option (Grid 12) := box11439_3_gram67_run0Rows.map Grid.ofRows
private theorem box11439_3_gram67_run0_eq : (box11439_3_gram65_right.bind (run row11439Orientation.signs 4 0x1075708387a07053)) = box11439_3_gram67_run0 := by decide +kernel

private theorem box11439_3_gram67_run : box11439_3_gram65_right.bind (run row11439Orientation.signs 4 0x1075708387a07053) = box11439_3_gram67_run0 :=
  box11439_3_gram67_run0_eq

def box11439_3_gram67 : Tree 12 := .close 4 0x1075708387a07053
private theorem box11439_3_gram67_checked : box11439_3_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram67_run (by decide +kernel)

def box11439_3_gram65 : Tree 12 := .split 65 0x53a821307053827182a587a3a18385738273807387a032708130213053a8a385708385738073a7537053a052a07187a0327053a8a276a385a1838573a75387537053a05276a1a0718130612053a8a087a276a38587a3a1838573a0738073a75381302130a38587a3708385738073817076a5a37587a3705353a8a3758573a7538753 0 5 (134601616162643) box11439_3_gram66 box11439_3_gram67
private theorem box11439_3_gram65_checked : box11439_3_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram65_run box11439_3_gram65_left_eq box11439_3_gram65_right_eq box11439_3_gram66_checked box11439_3_gram67_checked

def box11439_3_gram63 : Tree 12 := .split 2 0x87a3a753 3 5 (-47503323128645) box11439_3_gram64 box11439_3_gram65
private theorem box11439_3_gram63_checked : box11439_3_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram63_run box11439_3_gram63_left_eq box11439_3_gram63_right_eq box11439_3_gram64_checked box11439_3_gram65_checked

private def box11439_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram62_right.bind (run row11439Orientation.signs 2 0x87a385a3))).map Grid.toRows)
private def box11439_3_gram68_run0 : Option (Grid 12) := box11439_3_gram68_run0Rows.map Grid.ofRows
private theorem box11439_3_gram68_run0_eq : (box11439_3_gram62_right.bind (run row11439Orientation.signs 2 0x87a385a3)) = box11439_3_gram68_run0 := by decide +kernel

private theorem box11439_3_gram68_run : box11439_3_gram62_right.bind (run row11439Orientation.signs 2 0x87a385a3) = box11439_3_gram68_run0 :=
  box11439_3_gram68_run0_eq

private def box11439_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram68_run0 0 0 3 5 (-47011704925883) false).map Grid.toRows)
private def box11439_3_gram68_left : Option (Grid 12) := box11439_3_gram68_leftRows.map Grid.ofRows
private theorem box11439_3_gram68_left_eq : splitChild? row11439Orientation.signs box11439_3_gram68_run0 0 0 3 5 (-47011704925883) false = box11439_3_gram68_left := by decide +kernel

private def box11439_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram68_run0 0 0 3 5 (-47011704925883) true).map Grid.toRows)
private def box11439_3_gram68_right : Option (Grid 12) := box11439_3_gram68_rightRows.map Grid.ofRows
private theorem box11439_3_gram68_right_eq : splitChild? row11439Orientation.signs box11439_3_gram68_run0 0 0 3 5 (-47011704925883) true = box11439_3_gram68_right := by decide +kernel

private def box11439_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram68_left.bind (run row11439Orientation.signs 32 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a7804310a04340a1a043a052a271a2414031425021304310a18340313270817043107083a073807387534031431085a37083a7538753425370534053403143508530))).map Grid.toRows)
private def box11439_3_gram69_run0 : Option (Grid 12) := box11439_3_gram69_run0Rows.map Grid.ofRows
private theorem box11439_3_gram69_run0_eq : (box11439_3_gram68_left.bind (run row11439Orientation.signs 32 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a7804310a04340a1a043a052a271a2414031425021304310a18340313270817043107083a073807387534031431085a37083a7538753425370534053403143508530)) = box11439_3_gram69_run0 := by decide +kernel

private def box11439_3_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram69_run0.bind (run row11439Orientation.signs 32 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a780))).map Grid.toRows)
private def box11439_3_gram69_run32 : Option (Grid 12) := box11439_3_gram69_run32Rows.map Grid.ofRows
private theorem box11439_3_gram69_run32_eq : (box11439_3_gram69_run0.bind (run row11439Orientation.signs 32 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a780)) = box11439_3_gram69_run32 := by decide +kernel

private def box11439_3_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram69_run32.bind (run row11439Orientation.signs 31 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1))).map Grid.toRows)
private def box11439_3_gram69_run64 : Option (Grid 12) := box11439_3_gram69_run64Rows.map Grid.ofRows
private theorem box11439_3_gram69_run64_eq : (box11439_3_gram69_run32.bind (run row11439Orientation.signs 31 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1)) = box11439_3_gram69_run64 := by decide +kernel

private theorem box11439_3_gram69_run : box11439_3_gram68_left.bind (run row11439Orientation.signs 95 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a7804310a04340a1a043a052a271a2414031425021304310a18340313270817043107083a073807387534031431085a37083a7538753425370534053403143508530) = box11439_3_gram69_run64 :=
  run_from_eq row11439Orientation.signs 32 63 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a7804310a04340a1a043a052a271a2414031425021304310a18340313270817043107083a073807387534031431085a37083a7538753425370534053403143508530 box11439_3_gram69_run0_eq (run_from_eq row11439Orientation.signs 32 31 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a780 box11439_3_gram69_run32_eq (box11439_3_gram69_run64_eq))

def box11439_3_gram69 : Tree 12 := .close 95 0x10a3a083a0528052a342a142504242a140a1a241a4214321a1702130321082a521a485a3a1834250a3402140813043204210a0837083a0528052405240a1827187a0a710a183a2534253a0438172a052a2414250324082302130431082a532a5a24340a1425032404310a043a05240a14250a240a043a05240a1a271a7804310a04340a1a043a052a271a2414031425021304310a18340313270817043107083a073807387534031431085a37083a7538753425370534053403143508530
private theorem box11439_3_gram69_checked : box11439_3_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram69_run (by decide +kernel)

private def box11439_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram68_right.bind (run row11439Orientation.signs 3 0xa75387537053))).map Grid.toRows)
private def box11439_3_gram70_run0 : Option (Grid 12) := box11439_3_gram70_run0Rows.map Grid.ofRows
private theorem box11439_3_gram70_run0_eq : (box11439_3_gram68_right.bind (run row11439Orientation.signs 3 0xa75387537053)) = box11439_3_gram70_run0 := by decide +kernel

private theorem box11439_3_gram70_run : box11439_3_gram68_right.bind (run row11439Orientation.signs 3 0xa75387537053) = box11439_3_gram70_run0 :=
  box11439_3_gram70_run0_eq

private def box11439_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram70_run0 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box11439_3_gram70_left : Option (Grid 12) := box11439_3_gram70_leftRows.map Grid.ofRows
private theorem box11439_3_gram70_left_eq : splitChild? row11439Orientation.signs box11439_3_gram70_run0 0 0 0 5 (134601616162643) false = box11439_3_gram70_left := by decide +kernel

private def box11439_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram70_run0 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box11439_3_gram70_right : Option (Grid 12) := box11439_3_gram70_rightRows.map Grid.ofRows
private theorem box11439_3_gram70_right_eq : splitChild? row11439Orientation.signs box11439_3_gram70_run0 0 0 0 5 (134601616162643) true = box11439_3_gram70_right := by decide +kernel

private def box11439_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram70_left.bind (run row11439Orientation.signs 32 0x605265a060a88073a0438672605276a14031432187a065a043a06170a130a71060a84253a0436152605276a140a1432165a08650a1306120a183a073425365a26072a1524321817043508250425070a882a587a385a3a073a753a2535172a352a052403143502130a2738273725340314350325032104031435021505130))).map Grid.toRows)
private def box11439_3_gram71_run0 : Option (Grid 12) := box11439_3_gram71_run0Rows.map Grid.ofRows
private theorem box11439_3_gram71_run0_eq : (box11439_3_gram70_left.bind (run row11439Orientation.signs 32 0x605265a060a88073a0438672605276a14031432187a065a043a06170a130a71060a84253a0436152605276a140a1432165a08650a1306120a183a073425365a26072a1524321817043508250425070a882a587a385a3a073a753a2535172a352a052403143502130a2738273725340314350325032104031435021505130)) = box11439_3_gram71_run0 := by decide +kernel

private def box11439_3_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram71_run0.bind (run row11439Orientation.signs 31 0x605265a060a88073a0438672605276a14031432187a065a043a06170a130a71060a84253a0436152605276a140a1432165a08650a1306120a183a0734253))).map Grid.toRows)
private def box11439_3_gram71_run32 : Option (Grid 12) := box11439_3_gram71_run32Rows.map Grid.ofRows
private theorem box11439_3_gram71_run32_eq : (box11439_3_gram71_run0.bind (run row11439Orientation.signs 31 0x605265a060a88073a0438672605276a14031432187a065a043a06170a130a71060a84253a0436152605276a140a1432165a08650a1306120a183a0734253)) = box11439_3_gram71_run32 := by decide +kernel

private theorem box11439_3_gram71_run : box11439_3_gram70_left.bind (run row11439Orientation.signs 63 0x605265a060a88073a0438672605276a14031432187a065a043a06170a130a71060a84253a0436152605276a140a1432165a08650a1306120a183a073425365a26072a1524321817043508250425070a882a587a385a3a073a753a2535172a352a052403143502130a2738273725340314350325032104031435021505130) = box11439_3_gram71_run32 :=
  run_from_eq row11439Orientation.signs 32 31 0x605265a060a88073a0438672605276a14031432187a065a043a06170a130a71060a84253a0436152605276a140a1432165a08650a1306120a183a073425365a26072a1524321817043508250425070a882a587a385a3a073a753a2535172a352a052403143502130a2738273725340314350325032104031435021505130 box11439_3_gram71_run0_eq (box11439_3_gram71_run32_eq)

def box11439_3_gram71 : Tree 12 := .close 63 0x605265a060a88073a0438672605276a14031432187a065a043a06170a130a71060a84253a0436152605276a140a1432165a08650a1306120a183a073425365a26072a1524321817043508250425070a882a587a385a3a073a753a2535172a352a052403143502130a2738273725340314350325032104031435021505130
private theorem box11439_3_gram71_checked : box11439_3_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram70_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram71_run (by decide +kernel)

private def box11439_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram70_right.bind (run row11439Orientation.signs 32 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a14321425032404310a04340a1a052a24142504310a18340318170217043107053405340314350))).map Grid.toRows)
private def box11439_3_gram72_run0 : Option (Grid 12) := box11439_3_gram72_run0Rows.map Grid.ofRows
private theorem box11439_3_gram72_run0_eq : (box11439_3_gram70_right.bind (run row11439Orientation.signs 32 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a14321425032404310a04340a1a052a24142504310a18340318170217043107053405340314350)) = box11439_3_gram72_run0 := by decide +kernel

private def box11439_3_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram72_run0.bind (run row11439Orientation.signs 1 0x1075))).map Grid.toRows)
private def box11439_3_gram72_run32 : Option (Grid 12) := box11439_3_gram72_run32Rows.map Grid.ofRows
private theorem box11439_3_gram72_run32_eq : (box11439_3_gram72_run0.bind (run row11439Orientation.signs 1 0x1075)) = box11439_3_gram72_run32 := by decide +kernel

private theorem box11439_3_gram72_run : box11439_3_gram70_right.bind (run row11439Orientation.signs 33 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a14321425032404310a04340a1a052a24142504310a18340318170217043107053405340314350) = box11439_3_gram72_run32 :=
  run_from_eq row11439Orientation.signs 32 1 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a14321425032404310a04340a1a052a24142504310a18340318170217043107053405340314350 box11439_3_gram72_run0_eq (box11439_3_gram72_run32_eq)

def box11439_3_gram72 : Tree 12 := .close 33 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a14321425032404310a04340a1a052a24142504310a18340318170217043107053405340314350
private theorem box11439_3_gram72_checked : box11439_3_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram72_run (by decide +kernel)

def box11439_3_gram70 : Tree 12 := .split 3 0xa75387537053 0 5 (134601616162643) box11439_3_gram71 box11439_3_gram72
private theorem box11439_3_gram70_checked : box11439_3_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram68_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram70_run box11439_3_gram70_left_eq box11439_3_gram70_right_eq box11439_3_gram71_checked box11439_3_gram72_checked

def box11439_3_gram68 : Tree 12 := .split 2 0x87a385a3 3 5 (-47011704925883) box11439_3_gram69 box11439_3_gram70
private theorem box11439_3_gram68_checked : box11439_3_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram62_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram68_run box11439_3_gram68_left_eq box11439_3_gram68_right_eq box11439_3_gram69_checked box11439_3_gram70_checked

def box11439_3_gram62 : Tree 12 := .split 0 0x0 3 10 (-158156286363845) box11439_3_gram63 box11439_3_gram68
private theorem box11439_3_gram62_checked : box11439_3_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram61_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram62_run box11439_3_gram62_left_eq box11439_3_gram62_right_eq box11439_3_gram63_checked box11439_3_gram68_checked

private def box11439_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_3_gram73_run0 : Option (Grid 12) := box11439_3_gram73_run0Rows.map Grid.ofRows
private theorem box11439_3_gram73_run0_eq : (box11439_3_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_3_gram73_run0 := by decide +kernel

private theorem box11439_3_gram73_run : box11439_3_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_3_gram73_run0 :=
  box11439_3_gram73_run0_eq

def box11439_3_gram73 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_3_gram73_checked : box11439_3_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram73_run (by decide +kernel)

def box11439_3_gram61 : Tree 12 := .split 0 0x0 0 5 (158156286363844) box11439_3_gram62 box11439_3_gram73
private theorem box11439_3_gram61_checked : box11439_3_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram61_run box11439_3_gram61_left_eq box11439_3_gram61_right_eq box11439_3_gram62_checked box11439_3_gram73_checked

def box11439_3_gram59 : Tree 12 := .split 0 0x0 3 5 (-77195144695124) box11439_3_gram60 box11439_3_gram61
private theorem box11439_3_gram59_checked : box11439_3_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram59_run box11439_3_gram59_left_eq box11439_3_gram59_right_eq box11439_3_gram60_checked box11439_3_gram61_checked

private theorem box11439_3_gram74_run : box11439_3_gram58_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram58_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram58_right

private def box11439_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram58_right 0 0 3 5 (-77195144695124) false).map Grid.toRows)
private def box11439_3_gram74_left : Option (Grid 12) := box11439_3_gram74_leftRows.map Grid.ofRows
private theorem box11439_3_gram74_left_eq : splitChild? row11439Orientation.signs box11439_3_gram58_right 0 0 3 5 (-77195144695124) false = box11439_3_gram74_left := by decide +kernel

private def box11439_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram58_right 0 0 3 5 (-77195144695124) true).map Grid.toRows)
private def box11439_3_gram74_right : Option (Grid 12) := box11439_3_gram74_rightRows.map Grid.ofRows
private theorem box11439_3_gram74_right_eq : splitChild? row11439Orientation.signs box11439_3_gram58_right 0 0 3 5 (-77195144695124) true = box11439_3_gram74_right := by decide +kernel

private def box11439_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram74_left.bind (run row11439Orientation.signs 21 0xa43232414280425021505140843082305130431082a5a243504340313240431042534053403143508530))).map Grid.toRows)
private def box11439_3_gram75_run0 : Option (Grid 12) := box11439_3_gram75_run0Rows.map Grid.ofRows
private theorem box11439_3_gram75_run0_eq : (box11439_3_gram74_left.bind (run row11439Orientation.signs 21 0xa43232414280425021505140843082305130431082a5a243504340313240431042534053403143508530)) = box11439_3_gram75_run0 := by decide +kernel

private theorem box11439_3_gram75_run : box11439_3_gram74_left.bind (run row11439Orientation.signs 21 0xa43232414280425021505140843082305130431082a5a243504340313240431042534053403143508530) = box11439_3_gram75_run0 :=
  box11439_3_gram75_run0_eq

def box11439_3_gram75 : Tree 12 := .close 21 0xa43232414280425021505140843082305130431082a5a243504340313240431042534053403143508530
private theorem box11439_3_gram75_checked : box11439_3_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram74_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram75_run (by decide +kernel)

private theorem box11439_3_gram76_run : box11439_3_gram74_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram74_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram74_right

private def box11439_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram74_right 0 0 0 5 (158156286363844) false).map Grid.toRows)
private def box11439_3_gram76_left : Option (Grid 12) := box11439_3_gram76_leftRows.map Grid.ofRows
private theorem box11439_3_gram76_left_eq : splitChild? row11439Orientation.signs box11439_3_gram74_right 0 0 0 5 (158156286363844) false = box11439_3_gram76_left := by decide +kernel

private def box11439_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram74_right 0 0 0 5 (158156286363844) true).map Grid.toRows)
private def box11439_3_gram76_right : Option (Grid 12) := box11439_3_gram76_rightRows.map Grid.ofRows
private theorem box11439_3_gram76_right_eq : splitChild? row11439Orientation.signs box11439_3_gram74_right 0 0 0 5 (158156286363844) true = box11439_3_gram76_right := by decide +kernel

private theorem box11439_3_gram77_run : box11439_3_gram76_left.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram76_left :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram76_left

private def box11439_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram76_left 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box11439_3_gram77_left : Option (Grid 12) := box11439_3_gram77_leftRows.map Grid.ofRows
private theorem box11439_3_gram77_left_eq : splitChild? row11439Orientation.signs box11439_3_gram76_left 0 0 3 10 (-63937605559043) false = box11439_3_gram77_left := by decide +kernel

private def box11439_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram76_left 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box11439_3_gram77_right : Option (Grid 12) := box11439_3_gram77_rightRows.map Grid.ofRows
private theorem box11439_3_gram77_right_eq : splitChild? row11439Orientation.signs box11439_3_gram76_left 0 0 3 10 (-63937605559043) true = box11439_3_gram77_right := by decide +kernel

private theorem box11439_3_gram78_run : box11439_3_gram77_left.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram77_left :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram77_left

private def box11439_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram77_left 0 0 3 5 (-47011704925883) false).map Grid.toRows)
private def box11439_3_gram78_left : Option (Grid 12) := box11439_3_gram78_leftRows.map Grid.ofRows
private theorem box11439_3_gram78_left_eq : splitChild? row11439Orientation.signs box11439_3_gram77_left 0 0 3 5 (-47011704925883) false = box11439_3_gram78_left := by decide +kernel

private def box11439_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram77_left 0 0 3 5 (-47011704925883) true).map Grid.toRows)
private def box11439_3_gram78_right : Option (Grid 12) := box11439_3_gram78_rightRows.map Grid.ofRows
private theorem box11439_3_gram78_right_eq : splitChild? row11439Orientation.signs box11439_3_gram77_left 0 0 3 5 (-47011704925883) true = box11439_3_gram78_right := by decide +kernel

private def box11439_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram78_left.bind (run row11439Orientation.signs 32 0xa352a2713241a7808730213032a570a5a1834253a243a043a0523270817042508730431070a570838753a243a043a052403142504310a27585a3a073a753405340314350))).map Grid.toRows)
private def box11439_3_gram79_run0 : Option (Grid 12) := box11439_3_gram79_run0Rows.map Grid.ofRows
private theorem box11439_3_gram79_run0_eq : (box11439_3_gram78_left.bind (run row11439Orientation.signs 32 0xa352a2713241a7808730213032a570a5a1834253a243a043a0523270817042508730431070a570838753a243a043a052403142504310a27585a3a073a753405340314350)) = box11439_3_gram79_run0 := by decide +kernel

private def box11439_3_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram79_run0.bind (run row11439Orientation.signs 2 0xa352a271))).map Grid.toRows)
private def box11439_3_gram79_run32 : Option (Grid 12) := box11439_3_gram79_run32Rows.map Grid.ofRows
private theorem box11439_3_gram79_run32_eq : (box11439_3_gram79_run0.bind (run row11439Orientation.signs 2 0xa352a271)) = box11439_3_gram79_run32 := by decide +kernel

private theorem box11439_3_gram79_run : box11439_3_gram78_left.bind (run row11439Orientation.signs 34 0xa352a2713241a7808730213032a570a5a1834253a243a043a0523270817042508730431070a570838753a243a043a052403142504310a27585a3a073a753405340314350) = box11439_3_gram79_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0xa352a2713241a7808730213032a570a5a1834253a243a043a0523270817042508730431070a570838753a243a043a052403142504310a27585a3a073a753405340314350 box11439_3_gram79_run0_eq (box11439_3_gram79_run32_eq)

def box11439_3_gram79 : Tree 12 := .close 34 0xa352a2713241a7808730213032a570a5a1834253a243a043a0523270817042508730431070a570838753a243a043a052403142504310a27585a3a073a753405340314350
private theorem box11439_3_gram79_checked : box11439_3_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram79_run (by decide +kernel)

private def box11439_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram78_right.bind (run row11439Orientation.signs 1 0xa753))).map Grid.toRows)
private def box11439_3_gram80_run0 : Option (Grid 12) := box11439_3_gram80_run0Rows.map Grid.ofRows
private theorem box11439_3_gram80_run0_eq : (box11439_3_gram78_right.bind (run row11439Orientation.signs 1 0xa753)) = box11439_3_gram80_run0 := by decide +kernel

private theorem box11439_3_gram80_run : box11439_3_gram78_right.bind (run row11439Orientation.signs 1 0xa753) = box11439_3_gram80_run0 :=
  box11439_3_gram80_run0_eq

private def box11439_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram80_run0 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box11439_3_gram80_left : Option (Grid 12) := box11439_3_gram80_leftRows.map Grid.ofRows
private theorem box11439_3_gram80_left_eq : splitChild? row11439Orientation.signs box11439_3_gram80_run0 0 0 0 5 (134601616162643) false = box11439_3_gram80_left := by decide +kernel

private def box11439_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram80_run0 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box11439_3_gram80_right : Option (Grid 12) := box11439_3_gram80_rightRows.map Grid.ofRows
private theorem box11439_3_gram80_right_eq : splitChild? row11439Orientation.signs box11439_3_gram80_run0 0 0 0 5 (134601616162643) true = box11439_3_gram80_right := by decide +kernel

private def box11439_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram80_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130))).map Grid.toRows)
private def box11439_3_gram81_run0 : Option (Grid 12) := box11439_3_gram81_run0Rows.map Grid.ofRows
private theorem box11439_3_gram81_run0_eq : (box11439_3_gram80_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130)) = box11439_3_gram81_run0 := by decide +kernel

private theorem box11439_3_gram81_run : box11439_3_gram80_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130) = box11439_3_gram81_run0 :=
  box11439_3_gram81_run0_eq

def box11439_3_gram81 : Tree 12 := .close 6 0xa273a2533250321021505130
private theorem box11439_3_gram81_checked : box11439_3_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram81_run (by decide +kernel)

private def box11439_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram80_right.bind (run row11439Orientation.signs 23 0x4031432140212130432032a5a2534253a24332412130431032a5a243324140312170425043107053405340314350))).map Grid.toRows)
private def box11439_3_gram82_run0 : Option (Grid 12) := box11439_3_gram82_run0Rows.map Grid.ofRows
private theorem box11439_3_gram82_run0_eq : (box11439_3_gram80_right.bind (run row11439Orientation.signs 23 0x4031432140212130432032a5a2534253a24332412130431032a5a243324140312170425043107053405340314350)) = box11439_3_gram82_run0 := by decide +kernel

private theorem box11439_3_gram82_run : box11439_3_gram80_right.bind (run row11439Orientation.signs 23 0x4031432140212130432032a5a2534253a24332412130431032a5a243324140312170425043107053405340314350) = box11439_3_gram82_run0 :=
  box11439_3_gram82_run0_eq

def box11439_3_gram82 : Tree 12 := .close 23 0x4031432140212130432032a5a2534253a24332412130431032a5a243324140312170425043107053405340314350
private theorem box11439_3_gram82_checked : box11439_3_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram82_run (by decide +kernel)

def box11439_3_gram80 : Tree 12 := .split 1 0xa753 0 5 (134601616162643) box11439_3_gram81 box11439_3_gram82
private theorem box11439_3_gram80_checked : box11439_3_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram78_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram80_run box11439_3_gram80_left_eq box11439_3_gram80_right_eq box11439_3_gram81_checked box11439_3_gram82_checked

def box11439_3_gram78 : Tree 12 := .split 0 0x0 3 5 (-47011704925883) box11439_3_gram79 box11439_3_gram80
private theorem box11439_3_gram78_checked : box11439_3_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram77_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram78_run box11439_3_gram78_left_eq box11439_3_gram78_right_eq box11439_3_gram79_checked box11439_3_gram80_checked

private def box11439_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram77_right.bind (run row11439Orientation.signs 3 0x403143a5a183))).map Grid.toRows)
private def box11439_3_gram83_run0 : Option (Grid 12) := box11439_3_gram83_run0Rows.map Grid.ofRows
private theorem box11439_3_gram83_run0_eq : (box11439_3_gram77_right.bind (run row11439Orientation.signs 3 0x403143a5a183)) = box11439_3_gram83_run0 := by decide +kernel

private theorem box11439_3_gram83_run : box11439_3_gram77_right.bind (run row11439Orientation.signs 3 0x403143a5a183) = box11439_3_gram83_run0 :=
  box11439_3_gram83_run0_eq

private def box11439_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram83_run0 0 0 3 5 (-47011704925883) false).map Grid.toRows)
private def box11439_3_gram83_left : Option (Grid 12) := box11439_3_gram83_leftRows.map Grid.ofRows
private theorem box11439_3_gram83_left_eq : splitChild? row11439Orientation.signs box11439_3_gram83_run0 0 0 3 5 (-47011704925883) false = box11439_3_gram83_left := by decide +kernel

private def box11439_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram83_run0 0 0 3 5 (-47011704925883) true).map Grid.toRows)
private def box11439_3_gram83_right : Option (Grid 12) := box11439_3_gram83_rightRows.map Grid.ofRows
private theorem box11439_3_gram83_right_eq : splitChild? row11439Orientation.signs box11439_3_gram83_run0 0 0 3 5 (-47011704925883) true = box11439_3_gram83_right := by decide +kernel

private def box11439_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130))).map Grid.toRows)
private def box11439_3_gram84_run0 : Option (Grid 12) := box11439_3_gram84_run0Rows.map Grid.ofRows
private theorem box11439_3_gram84_run0_eq : (box11439_3_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130)) = box11439_3_gram84_run0 := by decide +kernel

private theorem box11439_3_gram84_run : box11439_3_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130) = box11439_3_gram84_run0 :=
  box11439_3_gram84_run0_eq

def box11439_3_gram84 : Tree 12 := .close 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130
private theorem box11439_3_gram84_checked : box11439_3_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram83_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram84_run (by decide +kernel)

private def box11439_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram83_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_3_gram85_run0 : Option (Grid 12) := box11439_3_gram85_run0Rows.map Grid.ofRows
private theorem box11439_3_gram85_run0_eq : (box11439_3_gram83_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_3_gram85_run0 := by decide +kernel

private theorem box11439_3_gram85_run : box11439_3_gram83_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_3_gram85_run0 :=
  box11439_3_gram85_run0_eq

private def box11439_3_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram85_run0 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box11439_3_gram85_left : Option (Grid 12) := box11439_3_gram85_leftRows.map Grid.ofRows
private theorem box11439_3_gram85_left_eq : splitChild? row11439Orientation.signs box11439_3_gram85_run0 0 0 0 5 (134601616162643) false = box11439_3_gram85_left := by decide +kernel

private def box11439_3_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram85_run0 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box11439_3_gram85_right : Option (Grid 12) := box11439_3_gram85_rightRows.map Grid.ofRows
private theorem box11439_3_gram85_right_eq : splitChild? row11439Orientation.signs box11439_3_gram85_run0 0 0 0 5 (134601616162643) true = box11439_3_gram85_right := by decide +kernel

private def box11439_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram85_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130))).map Grid.toRows)
private def box11439_3_gram86_run0 : Option (Grid 12) := box11439_3_gram86_run0Rows.map Grid.ofRows
private theorem box11439_3_gram86_run0_eq : (box11439_3_gram85_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130)) = box11439_3_gram86_run0 := by decide +kernel

private theorem box11439_3_gram86_run : box11439_3_gram85_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130) = box11439_3_gram86_run0 :=
  box11439_3_gram86_run0_eq

def box11439_3_gram86 : Tree 12 := .close 7 0xa253a24342503250321021505130
private theorem box11439_3_gram86_checked : box11439_3_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram85_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram86_run (by decide +kernel)

private def box11439_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram85_right.bind (run row11439Orientation.signs 11 0xa432324142502130432032a54053a243403143504250))).map Grid.toRows)
private def box11439_3_gram87_run0 : Option (Grid 12) := box11439_3_gram87_run0Rows.map Grid.ofRows
private theorem box11439_3_gram87_run0_eq : (box11439_3_gram85_right.bind (run row11439Orientation.signs 11 0xa432324142502130432032a54053a243403143504250)) = box11439_3_gram87_run0 := by decide +kernel

private theorem box11439_3_gram87_run : box11439_3_gram85_right.bind (run row11439Orientation.signs 11 0xa432324142502130432032a54053a243403143504250) = box11439_3_gram87_run0 :=
  box11439_3_gram87_run0_eq

def box11439_3_gram87 : Tree 12 := .close 11 0xa432324142502130432032a54053a243403143504250
private theorem box11439_3_gram87_checked : box11439_3_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram85_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram87_run (by decide +kernel)

def box11439_3_gram85 : Tree 12 := .split 2 0x32707053 0 5 (134601616162643) box11439_3_gram86 box11439_3_gram87
private theorem box11439_3_gram85_checked : box11439_3_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram83_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram85_run box11439_3_gram85_left_eq box11439_3_gram85_right_eq box11439_3_gram86_checked box11439_3_gram87_checked

def box11439_3_gram83 : Tree 12 := .split 3 0x403143a5a183 3 5 (-47011704925883) box11439_3_gram84 box11439_3_gram85
private theorem box11439_3_gram83_checked : box11439_3_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram77_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram83_run box11439_3_gram83_left_eq box11439_3_gram83_right_eq box11439_3_gram84_checked box11439_3_gram85_checked

def box11439_3_gram77 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box11439_3_gram78 box11439_3_gram83
private theorem box11439_3_gram77_checked : box11439_3_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram76_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram77_run box11439_3_gram77_left_eq box11439_3_gram77_right_eq box11439_3_gram78_checked box11439_3_gram83_checked

private def box11439_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052))).map Grid.toRows)
private def box11439_3_gram88_run0 : Option (Grid 12) := box11439_3_gram88_run0Rows.map Grid.ofRows
private theorem box11439_3_gram88_run0_eq : (box11439_3_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052)) = box11439_3_gram88_run0 := by decide +kernel

private theorem box11439_3_gram88_run : box11439_3_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052) = box11439_3_gram88_run0 :=
  box11439_3_gram88_run0_eq

def box11439_3_gram88 : Tree 12 := .close 10 0x3241213032a5a243324121704250431040537052
private theorem box11439_3_gram88_checked : box11439_3_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram76_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram88_run (by decide +kernel)

def box11439_3_gram76 : Tree 12 := .split 0 0x0 0 5 (158156286363844) box11439_3_gram77 box11439_3_gram88
private theorem box11439_3_gram76_checked : box11439_3_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram74_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram76_run box11439_3_gram76_left_eq box11439_3_gram76_right_eq box11439_3_gram77_checked box11439_3_gram88_checked

def box11439_3_gram74 : Tree 12 := .split 0 0x0 3 5 (-77195144695124) box11439_3_gram75 box11439_3_gram76
private theorem box11439_3_gram74_checked : box11439_3_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram58_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram74_run box11439_3_gram74_left_eq box11439_3_gram74_right_eq box11439_3_gram75_checked box11439_3_gram76_checked

def box11439_3_gram58 : Tree 12 := .split 3 0x327070526052 3 10 (-111046945961444) box11439_3_gram59 box11439_3_gram74
theorem box11439_3_gram58_checked : box11439_3_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram58_run box11439_3_gram58_left_eq box11439_3_gram58_right_eq box11439_3_gram59_checked box11439_3_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
