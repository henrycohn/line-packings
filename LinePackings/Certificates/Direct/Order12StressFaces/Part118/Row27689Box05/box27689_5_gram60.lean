module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

/-! # Gram checks for row 27689 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram4_right.bind (run row27689Orientation.signs 1 0xb397))).map Grid.toRows)
private def box27689_5_gram60_run0 : Option (Grid 12) := box27689_5_gram60_run0Rows.map Grid.ofRows
private theorem box27689_5_gram60_run0_eq : (box27689_5_gram4_right.bind (run row27689Orientation.signs 1 0xb397)) = box27689_5_gram60_run0 := by decide +kernel

private theorem box27689_5_gram60_run : box27689_5_gram4_right.bind (run row27689Orientation.signs 1 0xb397) = box27689_5_gram60_run0 :=
  box27689_5_gram60_run0_eq

private def box27689_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram60_run0 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27689_5_gram60_left : Option (Grid 12) := box27689_5_gram60_leftRows.map Grid.ofRows
private theorem box27689_5_gram60_left_eq : splitChild? row27689Orientation.signs box27689_5_gram60_run0 0 0 1 7 (-65738790323292) false = box27689_5_gram60_left := by decide +kernel

private def box27689_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram60_run0 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27689_5_gram60_right : Option (Grid 12) := box27689_5_gram60_rightRows.map Grid.ofRows
private theorem box27689_5_gram60_right_eq : splitChild? row27689Orientation.signs box27689_5_gram60_run0 0 0 1 7 (-65738790323292) true = box27689_5_gram60_right := by decide +kernel

private def box27689_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram60_left.bind (run row27689Orientation.signs 12 0x82738253523173212130321085a7213075a885a732717531))).map Grid.toRows)
private def box27689_5_gram61_run0 : Option (Grid 12) := box27689_5_gram61_run0Rows.map Grid.ofRows
private theorem box27689_5_gram61_run0_eq : (box27689_5_gram60_left.bind (run row27689Orientation.signs 12 0x82738253523173212130321085a7213075a885a732717531)) = box27689_5_gram61_run0 := by decide +kernel

private theorem box27689_5_gram61_run : box27689_5_gram60_left.bind (run row27689Orientation.signs 12 0x82738253523173212130321085a7213075a885a732717531) = box27689_5_gram61_run0 :=
  box27689_5_gram61_run0_eq

def box27689_5_gram61 : Tree 12 := .close 12 0x82738253523173212130321085a7213075a885a732717531
private theorem box27689_5_gram61_checked : box27689_5_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram61_run (by decide +kernel)

private theorem box27689_5_gram62_run : box27689_5_gram60_right.bind (run row27689Orientation.signs 0 0x0) = box27689_5_gram60_right :=
  run_from_zero row27689Orientation.signs 0 box27689_5_gram60_right

private def box27689_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram60_right 0 0 3 7 (160380393783412) false).map Grid.toRows)
private def box27689_5_gram62_left : Option (Grid 12) := box27689_5_gram62_leftRows.map Grid.ofRows
private theorem box27689_5_gram62_left_eq : splitChild? row27689Orientation.signs box27689_5_gram60_right 0 0 3 7 (160380393783412) false = box27689_5_gram62_left := by decide +kernel

private def box27689_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram60_right 0 0 3 7 (160380393783412) true).map Grid.toRows)
private def box27689_5_gram62_right : Option (Grid 12) := box27689_5_gram62_rightRows.map Grid.ofRows
private theorem box27689_5_gram62_right_eq : splitChild? row27689Orientation.signs box27689_5_gram60_right 0 0 3 7 (160380393783412) true = box27689_5_gram62_right := by decide +kernel

private def box27689_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram62_left.bind (run row27689Orientation.signs 4 0xa387b19391738073))).map Grid.toRows)
private def box27689_5_gram63_run0 : Option (Grid 12) := box27689_5_gram63_run0Rows.map Grid.ofRows
private theorem box27689_5_gram63_run0_eq : (box27689_5_gram62_left.bind (run row27689Orientation.signs 4 0xa387b19391738073)) = box27689_5_gram63_run0 := by decide +kernel

private theorem box27689_5_gram63_run : box27689_5_gram62_left.bind (run row27689Orientation.signs 4 0xa387b19391738073) = box27689_5_gram63_run0 :=
  box27689_5_gram63_run0_eq

private def box27689_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram63_run0 0 0 1 7 (-42361172280489) false).map Grid.toRows)
private def box27689_5_gram63_left : Option (Grid 12) := box27689_5_gram63_leftRows.map Grid.ofRows
private theorem box27689_5_gram63_left_eq : splitChild? row27689Orientation.signs box27689_5_gram63_run0 0 0 1 7 (-42361172280489) false = box27689_5_gram63_left := by decide +kernel

private def box27689_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram63_run0 0 0 1 7 (-42361172280489) true).map Grid.toRows)
private def box27689_5_gram63_right : Option (Grid 12) := box27689_5_gram63_rightRows.map Grid.ofRows
private theorem box27689_5_gram63_right_eq : splitChild? row27689Orientation.signs box27689_5_gram63_run0 0 0 1 7 (-42361172280489) true = box27689_5_gram63_right := by decide +kernel

private def box27689_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram63_left.bind (run row27689Orientation.signs 14 0x758385a775a375212130321052a32130321021303210217332717531))).map Grid.toRows)
private def box27689_5_gram64_run0 : Option (Grid 12) := box27689_5_gram64_run0Rows.map Grid.ofRows
private theorem box27689_5_gram64_run0_eq : (box27689_5_gram63_left.bind (run row27689Orientation.signs 14 0x758385a775a375212130321052a32130321021303210217332717531)) = box27689_5_gram64_run0 := by decide +kernel

private theorem box27689_5_gram64_run : box27689_5_gram63_left.bind (run row27689Orientation.signs 14 0x758385a775a375212130321052a32130321021303210217332717531) = box27689_5_gram64_run0 :=
  box27689_5_gram64_run0_eq

def box27689_5_gram64 : Tree 12 := .close 14 0x758385a775a375212130321052a32130321021303210217332717531
private theorem box27689_5_gram64_checked : box27689_5_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram64_run (by decide +kernel)

private def box27689_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram63_right.bind (run row27689Orientation.signs 24 0x827132a021808271a051218021308273504354a1a47132a0a17575a375a1a051a187a1748174a0839143804350434371))).map Grid.toRows)
private def box27689_5_gram65_run0 : Option (Grid 12) := box27689_5_gram65_run0Rows.map Grid.ofRows
private theorem box27689_5_gram65_run0_eq : (box27689_5_gram63_right.bind (run row27689Orientation.signs 24 0x827132a021808271a051218021308273504354a1a47132a0a17575a375a1a051a187a1748174a0839143804350434371)) = box27689_5_gram65_run0 := by decide +kernel

private theorem box27689_5_gram65_run : box27689_5_gram63_right.bind (run row27689Orientation.signs 24 0x827132a021808271a051218021308273504354a1a47132a0a17575a375a1a051a187a1748174a0839143804350434371) = box27689_5_gram65_run0 :=
  box27689_5_gram65_run0_eq

private def box27689_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram65_run0 0 0 3 7 (137568341385063) false).map Grid.toRows)
private def box27689_5_gram65_left : Option (Grid 12) := box27689_5_gram65_leftRows.map Grid.ofRows
private theorem box27689_5_gram65_left_eq : splitChild? row27689Orientation.signs box27689_5_gram65_run0 0 0 3 7 (137568341385063) false = box27689_5_gram65_left := by decide +kernel

private def box27689_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram65_run0 0 0 3 7 (137568341385063) true).map Grid.toRows)
private def box27689_5_gram65_right : Option (Grid 12) := box27689_5_gram65_rightRows.map Grid.ofRows
private theorem box27689_5_gram65_right_eq : splitChild? row27689Orientation.signs box27689_5_gram65_run0 0 0 3 7 (137568341385063) true = box27689_5_gram65_right := by decide +kernel

private def box27689_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram65_left.bind (run row27689Orientation.signs 32 0x52b6b27552a3a253b562b281827132a02180b597b19752b697a395a352a3b281957182712180a940b597b197b17597a395a375a380739143a0438043b571957182714351a051705195415341403143a032a02180a940a17575a354a350a39783a043a082a4718271a05121809840a387a187a08781738073827170312180))).map Grid.toRows)
private def box27689_5_gram66_run0 : Option (Grid 12) := box27689_5_gram66_run0Rows.map Grid.ofRows
private theorem box27689_5_gram66_run0_eq : (box27689_5_gram65_left.bind (run row27689Orientation.signs 32 0x52b6b27552a3a253b562b281827132a02180b597b19752b697a395a352a3b281957182712180a940b597b197b17597a395a375a380739143a0438043b571957182714351a051705195415341403143a032a02180a940a17575a354a350a39783a043a082a4718271a05121809840a387a187a08781738073827170312180)) = box27689_5_gram66_run0 := by decide +kernel

private def box27689_5_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram66_run0.bind (run row27689Orientation.signs 31 0x52b6b27552a3a253b562b281827132a02180b597b19752b697a395a352a3b281957182712180a940b597b197b17597a395a375a380739143a0438043b571))).map Grid.toRows)
private def box27689_5_gram66_run32 : Option (Grid 12) := box27689_5_gram66_run32Rows.map Grid.ofRows
private theorem box27689_5_gram66_run32_eq : (box27689_5_gram66_run0.bind (run row27689Orientation.signs 31 0x52b6b27552a3a253b562b281827132a02180b597b19752b697a395a352a3b281957182712180a940b597b197b17597a395a375a380739143a0438043b571)) = box27689_5_gram66_run32 := by decide +kernel

private theorem box27689_5_gram66_run : box27689_5_gram65_left.bind (run row27689Orientation.signs 63 0x52b6b27552a3a253b562b281827132a02180b597b19752b697a395a352a3b281957182712180a940b597b197b17597a395a375a380739143a0438043b571957182714351a051705195415341403143a032a02180a940a17575a354a350a39783a043a082a4718271a05121809840a387a187a08781738073827170312180) = box27689_5_gram66_run32 :=
  run_from_eq row27689Orientation.signs 32 31 0x52b6b27552a3a253b562b281827132a02180b597b19752b697a395a352a3b281957182712180a940b597b197b17597a395a375a380739143a0438043b571957182714351a051705195415341403143a032a02180a940a17575a354a350a39783a043a082a4718271a05121809840a387a187a08781738073827170312180 box27689_5_gram66_run0_eq (box27689_5_gram66_run32_eq)

def box27689_5_gram66 : Tree 12 := .close 63 0x52b6b27552a3a253b562b281827132a02180b597b19752b697a395a352a3b281957182712180a940b597b197b17597a395a375a380739143a0438043b571957182714351a051705195415341403143a032a02180a940a17575a354a350a39783a043a082a4718271a05121809840a387a187a08781738073827170312180
private theorem box27689_5_gram66_checked : box27689_5_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram65_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram66_run (by decide +kernel)

private def box27689_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram65_right.bind (run row27689Orientation.signs 32 0x725175417521218052b654a3b59381939843804380a2a0829571b27182714351a05195415341543198402130b397b197a38754a398739143804350434371327197317531))).map Grid.toRows)
private def box27689_5_gram67_run0 : Option (Grid 12) := box27689_5_gram67_run0Rows.map Grid.ofRows
private theorem box27689_5_gram67_run0_eq : (box27689_5_gram65_right.bind (run row27689Orientation.signs 32 0x725175417521218052b654a3b59381939843804380a2a0829571b27182714351a05195415341543198402130b397b197a38754a398739143804350434371327197317531)) = box27689_5_gram67_run0 := by decide +kernel

private def box27689_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram67_run0.bind (run row27689Orientation.signs 2 0x72517541))).map Grid.toRows)
private def box27689_5_gram67_run32 : Option (Grid 12) := box27689_5_gram67_run32Rows.map Grid.ofRows
private theorem box27689_5_gram67_run32_eq : (box27689_5_gram67_run0.bind (run row27689Orientation.signs 2 0x72517541)) = box27689_5_gram67_run32 := by decide +kernel

private theorem box27689_5_gram67_run : box27689_5_gram65_right.bind (run row27689Orientation.signs 34 0x725175417521218052b654a3b59381939843804380a2a0829571b27182714351a05195415341543198402130b397b197a38754a398739143804350434371327197317531) = box27689_5_gram67_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x725175417521218052b654a3b59381939843804380a2a0829571b27182714351a05195415341543198402130b397b197a38754a398739143804350434371327197317531 box27689_5_gram67_run0_eq (box27689_5_gram67_run32_eq)

def box27689_5_gram67 : Tree 12 := .close 34 0x725175417521218052b654a3b59381939843804380a2a0829571b27182714351a05195415341543198402130b397b197a38754a398739143804350434371327197317531
private theorem box27689_5_gram67_checked : box27689_5_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram67_run (by decide +kernel)

def box27689_5_gram65 : Tree 12 := .split 24 0x827132a021808271a051218021308273504354a1a47132a0a17575a375a1a051a187a1748174a0839143804350434371 3 7 (137568341385063) box27689_5_gram66 box27689_5_gram67
private theorem box27689_5_gram65_checked : box27689_5_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram63_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram65_run box27689_5_gram65_left_eq box27689_5_gram65_right_eq box27689_5_gram66_checked box27689_5_gram67_checked

def box27689_5_gram63 : Tree 12 := .split 4 0xa387b19391738073 1 7 (-42361172280489) box27689_5_gram64 box27689_5_gram65
private theorem box27689_5_gram63_checked : box27689_5_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram62_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram63_run box27689_5_gram63_left_eq box27689_5_gram63_right_eq box27689_5_gram64_checked box27689_5_gram65_checked

private def box27689_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram62_right.bind (run row27689Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27689_5_gram68_run0 : Option (Grid 12) := box27689_5_gram68_run0Rows.map Grid.ofRows
private theorem box27689_5_gram68_run0_eq : (box27689_5_gram62_right.bind (run row27689Orientation.signs 1 0x7043)) = box27689_5_gram68_run0 := by decide +kernel

private theorem box27689_5_gram68_run : box27689_5_gram62_right.bind (run row27689Orientation.signs 1 0x7043) = box27689_5_gram68_run0 :=
  box27689_5_gram68_run0_eq

def box27689_5_gram68 : Tree 12 := .close 1 0x7043
private theorem box27689_5_gram68_checked : box27689_5_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram68_run (by decide +kernel)

def box27689_5_gram62 : Tree 12 := .split 0 0x0 3 7 (160380393783412) box27689_5_gram63 box27689_5_gram68
private theorem box27689_5_gram62_checked : box27689_5_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram62_run box27689_5_gram62_left_eq box27689_5_gram62_right_eq box27689_5_gram63_checked box27689_5_gram68_checked

def box27689_5_gram60 : Tree 12 := .split 1 0xb397 1 7 (-65738790323292) box27689_5_gram61 box27689_5_gram62
theorem box27689_5_gram60_checked : box27689_5_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram60_run box27689_5_gram60_left_eq box27689_5_gram60_right_eq box27689_5_gram61_checked box27689_5_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
