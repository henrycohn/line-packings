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
private def box17503_10_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram620_left.bind (run row17503Orientation.signs 8 0x82a5a28591a482a5a285408184a582a5a985))).map Grid.toRows)
private def box17503_10_gram621_run0 : Option (Grid 11) := box17503_10_gram621_run0Rows.map Grid.ofRows
private theorem box17503_10_gram621_run0_eq : (box17503_10_gram620_left.bind (run row17503Orientation.signs 8 0x82a5a28591a482a5a285408184a582a5a985)) = box17503_10_gram621_run0 := by decide +kernel

private def box17503_10_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram621_run0.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_10_gram621_run8 : Option (Grid 11) := box17503_10_gram621_run8Rows.map Grid.ofRows
private theorem box17503_10_gram621_run8_eq : (box17503_10_gram621_run0.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_10_gram621_run8 := by decide +kernel

private theorem box17503_10_gram621_run : box17503_10_gram620_left.bind (run row17503Orientation.signs 9 0x82a5a28591a482a5a285408184a582a5a985) = box17503_10_gram621_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a5a28591a482a5a285408184a582a5a985 box17503_10_gram621_run0_eq (box17503_10_gram621_run8_eq)

private def box17503_10_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram621_run8 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram621_left : Option (Grid 11) := box17503_10_gram621_leftRows.map Grid.ofRows
private theorem box17503_10_gram621_left_eq : splitChild? row17503Orientation.signs box17503_10_gram621_run8 0 0 1 8 (53122524400617) false = box17503_10_gram621_left := by decide +kernel

private def box17503_10_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram621_run8 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram621_right : Option (Grid 11) := box17503_10_gram621_rightRows.map Grid.ofRows
private theorem box17503_10_gram621_right_eq : splitChild? row17503Orientation.signs box17503_10_gram621_run8 0 0 1 8 (53122524400617) true = box17503_10_gram621_right := by decide +kernel

private def box17503_10_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram621_left.bind (run row17503Orientation.signs 8 0xa98061204381728190817081904187312180))).map Grid.toRows)
private def box17503_10_gram622_run0 : Option (Grid 11) := box17503_10_gram622_run0Rows.map Grid.ofRows
private theorem box17503_10_gram622_run0_eq : (box17503_10_gram621_left.bind (run row17503Orientation.signs 8 0xa98061204381728190817081904187312180)) = box17503_10_gram622_run0 := by decide +kernel

private def box17503_10_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram622_run0.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_10_gram622_run8 : Option (Grid 11) := box17503_10_gram622_run8Rows.map Grid.ofRows
private theorem box17503_10_gram622_run8_eq : (box17503_10_gram622_run0.bind (run row17503Orientation.signs 1 0xa980)) = box17503_10_gram622_run8 := by decide +kernel

private theorem box17503_10_gram622_run : box17503_10_gram621_left.bind (run row17503Orientation.signs 9 0xa98061204381728190817081904187312180) = box17503_10_gram622_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa98061204381728190817081904187312180 box17503_10_gram622_run0_eq (box17503_10_gram622_run8_eq)

private def box17503_10_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram622_run8 0 0 1 10 (173895602054986) false).map Grid.toRows)
private def box17503_10_gram622_left : Option (Grid 11) := box17503_10_gram622_leftRows.map Grid.ofRows
private theorem box17503_10_gram622_left_eq : splitChild? row17503Orientation.signs box17503_10_gram622_run8 0 0 1 10 (173895602054986) false = box17503_10_gram622_left := by decide +kernel

private def box17503_10_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram622_run8 0 0 1 10 (173895602054986) true).map Grid.toRows)
private def box17503_10_gram622_right : Option (Grid 11) := box17503_10_gram622_rightRows.map Grid.ofRows
private theorem box17503_10_gram622_right_eq : splitChild? row17503Orientation.signs box17503_10_gram622_run8 0 0 1 10 (173895602054986) true = box17503_10_gram622_right := by decide +kernel

private def box17503_10_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram622_left.bind (run row17503Orientation.signs 8 0x908191a48671a98061949781908191a44310408184a192a1a071))).map Grid.toRows)
private def box17503_10_gram623_run0 : Option (Grid 11) := box17503_10_gram623_run0Rows.map Grid.ofRows
private theorem box17503_10_gram623_run0_eq : (box17503_10_gram622_left.bind (run row17503Orientation.signs 8 0x908191a48671a98061949781908191a44310408184a192a1a071)) = box17503_10_gram623_run0 := by decide +kernel

private def box17503_10_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram623_run0.bind (run row17503Orientation.signs 5 0x908191a48671a9806194))).map Grid.toRows)
private def box17503_10_gram623_run8 : Option (Grid 11) := box17503_10_gram623_run8Rows.map Grid.ofRows
private theorem box17503_10_gram623_run8_eq : (box17503_10_gram623_run0.bind (run row17503Orientation.signs 5 0x908191a48671a9806194)) = box17503_10_gram623_run8 := by decide +kernel

private theorem box17503_10_gram623_run : box17503_10_gram622_left.bind (run row17503Orientation.signs 13 0x908191a48671a98061949781908191a44310408184a192a1a071) = box17503_10_gram623_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x908191a48671a98061949781908191a44310408184a192a1a071 box17503_10_gram623_run0_eq (box17503_10_gram623_run8_eq)

private def box17503_10_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram623_run8 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram623_left : Option (Grid 11) := box17503_10_gram623_leftRows.map Grid.ofRows
private theorem box17503_10_gram623_left_eq : splitChild? row17503Orientation.signs box17503_10_gram623_run8 0 0 8 10 (-173895602054987) false = box17503_10_gram623_left := by decide +kernel

private def box17503_10_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram623_run8 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram623_right : Option (Grid 11) := box17503_10_gram623_rightRows.map Grid.ofRows
private theorem box17503_10_gram623_right_eq : splitChild? row17503Orientation.signs box17503_10_gram623_run8 0 0 8 10 (-173895602054987) true = box17503_10_gram623_right := by decide +kernel

private def box17503_10_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram623_left.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0421064a991a891a4a084408184a0a980))).map Grid.toRows)
private def box17503_10_gram624_run0 : Option (Grid 11) := box17503_10_gram624_run0Rows.map Grid.ofRows
private theorem box17503_10_gram624_run0_eq : (box17503_10_gram623_left.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0421064a991a891a4a084408184a0a980)) = box17503_10_gram624_run0 := by decide +kernel

private def box17503_10_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram624_run0.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0))).map Grid.toRows)
private def box17503_10_gram624_run8 : Option (Grid 11) := box17503_10_gram624_run8Rows.map Grid.ofRows
private theorem box17503_10_gram624_run8_eq : (box17503_10_gram624_run0.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0)) = box17503_10_gram624_run8 := by decide +kernel

private def box17503_10_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram624_run8.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a980824064204296))).map Grid.toRows)
private def box17503_10_gram624_run16 : Option (Grid 11) := box17503_10_gram624_run16Rows.map Grid.ofRows
private theorem box17503_10_gram624_run16_eq : (box17503_10_gram624_run8.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a980824064204296)) = box17503_10_gram624_run16 := by decide +kernel

private def box17503_10_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram624_run16.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a461946084))).map Grid.toRows)
private def box17503_10_gram624_run24 : Option (Grid 11) := box17503_10_gram624_run24Rows.map Grid.ofRows
private theorem box17503_10_gram624_run24_eq : (box17503_10_gram624_run16.bind (run row17503Orientation.signs 8 0x8162864286714280218082408420612021a9429682a5a28591a461946084)) = box17503_10_gram624_run24 := by decide +kernel

private def box17503_10_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram624_run24.bind (run row17503Orientation.signs 7 0x8162864286714280218082408420))).map Grid.toRows)
private def box17503_10_gram624_run32 : Option (Grid 11) := box17503_10_gram624_run32Rows.map Grid.ofRows
private theorem box17503_10_gram624_run32_eq : (box17503_10_gram624_run24.bind (run row17503Orientation.signs 7 0x8162864286714280218082408420)) = box17503_10_gram624_run32 := by decide +kernel

private theorem box17503_10_gram624_run : box17503_10_gram623_left.bind (run row17503Orientation.signs 39 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0421064a991a891a4a084408184a0a980) = box17503_10_gram624_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0421064a991a891a4a084408184a0a980 box17503_10_gram624_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0 box17503_10_gram624_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a980824064204296 box17503_10_gram624_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8162864286714280218082408420612021a9429682a5a28591a461946084 box17503_10_gram624_run24_eq (box17503_10_gram624_run32_eq))))

def box17503_10_gram624 : Tree 11 := .close 39 0x8162864286714280218082408420612021a9429682a5a28591a46194608492814081867184a0a9808240642042966194a0846084428140819271904184a0421064a991a891a4a084408184a0a980
private theorem box17503_10_gram624_checked : box17503_10_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram623_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram624_run (by decide +kernel)

private theorem box17503_10_gram625_run : box17503_10_gram623_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram623_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram623_right

private def box17503_10_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram623_right 0 0 1 8 (28818570191337) false).map Grid.toRows)
private def box17503_10_gram625_left : Option (Grid 11) := box17503_10_gram625_leftRows.map Grid.ofRows
private theorem box17503_10_gram625_left_eq : splitChild? row17503Orientation.signs box17503_10_gram623_right 0 0 1 8 (28818570191337) false = box17503_10_gram625_left := by decide +kernel

private def box17503_10_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram623_right 0 0 1 8 (28818570191337) true).map Grid.toRows)
private def box17503_10_gram625_right : Option (Grid 11) := box17503_10_gram625_rightRows.map Grid.ofRows
private theorem box17503_10_gram625_right_eq : splitChild? row17503Orientation.signs box17503_10_gram623_right 0 0 1 8 (28818570191337) true = box17503_10_gram625_right := by decide +kernel

private def box17503_10_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram625_left.bind (run row17503Orientation.signs 8 0x8164648261828462648142818671843161802180824043104210429660846481408186719271804187318431))).map Grid.toRows)
private def box17503_10_gram626_run0 : Option (Grid 11) := box17503_10_gram626_run0Rows.map Grid.ofRows
private theorem box17503_10_gram626_run0_eq : (box17503_10_gram625_left.bind (run row17503Orientation.signs 8 0x8164648261828462648142818671843161802180824043104210429660846481408186719271804187318431)) = box17503_10_gram626_run0 := by decide +kernel

private def box17503_10_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram626_run0.bind (run row17503Orientation.signs 8 0x81646482618284626481428186718431618021808240431042104296))).map Grid.toRows)
private def box17503_10_gram626_run8 : Option (Grid 11) := box17503_10_gram626_run8Rows.map Grid.ofRows
private theorem box17503_10_gram626_run8_eq : (box17503_10_gram626_run0.bind (run row17503Orientation.signs 8 0x81646482618284626481428186718431618021808240431042104296)) = box17503_10_gram626_run8 := by decide +kernel

private def box17503_10_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram626_run8.bind (run row17503Orientation.signs 6 0x816464826182846264814281))).map Grid.toRows)
private def box17503_10_gram626_run16 : Option (Grid 11) := box17503_10_gram626_run16Rows.map Grid.ofRows
private theorem box17503_10_gram626_run16_eq : (box17503_10_gram626_run8.bind (run row17503Orientation.signs 6 0x816464826182846264814281)) = box17503_10_gram626_run16 := by decide +kernel

private theorem box17503_10_gram626_run : box17503_10_gram625_left.bind (run row17503Orientation.signs 22 0x8164648261828462648142818671843161802180824043104210429660846481408186719271804187318431) = box17503_10_gram626_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8164648261828462648142818671843161802180824043104210429660846481408186719271804187318431 box17503_10_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x81646482618284626481428186718431618021808240431042104296 box17503_10_gram626_run8_eq (box17503_10_gram626_run16_eq))

def box17503_10_gram626 : Tree 11 := .close 22 0x8164648261828462648142818671843161802180824043104210429660846481408186719271804187318431
private theorem box17503_10_gram626_checked : box17503_10_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram625_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram626_run (by decide +kernel)

private def box17503_10_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram625_right.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a285608482544081867192718431648064206120431042814081843121804310421040818031))).map Grid.toRows)
private def box17503_10_gram627_run0 : Option (Grid 11) := box17503_10_gram627_run0Rows.map Grid.ofRows
private theorem box17503_10_gram627_run0_eq : (box17503_10_gram625_right.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a285608482544081867192718431648064206120431042814081843121804310421040818031)) = box17503_10_gram627_run0 := by decide +kernel

private def box17503_10_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram627_run0.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a2856084825440818671927184316480642061204310))).map Grid.toRows)
private def box17503_10_gram627_run8 : Option (Grid 11) := box17503_10_gram627_run8Rows.map Grid.ofRows
private theorem box17503_10_gram627_run8_eq : (box17503_10_gram627_run0.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a2856084825440818671927184316480642061204310)) = box17503_10_gram627_run8 := by decide +kernel

private def box17503_10_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram627_run8.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a28560848254))).map Grid.toRows)
private def box17503_10_gram627_run16 : Option (Grid 11) := box17503_10_gram627_run16Rows.map Grid.ofRows
private theorem box17503_10_gram627_run16_eq : (box17503_10_gram627_run8.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a28560848254)) = box17503_10_gram627_run16 := by decide +kernel

private def box17503_10_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram627_run16.bind (run row17503Orientation.signs 2 0x86424280))).map Grid.toRows)
private def box17503_10_gram627_run24 : Option (Grid 11) := box17503_10_gram627_run24Rows.map Grid.ofRows
private theorem box17503_10_gram627_run24_eq : (box17503_10_gram627_run16.bind (run row17503Orientation.signs 2 0x86424280)) = box17503_10_gram627_run24 := by decide +kernel

private theorem box17503_10_gram627_run : box17503_10_gram625_right.bind (run row17503Orientation.signs 26 0x86424280824084206420429682a5a285608482544081867192718431648064206120431042814081843121804310421040818031) = box17503_10_gram627_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x86424280824084206420429682a5a285608482544081867192718431648064206120431042814081843121804310421040818031 box17503_10_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x86424280824084206420429682a5a2856084825440818671927184316480642061204310 box17503_10_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x86424280824084206420429682a5a28560848254 box17503_10_gram627_run16_eq (box17503_10_gram627_run24_eq)))

def box17503_10_gram627 : Tree 11 := .close 26 0x86424280824084206420429682a5a285608482544081867192718431648064206120431042814081843121804310421040818031
private theorem box17503_10_gram627_checked : box17503_10_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram625_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram627_run (by decide +kernel)

def box17503_10_gram625 : Tree 11 := .split 0 0x0 1 8 (28818570191337) box17503_10_gram626 box17503_10_gram627
private theorem box17503_10_gram625_checked : box17503_10_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram623_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram625_run box17503_10_gram625_left_eq box17503_10_gram625_right_eq box17503_10_gram626_checked box17503_10_gram627_checked

def box17503_10_gram623 : Tree 11 := .split 13 0x908191a48671a98061949781908191a44310408184a192a1a071 8 10 (-173895602054987) box17503_10_gram624 box17503_10_gram625
private theorem box17503_10_gram623_checked : box17503_10_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram622_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram623_run box17503_10_gram623_left_eq box17503_10_gram623_right_eq box17503_10_gram624_checked box17503_10_gram625_checked

private def box17503_10_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram622_right.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081a34184a0408184a0a071a04140314310))).map Grid.toRows)
private def box17503_10_gram628_run0 : Option (Grid 11) := box17503_10_gram628_run0Rows.map Grid.ofRows
private theorem box17503_10_gram628_run0_eq : (box17503_10_gram622_right.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081a34184a0408184a0a071a04140314310)) = box17503_10_gram628_run0 := by decide +kernel

private def box17503_10_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram628_run0.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081))).map Grid.toRows)
private def box17503_10_gram628_run8 : Option (Grid 11) := box17503_10_gram628_run8Rows.map Grid.ofRows
private theorem box17503_10_gram628_run8_eq : (box17503_10_gram628_run0.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081)) = box17503_10_gram628_run8 := by decide +kernel

private def box17503_10_gram628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram628_run8.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a470814081))).map Grid.toRows)
private def box17503_10_gram628_run16 : Option (Grid 11) := box17503_10_gram628_run16Rows.map Grid.ofRows
private theorem box17503_10_gram628_run16_eq : (box17503_10_gram628_run8.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a470814081)) = box17503_10_gram628_run16 := by decide +kernel

private def box17503_10_gram628_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram628_run16.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a48073))).map Grid.toRows)
private def box17503_10_gram628_run24 : Option (Grid 11) := box17503_10_gram628_run24Rows.map Grid.ofRows
private theorem box17503_10_gram628_run24_eq : (box17503_10_gram628_run16.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a48073)) = box17503_10_gram628_run24 := by decide +kernel

private def box17503_10_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram628_run24.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a480737081))).map Grid.toRows)
private def box17503_10_gram628_run32 : Option (Grid 11) := box17503_10_gram628_run32Rows.map Grid.ofRows
private theorem box17503_10_gram628_run32_eq : (box17503_10_gram628_run24.bind (run row17503Orientation.signs 8 0x408184a053a8a38580734081a071a34184a0431053a8a38570a480737081)) = box17503_10_gram628_run32 := by decide +kernel

private def box17503_10_gram628_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram628_run32.bind (run row17503Orientation.signs 7 0x408184a053a8a38580734081a071))).map Grid.toRows)
private def box17503_10_gram628_run40 : Option (Grid 11) := box17503_10_gram628_run40Rows.map Grid.ofRows
private theorem box17503_10_gram628_run40_eq : (box17503_10_gram628_run32.bind (run row17503Orientation.signs 7 0x408184a053a8a38580734081a071)) = box17503_10_gram628_run40 := by decide +kernel

private theorem box17503_10_gram628_run : box17503_10_gram622_right.bind (run row17503Orientation.signs 47 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081a34184a0408184a0a071a04140314310) = box17503_10_gram628_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081a34184a0408184a0a071a04140314310 box17503_10_gram628_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081 box17503_10_gram628_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a470814081 box17503_10_gram628_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a48073 box17503_10_gram628_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x408184a053a8a38580734081a071a34184a0431053a8a38570a480737081 box17503_10_gram628_run32_eq (box17503_10_gram628_run40_eq)))))

private def box17503_10_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram628_run40 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram628_left : Option (Grid 11) := box17503_10_gram628_leftRows.map Grid.ofRows
private theorem box17503_10_gram628_left_eq : splitChild? row17503Orientation.signs box17503_10_gram628_run40 0 0 8 10 (-173895602054987) false = box17503_10_gram628_left := by decide +kernel

private def box17503_10_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram628_run40 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram628_right : Option (Grid 11) := box17503_10_gram628_rightRows.map Grid.ofRows
private theorem box17503_10_gram628_right_eq : splitChild? row17503Orientation.signs box17503_10_gram628_run40 0 0 8 10 (-173895602054987) true = box17503_10_gram628_right := by decide +kernel

private def box17503_10_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram628_left.bind (run row17503Orientation.signs 6 0xa031a38553a8a385a3414310))).map Grid.toRows)
private def box17503_10_gram629_run0 : Option (Grid 11) := box17503_10_gram629_run0Rows.map Grid.ofRows
private theorem box17503_10_gram629_run0_eq : (box17503_10_gram628_left.bind (run row17503Orientation.signs 6 0xa031a38553a8a385a3414310)) = box17503_10_gram629_run0 := by decide +kernel

private theorem box17503_10_gram629_run : box17503_10_gram628_left.bind (run row17503Orientation.signs 6 0xa031a38553a8a385a3414310) = box17503_10_gram629_run0 :=
  box17503_10_gram629_run0_eq

def box17503_10_gram629 : Tree 11 := .close 6 0xa031a38553a8a385a3414310
private theorem box17503_10_gram629_checked : box17503_10_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram628_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram629_run (by decide +kernel)

private def box17503_10_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram628_right.bind (run row17503Orientation.signs 6 0x619442a0218053a882a591a4))).map Grid.toRows)
private def box17503_10_gram630_run0 : Option (Grid 11) := box17503_10_gram630_run0Rows.map Grid.ofRows
private theorem box17503_10_gram630_run0_eq : (box17503_10_gram628_right.bind (run row17503Orientation.signs 6 0x619442a0218053a882a591a4)) = box17503_10_gram630_run0 := by decide +kernel

private theorem box17503_10_gram630_run : box17503_10_gram628_right.bind (run row17503Orientation.signs 6 0x619442a0218053a882a591a4) = box17503_10_gram630_run0 :=
  box17503_10_gram630_run0_eq

private def box17503_10_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram630_run0 0 0 1 8 (28818570191337) false).map Grid.toRows)
private def box17503_10_gram630_left : Option (Grid 11) := box17503_10_gram630_leftRows.map Grid.ofRows
private theorem box17503_10_gram630_left_eq : splitChild? row17503Orientation.signs box17503_10_gram630_run0 0 0 1 8 (28818570191337) false = box17503_10_gram630_left := by decide +kernel

private def box17503_10_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram630_run0 0 0 1 8 (28818570191337) true).map Grid.toRows)
private def box17503_10_gram630_right : Option (Grid 11) := box17503_10_gram630_rightRows.map Grid.ofRows
private theorem box17503_10_gram630_right_eq : splitChild? row17503Orientation.signs box17503_10_gram630_run0 0 0 1 8 (28818570191337) true = box17503_10_gram630_right := by decide +kernel

private def box17503_10_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram630_left.bind (run row17503Orientation.signs 8 0x608286426042428140312180824084204310429682a56084a2536481a381438192814281408186718041873184312180612043103210))).map Grid.toRows)
private def box17503_10_gram631_run0 : Option (Grid 11) := box17503_10_gram631_run0Rows.map Grid.ofRows
private theorem box17503_10_gram631_run0_eq : (box17503_10_gram630_left.bind (run row17503Orientation.signs 8 0x608286426042428140312180824084204310429682a56084a2536481a381438192814281408186718041873184312180612043103210)) = box17503_10_gram631_run0 := by decide +kernel

private def box17503_10_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram631_run0.bind (run row17503Orientation.signs 8 0x608286426042428140312180824084204310429682a56084a2536481a3814381928142814081))).map Grid.toRows)
private def box17503_10_gram631_run8 : Option (Grid 11) := box17503_10_gram631_run8Rows.map Grid.ofRows
private theorem box17503_10_gram631_run8_eq : (box17503_10_gram631_run0.bind (run row17503Orientation.signs 8 0x608286426042428140312180824084204310429682a56084a2536481a3814381928142814081)) = box17503_10_gram631_run8 := by decide +kernel

private def box17503_10_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram631_run8.bind (run row17503Orientation.signs 8 0x608286426042428140312180824084204310429682a5))).map Grid.toRows)
private def box17503_10_gram631_run16 : Option (Grid 11) := box17503_10_gram631_run16Rows.map Grid.ofRows
private theorem box17503_10_gram631_run16_eq : (box17503_10_gram631_run8.bind (run row17503Orientation.signs 8 0x608286426042428140312180824084204310429682a5)) = box17503_10_gram631_run16 := by decide +kernel

private def box17503_10_gram631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram631_run16.bind (run row17503Orientation.signs 3 0x608286426042))).map Grid.toRows)
private def box17503_10_gram631_run24 : Option (Grid 11) := box17503_10_gram631_run24Rows.map Grid.ofRows
private theorem box17503_10_gram631_run24_eq : (box17503_10_gram631_run16.bind (run row17503Orientation.signs 3 0x608286426042)) = box17503_10_gram631_run24 := by decide +kernel

private theorem box17503_10_gram631_run : box17503_10_gram630_left.bind (run row17503Orientation.signs 27 0x608286426042428140312180824084204310429682a56084a2536481a381438192814281408186718041873184312180612043103210) = box17503_10_gram631_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x608286426042428140312180824084204310429682a56084a2536481a381438192814281408186718041873184312180612043103210 box17503_10_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x608286426042428140312180824084204310429682a56084a2536481a3814381928142814081 box17503_10_gram631_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x608286426042428140312180824084204310429682a5 box17503_10_gram631_run16_eq (box17503_10_gram631_run24_eq)))

def box17503_10_gram631 : Tree 11 := .close 27 0x608286426042428140312180824084204310429682a56084a2536481a381438192814281408186718041873184312180612043103210
private theorem box17503_10_gram631_checked : box17503_10_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram630_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram631_run (by decide +kernel)

private def box17503_10_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram630_right.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a882a5a25387a197814081803121803210))).map Grid.toRows)
private def box17503_10_gram632_run0 : Option (Grid 11) := box17503_10_gram632_run0Rows.map Grid.ofRows
private theorem box17503_10_gram632_run0_eq : (box17503_10_gram630_right.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a882a5a25387a197814081803121803210)) = box17503_10_gram632_run0 := by decide +kernel

private def box17503_10_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram632_run0.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a8))).map Grid.toRows)
private def box17503_10_gram632_run8 : Option (Grid 11) := box17503_10_gram632_run8Rows.map Grid.ofRows
private theorem box17503_10_gram632_run8_eq : (box17503_10_gram632_run0.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a8)) = box17503_10_gram632_run8 := by decide +kernel

private def box17503_10_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram632_run8.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081))).map Grid.toRows)
private def box17503_10_gram632_run16 : Option (Grid 11) := box17503_10_gram632_run16Rows.map Grid.ofRows
private theorem box17503_10_gram632_run16_eq : (box17503_10_gram632_run8.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081)) = box17503_10_gram632_run16 := by decide +kernel

private def box17503_10_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram632_run16.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a2))).map Grid.toRows)
private def box17503_10_gram632_run24 : Option (Grid 11) := box17503_10_gram632_run24Rows.map Grid.ofRows
private theorem box17503_10_gram632_run24_eq : (box17503_10_gram632_run16.bind (run row17503Orientation.signs 8 0x86216180218082406120429682a56194609491a2)) = box17503_10_gram632_run24 := by decide +kernel

private def box17503_10_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram632_run24.bind (run row17503Orientation.signs 2 0x86216180))).map Grid.toRows)
private def box17503_10_gram632_run32 : Option (Grid 11) := box17503_10_gram632_run32Rows.map Grid.ofRows
private theorem box17503_10_gram632_run32_eq : (box17503_10_gram632_run24.bind (run row17503Orientation.signs 2 0x86216180)) = box17503_10_gram632_run32 := by decide +kernel

private theorem box17503_10_gram632_run : box17503_10_gram630_right.bind (run row17503Orientation.signs 34 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a882a5a25387a197814081803121803210) = box17503_10_gram632_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a882a5a25387a197814081803121803210 box17503_10_gram632_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a8 box17503_10_gram632_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081 box17503_10_gram632_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x86216180218082406120429682a56194609491a2 box17503_10_gram632_run24_eq (box17503_10_gram632_run32_eq))))

def box17503_10_gram632 : Tree 11 := .close 34 0x86216180218082406120429682a56194609491a290628671a9806480608487a3a2539081408186719271a32184a02180321091a882a5a25387a197814081803121803210
private theorem box17503_10_gram632_checked : box17503_10_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram630_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram632_run (by decide +kernel)

def box17503_10_gram630 : Tree 11 := .split 6 0x619442a0218053a882a591a4 1 8 (28818570191337) box17503_10_gram631 box17503_10_gram632
private theorem box17503_10_gram630_checked : box17503_10_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram628_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram630_run box17503_10_gram630_left_eq box17503_10_gram630_right_eq box17503_10_gram631_checked box17503_10_gram632_checked

def box17503_10_gram628 : Tree 11 := .split 47 0x408184a053a8a38580734081a071a34184a0431053a8a38570a4807370814081a34184a0431053a8a38570a480734081a07184a053a8a38570a47081408184a0807353a8a38570a4408184a04081a34184a0408184a0a071a04140314310 8 10 (-173895602054987) box17503_10_gram629 box17503_10_gram630
private theorem box17503_10_gram628_checked : box17503_10_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram622_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram628_run box17503_10_gram628_left_eq box17503_10_gram628_right_eq box17503_10_gram629_checked box17503_10_gram630_checked

def box17503_10_gram622 : Tree 11 := .split 9 0xa98061204381728190817081904187312180 1 10 (173895602054986) box17503_10_gram623 box17503_10_gram628
private theorem box17503_10_gram622_checked : box17503_10_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram621_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram622_run box17503_10_gram622_left_eq box17503_10_gram622_right_eq box17503_10_gram623_checked box17503_10_gram628_checked

private def box17503_10_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram621_right.bind (run row17503Orientation.signs 8 0x908184a964a991a4a9809081904191a840818031))).map Grid.toRows)
private def box17503_10_gram633_run0 : Option (Grid 11) := box17503_10_gram633_run0Rows.map Grid.ofRows
private theorem box17503_10_gram633_run0_eq : (box17503_10_gram621_right.bind (run row17503Orientation.signs 8 0x908184a964a991a4a9809081904191a840818031)) = box17503_10_gram633_run0 := by decide +kernel

private def box17503_10_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram633_run0.bind (run row17503Orientation.signs 2 0x908184a9))).map Grid.toRows)
private def box17503_10_gram633_run8 : Option (Grid 11) := box17503_10_gram633_run8Rows.map Grid.ofRows
private theorem box17503_10_gram633_run8_eq : (box17503_10_gram633_run0.bind (run row17503Orientation.signs 2 0x908184a9)) = box17503_10_gram633_run8 := by decide +kernel

private theorem box17503_10_gram633_run : box17503_10_gram621_right.bind (run row17503Orientation.signs 10 0x908184a964a991a4a9809081904191a840818031) = box17503_10_gram633_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x908184a964a991a4a9809081904191a840818031 box17503_10_gram633_run0_eq (box17503_10_gram633_run8_eq)

private def box17503_10_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram633_run8 0 0 1 10 (173895602054986) false).map Grid.toRows)
private def box17503_10_gram633_left : Option (Grid 11) := box17503_10_gram633_leftRows.map Grid.ofRows
private theorem box17503_10_gram633_left_eq : splitChild? row17503Orientation.signs box17503_10_gram633_run8 0 0 1 10 (173895602054986) false = box17503_10_gram633_left := by decide +kernel

private def box17503_10_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram633_run8 0 0 1 10 (173895602054986) true).map Grid.toRows)
private def box17503_10_gram633_right : Option (Grid 11) := box17503_10_gram633_rightRows.map Grid.ofRows
private theorem box17503_10_gram633_right_eq : splitChild? row17503Orientation.signs box17503_10_gram633_run8 0 0 1 10 (173895602054986) true = box17503_10_gram633_right := by decide +kernel

private theorem box17503_10_gram634_run : box17503_10_gram633_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram633_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram633_left

private def box17503_10_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram633_left 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram634_left : Option (Grid 11) := box17503_10_gram634_leftRows.map Grid.ofRows
private theorem box17503_10_gram634_left_eq : splitChild? row17503Orientation.signs box17503_10_gram633_left 0 0 8 10 (-173895602054987) false = box17503_10_gram634_left := by decide +kernel

private def box17503_10_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram633_left 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram634_right : Option (Grid 11) := box17503_10_gram634_rightRows.map Grid.ofRows
private theorem box17503_10_gram634_right_eq : splitChild? row17503Orientation.signs box17503_10_gram633_left 0 0 8 10 (-173895602054987) true = box17503_10_gram634_right := by decide +kernel

private def box17503_10_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram634_left.bind (run row17503Orientation.signs 8 0x82a5a285a24121808240429692a142814081803142a0218084a964a981a991a8a09891a44081a980))).map Grid.toRows)
private def box17503_10_gram635_run0 : Option (Grid 11) := box17503_10_gram635_run0Rows.map Grid.ofRows
private theorem box17503_10_gram635_run0_eq : (box17503_10_gram634_left.bind (run row17503Orientation.signs 8 0x82a5a285a24121808240429692a142814081803142a0218084a964a981a991a8a09891a44081a980)) = box17503_10_gram635_run0 := by decide +kernel

private def box17503_10_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram635_run0.bind (run row17503Orientation.signs 8 0x82a5a285a24121808240429692a142814081803142a02180))).map Grid.toRows)
private def box17503_10_gram635_run8 : Option (Grid 11) := box17503_10_gram635_run8Rows.map Grid.ofRows
private theorem box17503_10_gram635_run8_eq : (box17503_10_gram635_run0.bind (run row17503Orientation.signs 8 0x82a5a285a24121808240429692a142814081803142a02180)) = box17503_10_gram635_run8 := by decide +kernel

private def box17503_10_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram635_run8.bind (run row17503Orientation.signs 4 0x82a5a285a2412180))).map Grid.toRows)
private def box17503_10_gram635_run16 : Option (Grid 11) := box17503_10_gram635_run16Rows.map Grid.ofRows
private theorem box17503_10_gram635_run16_eq : (box17503_10_gram635_run8.bind (run row17503Orientation.signs 4 0x82a5a285a2412180)) = box17503_10_gram635_run16 := by decide +kernel

private theorem box17503_10_gram635_run : box17503_10_gram634_left.bind (run row17503Orientation.signs 20 0x82a5a285a24121808240429692a142814081803142a0218084a964a981a991a8a09891a44081a980) = box17503_10_gram635_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a5a285a24121808240429692a142814081803142a0218084a964a981a991a8a09891a44081a980 box17503_10_gram635_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a5a285a24121808240429692a142814081803142a02180 box17503_10_gram635_run8_eq (box17503_10_gram635_run16_eq))

def box17503_10_gram635 : Tree 11 := .close 20 0x82a5a285a24121808240429692a142814081803142a0218084a964a981a991a8a09891a44081a980
private theorem box17503_10_gram635_checked : box17503_10_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram634_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram635_run (by decide +kernel)

private def box17503_10_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram634_right.bind (run row17503Orientation.signs 3 0x64a982a5a980))).map Grid.toRows)
private def box17503_10_gram636_run0 : Option (Grid 11) := box17503_10_gram636_run0Rows.map Grid.ofRows
private theorem box17503_10_gram636_run0_eq : (box17503_10_gram634_right.bind (run row17503Orientation.signs 3 0x64a982a5a980)) = box17503_10_gram636_run0 := by decide +kernel

private theorem box17503_10_gram636_run : box17503_10_gram634_right.bind (run row17503Orientation.signs 3 0x64a982a5a980) = box17503_10_gram636_run0 :=
  box17503_10_gram636_run0_eq

private def box17503_10_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram636_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram636_left : Option (Grid 11) := box17503_10_gram636_leftRows.map Grid.ofRows
private theorem box17503_10_gram636_left_eq : splitChild? row17503Orientation.signs box17503_10_gram636_run0 0 0 1 8 (77426478609897) false = box17503_10_gram636_left := by decide +kernel

private def box17503_10_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram636_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram636_right : Option (Grid 11) := box17503_10_gram636_rightRows.map Grid.ofRows
private theorem box17503_10_gram636_right_eq : splitChild? row17503Orientation.signs box17503_10_gram636_run0 0 0 1 8 (77426478609897) true = box17503_10_gram636_right := by decide +kernel

private def box17503_10_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram636_left.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a98042802180421084a19081408180312180))).map Grid.toRows)
private def box17503_10_gram637_run0 : Option (Grid 11) := box17503_10_gram637_run0Rows.map Grid.ofRows
private theorem box17503_10_gram637_run0_eq : (box17503_10_gram636_left.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a98042802180421084a19081408180312180)) = box17503_10_gram637_run0 := by decide +kernel

private def box17503_10_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram637_run0.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a980))).map Grid.toRows)
private def box17503_10_gram637_run8 : Option (Grid 11) := box17503_10_gram637_run8Rows.map Grid.ofRows
private theorem box17503_10_gram637_run8_eq : (box17503_10_gram637_run0.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a980)) = box17503_10_gram637_run8 := by decide +kernel

private def box17503_10_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram637_run8.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a14280))).map Grid.toRows)
private def box17503_10_gram637_run16 : Option (Grid 11) := box17503_10_gram637_run16Rows.map Grid.ofRows
private theorem box17503_10_gram637_run16_eq : (box17503_10_gram637_run8.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a14280)) = box17503_10_gram637_run16 := by decide +kernel

private def box17503_10_gram637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram637_run16.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5))).map Grid.toRows)
private def box17503_10_gram637_run24 : Option (Grid 11) := box17503_10_gram637_run24Rows.map Grid.ofRows
private theorem box17503_10_gram637_run24_eq : (box17503_10_gram637_run16.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5)) = box17503_10_gram637_run24 := by decide +kernel

private def box17503_10_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram637_run24.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2))).map Grid.toRows)
private def box17503_10_gram637_run32 : Option (Grid 11) := box17503_10_gram637_run32Rows.map Grid.ofRows
private theorem box17503_10_gram637_run32_eq : (box17503_10_gram637_run24.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2)) = box17503_10_gram637_run32 := by decide +kernel

private def box17503_10_gram637_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram637_run32.bind (run row17503Orientation.signs 8 0x10838162806282919281608186718271726187212180))).map Grid.toRows)
private def box17503_10_gram637_run40 : Option (Grid 11) := box17503_10_gram637_run40Rows.map Grid.ofRows
private theorem box17503_10_gram637_run40_eq : (box17503_10_gram637_run32.bind (run row17503Orientation.signs 8 0x10838162806282919281608186718271726187212180)) = box17503_10_gram637_run40 := by decide +kernel

private def box17503_10_gram637_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram637_run40.bind (run row17503Orientation.signs 3 0x108381628062))).map Grid.toRows)
private def box17503_10_gram637_run48 : Option (Grid 11) := box17503_10_gram637_run48Rows.map Grid.ofRows
private theorem box17503_10_gram637_run48_eq : (box17503_10_gram637_run40.bind (run row17503Orientation.signs 3 0x108381628062)) = box17503_10_gram637_run48 := by decide +kernel

private theorem box17503_10_gram637_run : box17503_10_gram636_left.bind (run row17503Orientation.signs 51 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a98042802180421084a19081408180312180) = box17503_10_gram637_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a98042802180421084a19081408180312180 box17503_10_gram637_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a980 box17503_10_gram637_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a14280 box17503_10_gram637_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5 box17503_10_gram637_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2 box17503_10_gram637_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x10838162806282919281608186718271726187212180 box17503_10_gram637_run40_eq (box17503_10_gram637_run48_eq))))))

def box17503_10_gram637 : Tree 11 := .close 51 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a2869292818271726121806420729682a5a28591a46194825454a291a292a142802180612064a982a5a28582544081a98042802180421084a19081408180312180
private theorem box17503_10_gram637_checked : box17503_10_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram636_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram637_run (by decide +kernel)

private def box17503_10_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram636_right.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8a098718387a184a1a081908140818031))).map Grid.toRows)
private def box17503_10_gram638_run0 : Option (Grid 11) := box17503_10_gram638_run0Rows.map Grid.ofRows
private theorem box17503_10_gram638_run0_eq : (box17503_10_gram636_right.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8a098718387a184a1a081908140818031)) = box17503_10_gram638_run0 := by decide +kernel

private def box17503_10_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram638_run0.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8))).map Grid.toRows)
private def box17503_10_gram638_run8 : Option (Grid 11) := box17503_10_gram638_run8Rows.map Grid.ofRows
private theorem box17503_10_gram638_run8_eq : (box17503_10_gram638_run0.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8)) = box17503_10_gram638_run8 := by decide +kernel

private def box17503_10_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram638_run8.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a9))).map Grid.toRows)
private def box17503_10_gram638_run16 : Option (Grid 11) := box17503_10_gram638_run16Rows.map Grid.ofRows
private theorem box17503_10_gram638_run16_eq : (box17503_10_gram638_run8.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a9)) = box17503_10_gram638_run16 := by decide +kernel

private def box17503_10_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram638_run16.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285))).map Grid.toRows)
private def box17503_10_gram638_run24 : Option (Grid 11) := box17503_10_gram638_run24Rows.map Grid.ofRows
private theorem box17503_10_gram638_run24_eq : (box17503_10_gram638_run16.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285)) = box17503_10_gram638_run24 := by decide +kernel

private def box17503_10_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram638_run24.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a461946084))).map Grid.toRows)
private def box17503_10_gram638_run32 : Option (Grid 11) := box17503_10_gram638_run32Rows.map Grid.ofRows
private theorem box17503_10_gram638_run32_eq : (box17503_10_gram638_run24.bind (run row17503Orientation.signs 8 0x8291928182618621218082408420612021a9429682a5a28591a461946084)) = box17503_10_gram638_run32 := by decide +kernel

private def box17503_10_gram638_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram638_run32.bind (run row17503Orientation.signs 7 0x8291928182618621218082408420))).map Grid.toRows)
private def box17503_10_gram638_run40 : Option (Grid 11) := box17503_10_gram638_run40Rows.map Grid.ofRows
private theorem box17503_10_gram638_run40_eq : (box17503_10_gram638_run32.bind (run row17503Orientation.signs 7 0x8291928182618621218082408420)) = box17503_10_gram638_run40 := by decide +kernel

private theorem box17503_10_gram638_run : box17503_10_gram636_right.bind (run row17503Orientation.signs 47 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8a098718387a184a1a081908140818031) = box17503_10_gram638_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8a098718387a184a1a081908140818031 box17503_10_gram638_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8 box17503_10_gram638_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a9 box17503_10_gram638_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285 box17503_10_gram638_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x8291928182618621218082408420612021a9429682a5a28591a461946084 box17503_10_gram638_run32_eq (box17503_10_gram638_run40_eq)))))

def box17503_10_gram638 : Tree 11 := .close 47 0x8291928182618621218082408420612021a9429682a5a28591a46194608486718271726164802180729682a5a285619492a14081867182316120321064a96194428142a08490a980218091a890a8a098718387a184a1a081908140818031
private theorem box17503_10_gram638_checked : box17503_10_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram636_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram638_run (by decide +kernel)

def box17503_10_gram636 : Tree 11 := .split 3 0x64a982a5a980 1 8 (77426478609897) box17503_10_gram637 box17503_10_gram638
private theorem box17503_10_gram636_checked : box17503_10_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram634_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram636_run box17503_10_gram636_left_eq box17503_10_gram636_right_eq box17503_10_gram637_checked box17503_10_gram638_checked

def box17503_10_gram634 : Tree 11 := .split 0 0x0 8 10 (-173895602054987) box17503_10_gram635 box17503_10_gram636
private theorem box17503_10_gram634_checked : box17503_10_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram633_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram634_run box17503_10_gram634_left_eq box17503_10_gram634_right_eq box17503_10_gram635_checked box17503_10_gram636_checked

private def box17503_10_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram633_right.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a9806480612053a891a87183867387a184a1a041a310))).map Grid.toRows)
private def box17503_10_gram639_run0 : Option (Grid 11) := box17503_10_gram639_run0Rows.map Grid.ofRows
private theorem box17503_10_gram639_run0_eq : (box17503_10_gram633_right.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a9806480612053a891a87183867387a184a1a041a310)) = box17503_10_gram639_run0 := by decide +kernel

private def box17503_10_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram639_run0.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a98064806120))).map Grid.toRows)
private def box17503_10_gram639_run8 : Option (Grid 11) := box17503_10_gram639_run8Rows.map Grid.ofRows
private theorem box17503_10_gram639_run8_eq : (box17503_10_gram639_run0.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a98064806120)) = box17503_10_gram639_run8 := by decide +kernel

private def box17503_10_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram639_run8.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671))).map Grid.toRows)
private def box17503_10_gram639_run16 : Option (Grid 11) := box17503_10_gram639_run16Rows.map Grid.ofRows
private theorem box17503_10_gram639_run16_eq : (box17503_10_gram639_run8.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671)) = box17503_10_gram639_run16 := by decide +kernel

private def box17503_10_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram639_run16.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194))).map Grid.toRows)
private def box17503_10_gram639_run24 : Option (Grid 11) := box17503_10_gram639_run24Rows.map Grid.ofRows
private theorem box17503_10_gram639_run24_eq : (box17503_10_gram639_run16.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194)) = box17503_10_gram639_run24 := by decide +kernel

private def box17503_10_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram639_run24.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5))).map Grid.toRows)
private def box17503_10_gram639_run32 : Option (Grid 11) := box17503_10_gram639_run32Rows.map Grid.ofRows
private theorem box17503_10_gram639_run32_eq : (box17503_10_gram639_run24.bind (run row17503Orientation.signs 8 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5)) = box17503_10_gram639_run32 := by decide +kernel

private def box17503_10_gram639_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram639_run32.bind (run row17503Orientation.signs 7 0xa14221808240429682a5a28542a1))).map Grid.toRows)
private def box17503_10_gram639_run40 : Option (Grid 11) := box17503_10_gram639_run40Rows.map Grid.ofRows
private theorem box17503_10_gram639_run40_eq : (box17503_10_gram639_run32.bind (run row17503Orientation.signs 7 0xa14221808240429682a5a28542a1)) = box17503_10_gram639_run40 := by decide +kernel

private theorem box17503_10_gram639_run : box17503_10_gram633_right.bind (run row17503Orientation.signs 47 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a9806480612053a891a87183867387a184a1a041a310) = box17503_10_gram639_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a9806480612053a891a87183867387a184a1a041a310 box17503_10_gram639_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a98064806120 box17503_10_gram639_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671 box17503_10_gram639_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194 box17503_10_gram639_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5 box17503_10_gram639_run32_eq (box17503_10_gram639_run40_eq)))))

def box17503_10_gram639 : Tree 11 := .close 47 0xa14221808240429682a5a28542a14081927142a0648021808240429682a5a28586719271824084a9429691a46194927142a0a98064809781908140818671a031a385a28591a46194a9806480612053a891a87183867387a184a1a041a310
private theorem box17503_10_gram639_checked : box17503_10_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram633_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram639_run (by decide +kernel)

def box17503_10_gram633 : Tree 11 := .split 10 0x908184a964a991a4a9809081904191a840818031 1 10 (173895602054986) box17503_10_gram634 box17503_10_gram639
private theorem box17503_10_gram633_checked : box17503_10_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram621_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram633_run box17503_10_gram633_left_eq box17503_10_gram633_right_eq box17503_10_gram634_checked box17503_10_gram639_checked

def box17503_10_gram621 : Tree 11 := .split 9 0x82a5a28591a482a5a285408184a582a5a985 1 8 (53122524400617) box17503_10_gram622 box17503_10_gram633
theorem box17503_10_gram621_checked : box17503_10_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram620_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram621_run box17503_10_gram621_left_eq box17503_10_gram621_right_eq box17503_10_gram622_checked box17503_10_gram633_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
