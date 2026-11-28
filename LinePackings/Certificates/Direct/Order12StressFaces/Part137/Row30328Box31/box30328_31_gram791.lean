module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram790_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_31_gram791_run0 : Option (Grid 12) := box30328_31_gram791_run0Rows.map Grid.ofRows
private theorem box30328_31_gram791_run0_eq : (box30328_31_gram790_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_31_gram791_run0 := by decide +kernel

private theorem box30328_31_gram791_run : box30328_31_gram790_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_31_gram791_run0 :=
  box30328_31_gram791_run0_eq

private def box30328_31_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram791_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram791_left : Option (Grid 12) := box30328_31_gram791_leftRows.map Grid.ofRows
private theorem box30328_31_gram791_left_eq : splitChild? row30328Orientation.signs box30328_31_gram791_run0 0 0 0 7 (97653386698533) false = box30328_31_gram791_left := by decide +kernel

private def box30328_31_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram791_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram791_right : Option (Grid 12) := box30328_31_gram791_rightRows.map Grid.ofRows
private theorem box30328_31_gram791_right_eq : splitChild? row30328Orientation.signs box30328_31_gram791_run0 0 0 0 7 (97653386698533) true = box30328_31_gram791_right := by decide +kernel

private theorem box30328_31_gram792_run : box30328_31_gram791_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram791_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram791_left

private def box30328_31_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram791_left 0 0 5 7 (-112572254711389) false).map Grid.toRows)
private def box30328_31_gram792_left : Option (Grid 12) := box30328_31_gram792_leftRows.map Grid.ofRows
private theorem box30328_31_gram792_left_eq : splitChild? row30328Orientation.signs box30328_31_gram791_left 0 0 5 7 (-112572254711389) false = box30328_31_gram792_left := by decide +kernel

private def box30328_31_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram791_left 0 0 5 7 (-112572254711389) true).map Grid.toRows)
private def box30328_31_gram792_right : Option (Grid 12) := box30328_31_gram792_rightRows.map Grid.ofRows
private theorem box30328_31_gram792_right_eq : splitChild? row30328Orientation.signs box30328_31_gram791_left 0 0 5 7 (-112572254711389) true = box30328_31_gram792_right := by decide +kernel

private def box30328_31_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram792_left.bind (run row30328Orientation.signs 11 0xa152b2a6a2b58073a6b765b7b3a7b2a672b5ba758765))).map Grid.toRows)
private def box30328_31_gram793_run0 : Option (Grid 12) := box30328_31_gram793_run0Rows.map Grid.ofRows
private theorem box30328_31_gram793_run0_eq : (box30328_31_gram792_left.bind (run row30328Orientation.signs 11 0xa152b2a6a2b58073a6b765b7b3a7b2a672b5ba758765)) = box30328_31_gram793_run0 := by decide +kernel

private theorem box30328_31_gram793_run : box30328_31_gram792_left.bind (run row30328Orientation.signs 11 0xa152b2a6a2b58073a6b765b7b3a7b2a672b5ba758765) = box30328_31_gram793_run0 :=
  box30328_31_gram793_run0_eq

private def box30328_31_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram793_run0 0 0 0 5 (176085216364166) false).map Grid.toRows)
private def box30328_31_gram793_left : Option (Grid 12) := box30328_31_gram793_leftRows.map Grid.ofRows
private theorem box30328_31_gram793_left_eq : splitChild? row30328Orientation.signs box30328_31_gram793_run0 0 0 0 5 (176085216364166) false = box30328_31_gram793_left := by decide +kernel

private def box30328_31_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram793_run0 0 0 0 5 (176085216364166) true).map Grid.toRows)
private def box30328_31_gram793_right : Option (Grid 12) := box30328_31_gram793_rightRows.map Grid.ofRows
private theorem box30328_31_gram793_right_eq : splitChild? row30328Orientation.signs box30328_31_gram793_run0 0 0 0 5 (176085216364166) true = box30328_31_gram793_right := by decide +kernel

private def box30328_31_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram793_left.bind (run row30328Orientation.signs 32 0x70b5b0757083805282a0a8708730a8b7a0b7b0a782b68675876580736572b0528052a05182a072a0b210a8b7a0b7b0a782b68675a17587656572b052b271a05171b0a12071207210a0b7b0a7b1a571a5a152b052a0512150))).map Grid.toRows)
private def box30328_31_gram794_run0 : Option (Grid 12) := box30328_31_gram794_run0Rows.map Grid.ofRows
private theorem box30328_31_gram794_run0_eq : (box30328_31_gram793_left.bind (run row30328Orientation.signs 32 0x70b5b0757083805282a0a8708730a8b7a0b7b0a782b68675876580736572b0528052a05182a072a0b210a8b7a0b7b0a782b68675a17587656572b052b271a05171b0a12071207210a0b7b0a7b1a571a5a152b052a0512150)) = box30328_31_gram794_run0 := by decide +kernel

private def box30328_31_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram794_run0.bind (run row30328Orientation.signs 12 0x70b5b0757083805282a0a8708730a8b7a0b7b0a782b68675))).map Grid.toRows)
private def box30328_31_gram794_run32 : Option (Grid 12) := box30328_31_gram794_run32Rows.map Grid.ofRows
private theorem box30328_31_gram794_run32_eq : (box30328_31_gram794_run0.bind (run row30328Orientation.signs 12 0x70b5b0757083805282a0a8708730a8b7a0b7b0a782b68675)) = box30328_31_gram794_run32 := by decide +kernel

private theorem box30328_31_gram794_run : box30328_31_gram793_left.bind (run row30328Orientation.signs 44 0x70b5b0757083805282a0a8708730a8b7a0b7b0a782b68675876580736572b0528052a05182a072a0b210a8b7a0b7b0a782b68675a17587656572b052b271a05171b0a12071207210a0b7b0a7b1a571a5a152b052a0512150) = box30328_31_gram794_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x70b5b0757083805282a0a8708730a8b7a0b7b0a782b68675876580736572b0528052a05182a072a0b210a8b7a0b7b0a782b68675a17587656572b052b271a05171b0a12071207210a0b7b0a7b1a571a5a152b052a0512150 box30328_31_gram794_run0_eq (box30328_31_gram794_run32_eq)

def box30328_31_gram794 : Tree 12 := .close 44 0x70b5b0757083805282a0a8708730a8b7a0b7b0a782b68675876580736572b0528052a05182a072a0b210a8b7a0b7b0a782b68675a17587656572b052b271a05171b0a12071207210a0b7b0a7b1a571a5a152b052a0512150
private theorem box30328_31_gram794_checked : box30328_31_gram794.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram793_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram794_run (by decide +kernel)

private def box30328_31_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram793_right.bind (run row30328Orientation.signs 32 0x63b8b275a17587656572a0726072b05271b072a0b310b2753172a072b071a05172a0a175a05171b03270a175b052b07171b08675b275a07272a0b052a051b275a1756372a072b071b051327071207210b1a571a5a1522150))).map Grid.toRows)
private def box30328_31_gram795_run0 : Option (Grid 12) := box30328_31_gram795_run0Rows.map Grid.ofRows
private theorem box30328_31_gram795_run0_eq : (box30328_31_gram793_right.bind (run row30328Orientation.signs 32 0x63b8b275a17587656572a0726072b05271b072a0b310b2753172a072b071a05172a0a175a05171b03270a175b052b07171b08675b275a07272a0b052a051b275a1756372a072b071b051327071207210b1a571a5a1522150)) = box30328_31_gram795_run0 := by decide +kernel

private def box30328_31_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram795_run0.bind (run row30328Orientation.signs 12 0x63b8b275a17587656572a0726072b05271b072a0b310b275))).map Grid.toRows)
private def box30328_31_gram795_run32 : Option (Grid 12) := box30328_31_gram795_run32Rows.map Grid.ofRows
private theorem box30328_31_gram795_run32_eq : (box30328_31_gram795_run0.bind (run row30328Orientation.signs 12 0x63b8b275a17587656572a0726072b05271b072a0b310b275)) = box30328_31_gram795_run32 := by decide +kernel

private theorem box30328_31_gram795_run : box30328_31_gram793_right.bind (run row30328Orientation.signs 44 0x63b8b275a17587656572a0726072b05271b072a0b310b2753172a072b071a05172a0a175a05171b03270a175b052b07171b08675b275a07272a0b052a051b275a1756372a072b071b051327071207210b1a571a5a1522150) = box30328_31_gram795_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x63b8b275a17587656572a0726072b05271b072a0b310b2753172a072b071a05172a0a175a05171b03270a175b052b07171b08675b275a07272a0b052a051b275a1756372a072b071b051327071207210b1a571a5a1522150 box30328_31_gram795_run0_eq (box30328_31_gram795_run32_eq)

private def box30328_31_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram795_run32 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram795_left : Option (Grid 12) := box30328_31_gram795_leftRows.map Grid.ofRows
private theorem box30328_31_gram795_left_eq : splitChild? row30328Orientation.signs box30328_31_gram795_run32 0 0 0 7 (86448839603442) false = box30328_31_gram795_left := by decide +kernel

private def box30328_31_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram795_run32 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram795_right : Option (Grid 12) := box30328_31_gram795_rightRows.map Grid.ofRows
private theorem box30328_31_gram795_right_eq : splitChild? row30328Orientation.signs box30328_31_gram795_run32 0 0 0 7 (86448839603442) true = box30328_31_gram795_right := by decide +kernel

private def box30328_31_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram795_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_31_gram796_run0 : Option (Grid 12) := box30328_31_gram796_run0Rows.map Grid.ofRows
private theorem box30328_31_gram796_run0_eq : (box30328_31_gram795_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_31_gram796_run0 := by decide +kernel

private theorem box30328_31_gram796_run : box30328_31_gram795_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_31_gram796_run0 :=
  box30328_31_gram796_run0_eq

def box30328_31_gram796 : Tree 12 := .close 3 0x217072507150
private theorem box30328_31_gram796_checked : box30328_31_gram796.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram795_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram796_run (by decide +kernel)

private def box30328_31_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram795_right.bind (run row30328Orientation.signs 32 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6a17587658673807365723172b0528052b071a05171b082a072a0b31063b8a8b782b6b376b275a17587658673807365723172b052b071a05171b072a063703270))).map Grid.toRows)
private def box30328_31_gram797_run0 : Option (Grid 12) := box30328_31_gram797_run0Rows.map Grid.ofRows
private theorem box30328_31_gram797_run0_eq : (box30328_31_gram795_right.bind (run row30328Orientation.signs 32 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6a17587658673807365723172b0528052b071a05171b082a072a0b31063b8a8b782b6b376b275a17587658673807365723172b052b071a05171b072a063703270)) = box30328_31_gram797_run0 := by decide +kernel

private def box30328_31_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram797_run0.bind (run row30328Orientation.signs 32 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6))).map Grid.toRows)
private def box30328_31_gram797_run32 : Option (Grid 12) := box30328_31_gram797_run32Rows.map Grid.ofRows
private theorem box30328_31_gram797_run32_eq : (box30328_31_gram797_run0.bind (run row30328Orientation.signs 32 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6)) = box30328_31_gram797_run32 := by decide +kernel

private def box30328_31_gram797_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram797_run32.bind (run row30328Orientation.signs 18 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675))).map Grid.toRows)
private def box30328_31_gram797_run64 : Option (Grid 12) := box30328_31_gram797_run64Rows.map Grid.ofRows
private theorem box30328_31_gram797_run64_eq : (box30328_31_gram797_run32.bind (run row30328Orientation.signs 18 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675)) = box30328_31_gram797_run64 := by decide +kernel

private theorem box30328_31_gram797_run : box30328_31_gram795_right.bind (run row30328Orientation.signs 82 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6a17587658673807365723172b0528052b071a05171b082a072a0b31063b8a8b782b6b376b275a17587658673807365723172b052b071a05171b072a063703270) = box30328_31_gram797_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6a17587658673807365723172b0528052b071a05171b082a072a0b31063b8a8b782b6b376b275a17587658673807365723172b052b071a05171b072a063703270 box30328_31_gram797_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6 box30328_31_gram797_run32_eq (box30328_31_gram797_run64_eq))

def box30328_31_gram797 : Tree 12 := .close 82 0x70867685876570838673807360738052605282a063708730652063b8a8b7658782b68675876580736073a0728052605282a072a087306520b31063b8a8b782b6a875867587658073607365723172a07260728052a05182a072a08730b31063b8a8b782b6a17587658673807365723172b0528052b071a05171b082a072a0b31063b8a8b782b6b376b275a17587658673807365723172b052b071a05171b072a063703270
private theorem box30328_31_gram797_checked : box30328_31_gram797.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram795_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram797_run (by decide +kernel)

def box30328_31_gram795 : Tree 12 := .split 44 0x63b8b275a17587656572a0726072b05271b072a0b310b2753172a072b071a05172a0a175a05171b03270a175b052b07171b08675b275a07272a0b052a051b275a1756372a072b071b051327071207210b1a571a5a1522150 0 7 (86448839603442) box30328_31_gram796 box30328_31_gram797
private theorem box30328_31_gram795_checked : box30328_31_gram795.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram793_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram795_run box30328_31_gram795_left_eq box30328_31_gram795_right_eq box30328_31_gram796_checked box30328_31_gram797_checked

def box30328_31_gram793 : Tree 12 := .split 11 0xa152b2a6a2b58073a6b765b7b3a7b2a672b5ba758765 0 5 (176085216364166) box30328_31_gram794 box30328_31_gram795
private theorem box30328_31_gram793_checked : box30328_31_gram793.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram792_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram793_run box30328_31_gram793_left_eq box30328_31_gram793_right_eq box30328_31_gram794_checked box30328_31_gram795_checked

private def box30328_31_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram792_right.bind (run row30328Orientation.signs 18 0x7680873080b6b0a6a076a6b586758765b0658073b0526052a051657065b765a7ba758765))).map Grid.toRows)
private def box30328_31_gram798_run0 : Option (Grid 12) := box30328_31_gram798_run0Rows.map Grid.ofRows
private theorem box30328_31_gram798_run0_eq : (box30328_31_gram792_right.bind (run row30328Orientation.signs 18 0x7680873080b6b0a6a076a6b586758765b0658073b0526052a051657065b765a7ba758765)) = box30328_31_gram798_run0 := by decide +kernel

private theorem box30328_31_gram798_run : box30328_31_gram792_right.bind (run row30328Orientation.signs 18 0x7680873080b6b0a6a076a6b586758765b0658073b0526052a051657065b765a7ba758765) = box30328_31_gram798_run0 :=
  box30328_31_gram798_run0_eq

def box30328_31_gram798 : Tree 12 := .close 18 0x7680873080b6b0a6a076a6b586758765b0658073b0526052a051657065b765a7ba758765
private theorem box30328_31_gram798_checked : box30328_31_gram798.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram792_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram798_run (by decide +kernel)

def box30328_31_gram792 : Tree 12 := .split 0 0x0 5 7 (-112572254711389) box30328_31_gram793 box30328_31_gram798
private theorem box30328_31_gram792_checked : box30328_31_gram792.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram791_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram792_run box30328_31_gram792_left_eq box30328_31_gram792_right_eq box30328_31_gram793_checked box30328_31_gram798_checked

private def box30328_31_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram791_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_31_gram799_run0 : Option (Grid 12) := box30328_31_gram799_run0Rows.map Grid.ofRows
private theorem box30328_31_gram799_run0_eq : (box30328_31_gram791_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_31_gram799_run0 := by decide +kernel

private theorem box30328_31_gram799_run : box30328_31_gram791_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_31_gram799_run0 :=
  box30328_31_gram799_run0_eq

private def box30328_31_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram799_run0 0 0 5 7 (-112572254711389) false).map Grid.toRows)
private def box30328_31_gram799_left : Option (Grid 12) := box30328_31_gram799_leftRows.map Grid.ofRows
private theorem box30328_31_gram799_left_eq : splitChild? row30328Orientation.signs box30328_31_gram799_run0 0 0 5 7 (-112572254711389) false = box30328_31_gram799_left := by decide +kernel

private def box30328_31_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram799_run0 0 0 5 7 (-112572254711389) true).map Grid.toRows)
private def box30328_31_gram799_right : Option (Grid 12) := box30328_31_gram799_rightRows.map Grid.ofRows
private theorem box30328_31_gram799_right_eq : splitChild? row30328Orientation.signs box30328_31_gram799_run0 0 0 5 7 (-112572254711389) true = box30328_31_gram799_right := by decide +kernel

private def box30328_31_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram799_left.bind (run row30328Orientation.signs 32 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805263b882b6b376867382a063b8b376807363a2a0526370a8b782b6a2b5a87586758765637260523270a8b765b7b3a7b2a672a672b5ba758765))).map Grid.toRows)
private def box30328_31_gram800_run0 : Option (Grid 12) := box30328_31_gram800_run0Rows.map Grid.ofRows
private theorem box30328_31_gram800_run0_eq : (box30328_31_gram799_left.bind (run row30328Orientation.signs 32 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805263b882b6b376867382a063b8b376807363a2a0526370a8b782b6a2b5a87586758765637260523270a8b765b7b3a7b2a672a672b5ba758765)) = box30328_31_gram800_run0 := by decide +kernel

private def box30328_31_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram800_run0.bind (run row30328Orientation.signs 32 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b8))).map Grid.toRows)
private def box30328_31_gram800_run32 : Option (Grid 12) := box30328_31_gram800_run32Rows.map Grid.ofRows
private theorem box30328_31_gram800_run32_eq : (box30328_31_gram800_run0.bind (run row30328Orientation.signs 32 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b8)) = box30328_31_gram800_run32 := by decide +kernel

private def box30328_31_gram800_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram800_run32.bind (run row30328Orientation.signs 13 0x8073805282a08760a8b782b686758765807360738052605282a0))).map Grid.toRows)
private def box30328_31_gram800_run64 : Option (Grid 12) := box30328_31_gram800_run64Rows.map Grid.ofRows
private theorem box30328_31_gram800_run64_eq : (box30328_31_gram800_run32.bind (run row30328Orientation.signs 13 0x8073805282a08760a8b782b686758765807360738052605282a0)) = box30328_31_gram800_run64 := by decide +kernel

private theorem box30328_31_gram800_run : box30328_31_gram799_left.bind (run row30328Orientation.signs 77 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805263b882b6b376867382a063b8b376807363a2a0526370a8b782b6a2b5a87586758765637260523270a8b765b7b3a7b2a672a672b5ba758765) = box30328_31_gram800_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805263b882b6b376867382a063b8b376807363a2a0526370a8b782b6a2b5a87586758765637260523270a8b765b7b3a7b2a672a672b5ba758765 box30328_31_gram800_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b8 box30328_31_gram800_run32_eq (box30328_31_gram800_run64_eq))

def box30328_31_gram800 : Tree 12 := .close 77 0x8073805282a08760a8b782b686758765807360738052605282a08730652063b8a8b7658782b6b376867587656073805260528730652063b882b6b37686756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805263b882b6b376867382a063b8b376807363a2a0526370a8b782b6a2b5a87586758765637260523270a8b765b7b3a7b2a672a672b5ba758765
private theorem box30328_31_gram800_checked : box30328_31_gram800.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram799_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram800_run (by decide +kernel)

private def box30328_31_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram799_right.bind (run row30328Orientation.signs 16 0x80767685867580738760873080b686758073b052605265b765a7b2a6ba758765))).map Grid.toRows)
private def box30328_31_gram801_run0 : Option (Grid 12) := box30328_31_gram801_run0Rows.map Grid.ofRows
private theorem box30328_31_gram801_run0_eq : (box30328_31_gram799_right.bind (run row30328Orientation.signs 16 0x80767685867580738760873080b686758073b052605265b765a7b2a6ba758765)) = box30328_31_gram801_run0 := by decide +kernel

private theorem box30328_31_gram801_run : box30328_31_gram799_right.bind (run row30328Orientation.signs 16 0x80767685867580738760873080b686758073b052605265b765a7b2a6ba758765) = box30328_31_gram801_run0 :=
  box30328_31_gram801_run0_eq

def box30328_31_gram801 : Tree 12 := .close 16 0x80767685867580738760873080b686758073b052605265b765a7b2a6ba758765
private theorem box30328_31_gram801_checked : box30328_31_gram801.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram799_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram801_run (by decide +kernel)

def box30328_31_gram799 : Tree 12 := .split 1 0xa073 5 7 (-112572254711389) box30328_31_gram800 box30328_31_gram801
private theorem box30328_31_gram799_checked : box30328_31_gram799.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram791_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram799_run box30328_31_gram799_left_eq box30328_31_gram799_right_eq box30328_31_gram800_checked box30328_31_gram801_checked

def box30328_31_gram791 : Tree 12 := .split 2 0x60522150 0 7 (97653386698533) box30328_31_gram792 box30328_31_gram799
theorem box30328_31_gram791_checked : box30328_31_gram791.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram790_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram791_run box30328_31_gram791_left_eq box30328_31_gram791_right_eq box30328_31_gram792_checked box30328_31_gram799_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
