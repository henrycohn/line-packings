module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram770_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_8_gram771_run0 : Option (Grid 11) := box17503_8_gram771_run0Rows.map Grid.ofRows
private theorem box17503_8_gram771_run0_eq : (box17503_8_gram770_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_8_gram771_run0 := by decide +kernel

private theorem box17503_8_gram771_run : box17503_8_gram770_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_8_gram771_run0 :=
  box17503_8_gram771_run0_eq

private def box17503_8_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram771_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram771_left : Option (Grid 11) := box17503_8_gram771_leftRows.map Grid.ofRows
private theorem box17503_8_gram771_left_eq : splitChild? row17503Orientation.signs box17503_8_gram771_run0 0 0 1 8 (173611780115567) false = box17503_8_gram771_left := by decide +kernel

private def box17503_8_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram771_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram771_right : Option (Grid 11) := box17503_8_gram771_rightRows.map Grid.ofRows
private theorem box17503_8_gram771_right_eq : splitChild? row17503Orientation.signs box17503_8_gram771_run0 0 0 1 8 (173611780115567) true = box17503_8_gram771_right := by decide +kernel

private def box17503_8_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram771_left.bind (run row17503Orientation.signs 8 0x75a853a8718387a1a3819381a08190818031))).map Grid.toRows)
private def box17503_8_gram772_run0 : Option (Grid 11) := box17503_8_gram772_run0Rows.map Grid.ofRows
private theorem box17503_8_gram772_run0_eq : (box17503_8_gram771_left.bind (run row17503Orientation.signs 8 0x75a853a8718387a1a3819381a08190818031)) = box17503_8_gram772_run0 := by decide +kernel

private def box17503_8_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram772_run0.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_8_gram772_run8 : Option (Grid 11) := box17503_8_gram772_run8Rows.map Grid.ofRows
private theorem box17503_8_gram772_run8_eq : (box17503_8_gram772_run0.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_8_gram772_run8 := by decide +kernel

private theorem box17503_8_gram772_run : box17503_8_gram771_left.bind (run row17503Orientation.signs 9 0x75a853a8718387a1a3819381a08190818031) = box17503_8_gram772_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a853a8718387a1a3819381a08190818031 box17503_8_gram772_run0_eq (box17503_8_gram772_run8_eq)

private def box17503_8_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram772_run8 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram772_left : Option (Grid 11) := box17503_8_gram772_leftRows.map Grid.ofRows
private theorem box17503_8_gram772_left_eq : splitChild? row17503Orientation.signs box17503_8_gram772_run8 0 0 1 10 (134972278045933) false = box17503_8_gram772_left := by decide +kernel

private def box17503_8_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram772_run8 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram772_right : Option (Grid 11) := box17503_8_gram772_rightRows.map Grid.ofRows
private theorem box17503_8_gram772_right_eq : splitChild? row17503Orientation.signs box17503_8_gram772_run8 0 0 1 10 (134972278045933) true = box17503_8_gram772_right := by decide +kernel

private def box17503_8_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram772_left.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8519895a397a184a170a140a1a371a941))).map Grid.toRows)
private def box17503_8_gram773_run0 : Option (Grid 11) := box17503_8_gram773_run0Rows.map Grid.ofRows
private theorem box17503_8_gram773_run0_eq : (box17503_8_gram772_left.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8519895a397a184a170a140a1a371a941)) = box17503_8_gram773_run0 := by decide +kernel

private def box17503_8_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram773_run0.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8))).map Grid.toRows)
private def box17503_8_gram773_run8 : Option (Grid 11) := box17503_8_gram773_run8Rows.map Grid.ofRows
private theorem box17503_8_gram773_run8_eq : (box17503_8_gram773_run0.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8)) = box17503_8_gram773_run8 := by decide +kernel

private def box17503_8_gram773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram773_run8.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a18671657150314031))).map Grid.toRows)
private def box17503_8_gram773_run16 : Option (Grid 11) := box17503_8_gram773_run16Rows.map Grid.ofRows
private theorem box17503_8_gram773_run16_eq : (box17503_8_gram773_run8.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a18671657150314031)) = box17503_8_gram773_run16 := by decide +kernel

private def box17503_8_gram773_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram773_run16.bind (run row17503Orientation.signs 8 0x409690766084706360526571869061206310509890766194605265716480612061946052657164806120))).map Grid.toRows)
private def box17503_8_gram773_run24 : Option (Grid 11) := box17503_8_gram773_run24Rows.map Grid.ofRows
private theorem box17503_8_gram773_run24_eq : (box17503_8_gram773_run16.bind (run row17503Orientation.signs 8 0x409690766084706360526571869061206310509890766194605265716480612061946052657164806120)) = box17503_8_gram773_run24 := by decide +kernel

private def box17503_8_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram773_run24.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052))).map Grid.toRows)
private def box17503_8_gram773_run32 : Option (Grid 11) := box17503_8_gram773_run32Rows.map Grid.ofRows
private theorem box17503_8_gram773_run32_eq : (box17503_8_gram773_run24.bind (run row17503Orientation.signs 8 0x4096907660847063605265718690612063105098907661946052)) = box17503_8_gram773_run32 := by decide +kernel

private def box17503_8_gram773_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram773_run32.bind (run row17503Orientation.signs 5 0x40969076608470636052))).map Grid.toRows)
private def box17503_8_gram773_run40 : Option (Grid 11) := box17503_8_gram773_run40Rows.map Grid.ofRows
private theorem box17503_8_gram773_run40_eq : (box17503_8_gram773_run32.bind (run row17503Orientation.signs 5 0x40969076608470636052)) = box17503_8_gram773_run40 := by decide +kernel

private theorem box17503_8_gram773_run : box17503_8_gram772_left.bind (run row17503Orientation.signs 45 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8519895a397a184a170a140a1a371a941) = box17503_8_gram773_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8519895a397a184a170a140a1a371a941 box17503_8_gram773_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8 box17503_8_gram773_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a18671657150314031 box17503_8_gram773_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x409690766084706360526571869061206310509890766194605265716480612061946052657164806120 box17503_8_gram773_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4096907660847063605265718690612063105098907661946052 box17503_8_gram773_run32_eq (box17503_8_gram773_run40_eq)))))

def box17503_8_gram773 : Tree 11 := .close 45 0x4096907660847063605265718690612063105098907661946052657164806120619460526571648061205084605275a154a186716571503140315198619475a1438164a961a995a853a8519895a397a184a170a140a1a371a941
private theorem box17503_8_gram773_checked : box17503_8_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram772_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram773_run (by decide +kernel)

private def box17503_8_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram772_right.bind (run row17503Orientation.signs 8 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a891a891a487a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram774_run0 : Option (Grid 11) := box17503_8_gram774_run0Rows.map Grid.ofRows
private theorem box17503_8_gram774_run0_eq : (box17503_8_gram772_right.bind (run row17503Orientation.signs 8 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a891a891a487a184a140a1a381a081a941)) = box17503_8_gram774_run0 := by decide +kernel

private def box17503_8_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram774_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a8))).map Grid.toRows)
private def box17503_8_gram774_run8 : Option (Grid 11) := box17503_8_gram774_run8Rows.map Grid.ofRows
private theorem box17503_8_gram774_run8_eq : (box17503_8_gram774_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a8)) = box17503_8_gram774_run8 := by decide +kernel

private def box17503_8_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram774_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605286716571503164a961a953a85198))).map Grid.toRows)
private def box17503_8_gram774_run16 : Option (Grid 11) := box17503_8_gram774_run16Rows.map Grid.ofRows
private theorem box17503_8_gram774_run16_eq : (box17503_8_gram774_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605286716571503164a961a953a85198)) = box17503_8_gram774_run16 := by decide +kernel

private def box17503_8_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram774_run16.bind (run row17503Orientation.signs 5 0x86308610631061946084))).map Grid.toRows)
private def box17503_8_gram774_run24 : Option (Grid 11) := box17503_8_gram774_run24Rows.map Grid.ofRows
private theorem box17503_8_gram774_run24_eq : (box17503_8_gram774_run16.bind (run row17503Orientation.signs 5 0x86308610631061946084)) = box17503_8_gram774_run24 := by decide +kernel

private theorem box17503_8_gram774_run : box17503_8_gram772_right.bind (run row17503Orientation.signs 29 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a891a891a487a184a140a1a381a081a941) = box17503_8_gram774_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a891a891a487a184a140a1a381a081a941 box17503_8_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a8 box17503_8_gram774_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x86308610631061946084605286716571503164a961a953a85198 box17503_8_gram774_run16_eq (box17503_8_gram774_run24_eq)))

def box17503_8_gram774 : Tree 11 := .close 29 0x86308610631061946084605286716571503164a961a953a85198619495a39381a941a31064a975a853a891a891a487a184a140a1a381a081a941
private theorem box17503_8_gram774_checked : box17503_8_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram772_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram774_run (by decide +kernel)

def box17503_8_gram772 : Tree 11 := .split 9 0x75a853a8718387a1a3819381a08190818031 1 10 (134972278045933) box17503_8_gram773 box17503_8_gram774
private theorem box17503_8_gram772_checked : box17503_8_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram771_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram772_run box17503_8_gram772_left_eq box17503_8_gram772_right_eq box17503_8_gram773_checked box17503_8_gram774_checked

private def box17503_8_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram771_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_8_gram775_run0 : Option (Grid 11) := box17503_8_gram775_run0Rows.map Grid.ofRows
private theorem box17503_8_gram775_run0_eq : (box17503_8_gram771_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_8_gram775_run0 := by decide +kernel

private theorem box17503_8_gram775_run : box17503_8_gram771_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_8_gram775_run0 :=
  box17503_8_gram775_run0_eq

def box17503_8_gram775 : Tree 11 := .close 2 0x41a88431
private theorem box17503_8_gram775_checked : box17503_8_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram771_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram775_run (by decide +kernel)

def box17503_8_gram771 : Tree 11 := .split 3 0x9031938191a8 1 8 (173611780115567) box17503_8_gram772 box17503_8_gram775
theorem box17503_8_gram771_checked : box17503_8_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram770_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram771_run box17503_8_gram771_left_eq box17503_8_gram771_right_eq box17503_8_gram772_checked box17503_8_gram775_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
