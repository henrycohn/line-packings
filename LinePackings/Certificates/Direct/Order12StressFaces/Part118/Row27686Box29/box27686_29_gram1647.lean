module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1646_left.bind (run row27686Orientation.signs 3 0x321021303271))).map Grid.toRows)
private def box27686_29_gram1647_run0 : Option (Grid 12) := box27686_29_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1647_run0_eq : (box27686_29_gram1646_left.bind (run row27686Orientation.signs 3 0x321021303271)) = box27686_29_gram1647_run0 := by decide +kernel

private theorem box27686_29_gram1647_run : box27686_29_gram1646_left.bind (run row27686Orientation.signs 3 0x321021303271) = box27686_29_gram1647_run0 :=
  box27686_29_gram1647_run0_eq

private def box27686_29_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1647_run0 0 0 3 7 (91862013179071) false).map Grid.toRows)
private def box27686_29_gram1647_left : Option (Grid 12) := box27686_29_gram1647_leftRows.map Grid.ofRows
private theorem box27686_29_gram1647_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1647_run0 0 0 3 7 (91862013179071) false = box27686_29_gram1647_left := by decide +kernel

private def box27686_29_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1647_run0 0 0 3 7 (91862013179071) true).map Grid.toRows)
private def box27686_29_gram1647_right : Option (Grid 12) := box27686_29_gram1647_rightRows.map Grid.ofRows
private theorem box27686_29_gram1647_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1647_run0 0 0 3 7 (91862013179071) true = box27686_29_gram1647_right := by decide +kernel

private theorem box27686_29_gram1648_run : box27686_29_gram1647_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1647_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1647_left

private def box27686_29_gram1648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1647_left 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram1648_left : Option (Grid 12) := box27686_29_gram1648_leftRows.map Grid.ofRows
private theorem box27686_29_gram1648_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1647_left 0 0 1 10 (96827986068339) false = box27686_29_gram1648_left := by decide +kernel

private def box27686_29_gram1648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1647_left 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram1648_right : Option (Grid 12) := box27686_29_gram1648_rightRows.map Grid.ofRows
private theorem box27686_29_gram1648_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1647_left 0 0 1 10 (96827986068339) true = box27686_29_gram1648_right := by decide +kernel

private theorem box27686_29_gram1649_run : box27686_29_gram1648_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1648_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1648_left

private def box27686_29_gram1649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1648_left 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1649_left : Option (Grid 12) := box27686_29_gram1649_leftRows.map Grid.ofRows
private theorem box27686_29_gram1649_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1648_left 0 0 1 7 (-95511602917857) false = box27686_29_gram1649_left := by decide +kernel

private def box27686_29_gram1649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1648_left 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1649_right : Option (Grid 12) := box27686_29_gram1649_rightRows.map Grid.ofRows
private theorem box27686_29_gram1649_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1648_left 0 0 1 7 (-95511602917857) true = box27686_29_gram1649_right := by decide +kernel

private def box27686_29_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1649_left.bind (run row27686Orientation.signs 24 0xa32121303210a27121303210213032104031213032104351a051a941a2732173507375a154a1a471a371437132717031))).map Grid.toRows)
private def box27686_29_gram1650_run0 : Option (Grid 12) := box27686_29_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1650_run0_eq : (box27686_29_gram1649_left.bind (run row27686Orientation.signs 24 0xa32121303210a27121303210213032104031213032104351a051a941a2732173507375a154a1a471a371437132717031)) = box27686_29_gram1650_run0 := by decide +kernel

private theorem box27686_29_gram1650_run : box27686_29_gram1649_left.bind (run row27686Orientation.signs 24 0xa32121303210a27121303210213032104031213032104351a051a941a2732173507375a154a1a471a371437132717031) = box27686_29_gram1650_run0 :=
  box27686_29_gram1650_run0_eq

private def box27686_29_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1650_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1650_left : Option (Grid 12) := box27686_29_gram1650_leftRows.map Grid.ofRows
private theorem box27686_29_gram1650_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1650_run0 0 0 3 7 (80115272322727) false = box27686_29_gram1650_left := by decide +kernel

private def box27686_29_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1650_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1650_right : Option (Grid 12) := box27686_29_gram1650_rightRows.map Grid.ofRows
private theorem box27686_29_gram1650_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1650_run0 0 0 3 7 (80115272322727) true = box27686_29_gram1650_right := by decide +kernel

private def box27686_29_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1650_left.bind (run row27686Orientation.signs 11 0x9174978387a1872198308073873282a1827387a39173))).map Grid.toRows)
private def box27686_29_gram1651_run0 : Option (Grid 12) := box27686_29_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1651_run0_eq : (box27686_29_gram1650_left.bind (run row27686Orientation.signs 11 0x9174978387a1872198308073873282a1827387a39173)) = box27686_29_gram1651_run0 := by decide +kernel

private theorem box27686_29_gram1651_run : box27686_29_gram1650_left.bind (run row27686Orientation.signs 11 0x9174978387a1872198308073873282a1827387a39173) = box27686_29_gram1651_run0 :=
  box27686_29_gram1651_run0_eq

def box27686_29_gram1651 : Tree 12 := .close 11 0x9174978387a1872198308073873282a1827387a39173
private theorem box27686_29_gram1651_checked : box27686_29_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1650_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1651_run (by decide +kernel)

private def box27686_29_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1650_right.bind (run row27686Orientation.signs 24 0xa983a382a37282a1a281a2718271984187a084a0a94082302130321084a7849391732173a07380737132703232718731))).map Grid.toRows)
private def box27686_29_gram1652_run0 : Option (Grid 12) := box27686_29_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1652_run0_eq : (box27686_29_gram1650_right.bind (run row27686Orientation.signs 24 0xa983a382a37282a1a281a2718271984187a084a0a94082302130321084a7849391732173a07380737132703232718731)) = box27686_29_gram1652_run0 := by decide +kernel

private theorem box27686_29_gram1652_run : box27686_29_gram1650_right.bind (run row27686Orientation.signs 24 0xa983a382a37282a1a281a2718271984187a084a0a94082302130321084a7849391732173a07380737132703232718731) = box27686_29_gram1652_run0 :=
  box27686_29_gram1652_run0_eq

def box27686_29_gram1652 : Tree 12 := .close 24 0xa983a382a37282a1a281a2718271984187a084a0a94082302130321084a7849391732173a07380737132703232718731
private theorem box27686_29_gram1652_checked : box27686_29_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1650_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1652_run (by decide +kernel)

def box27686_29_gram1650 : Tree 12 := .split 24 0xa32121303210a27121303210213032104031213032104351a051a941a2732173507375a154a1a471a371437132717031 3 7 (80115272322727) box27686_29_gram1651 box27686_29_gram1652
private theorem box27686_29_gram1650_checked : box27686_29_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1649_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1650_run box27686_29_gram1650_left_eq box27686_29_gram1650_right_eq box27686_29_gram1651_checked box27686_29_gram1652_checked

private def box27686_29_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1649_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_29_gram1653_run0 : Option (Grid 12) := box27686_29_gram1653_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1653_run0_eq : (box27686_29_gram1649_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_29_gram1653_run0 := by decide +kernel

private theorem box27686_29_gram1653_run : box27686_29_gram1649_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_29_gram1653_run0 :=
  box27686_29_gram1653_run0_eq

private def box27686_29_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1653_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1653_left : Option (Grid 12) := box27686_29_gram1653_leftRows.map Grid.ofRows
private theorem box27686_29_gram1653_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1653_run0 0 0 3 7 (80115272322727) false = box27686_29_gram1653_left := by decide +kernel

private def box27686_29_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1653_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1653_right : Option (Grid 12) := box27686_29_gram1653_rightRows.map Grid.ofRows
private theorem box27686_29_gram1653_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1653_run0 0 0 3 7 (80115272322727) true = box27686_29_gram1653_right := by decide +kernel

private def box27686_29_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1653_left.bind (run row27686Orientation.signs 3 0x849343717031))).map Grid.toRows)
private def box27686_29_gram1654_run0 : Option (Grid 12) := box27686_29_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1654_run0_eq : (box27686_29_gram1653_left.bind (run row27686Orientation.signs 3 0x849343717031)) = box27686_29_gram1654_run0 := by decide +kernel

private theorem box27686_29_gram1654_run : box27686_29_gram1653_left.bind (run row27686Orientation.signs 3 0x849343717031) = box27686_29_gram1654_run0 :=
  box27686_29_gram1654_run0_eq

private def box27686_29_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1654_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
private def box27686_29_gram1654_left : Option (Grid 12) := box27686_29_gram1654_leftRows.map Grid.ofRows
private theorem box27686_29_gram1654_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1654_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1654_left := by decide +kernel

private def box27686_29_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1654_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
private def box27686_29_gram1654_right : Option (Grid 12) := box27686_29_gram1654_rightRows.map Grid.ofRows
private theorem box27686_29_gram1654_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1654_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1654_right := by decide +kernel

private def box27686_29_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1654_left.bind (run row27686Orientation.signs 11 0x817487a187418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram1655_run0 : Option (Grid 12) := box27686_29_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1655_run0_eq : (box27686_29_gram1654_left.bind (run row27686Orientation.signs 11 0x817487a187418490983084a78173807387a187a3a371)) = box27686_29_gram1655_run0 := by decide +kernel

private theorem box27686_29_gram1655_run : box27686_29_gram1654_left.bind (run row27686Orientation.signs 11 0x817487a187418490983084a78173807387a187a3a371) = box27686_29_gram1655_run0 :=
  box27686_29_gram1655_run0_eq

def box27686_29_gram1655 : Tree 12 := .close 11 0x817487a187418490983084a78173807387a187a3a371
private theorem box27686_29_gram1655_checked : box27686_29_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1654_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1655_run (by decide +kernel)

private def box27686_29_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1654_right.bind (run row27686Orientation.signs 8 0x9731917497839830807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram1656_run0 : Option (Grid 12) := box27686_29_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1656_run0_eq : (box27686_29_gram1654_right.bind (run row27686Orientation.signs 8 0x9731917497839830807387a187a3a371)) = box27686_29_gram1656_run0 := by decide +kernel

private theorem box27686_29_gram1656_run : box27686_29_gram1654_right.bind (run row27686Orientation.signs 8 0x9731917497839830807387a187a3a371) = box27686_29_gram1656_run0 :=
  box27686_29_gram1656_run0_eq

def box27686_29_gram1656 : Tree 12 := .close 8 0x9731917497839830807387a187a3a371
private theorem box27686_29_gram1656_checked : box27686_29_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1654_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1656_run (by decide +kernel)

def box27686_29_gram1654 : Tree 12 := .split 3 0x849343717031 1 10 (85577842500922) box27686_29_gram1655 box27686_29_gram1656
private theorem box27686_29_gram1654_checked : box27686_29_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1653_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1654_run box27686_29_gram1654_left_eq box27686_29_gram1654_right_eq box27686_29_gram1655_checked box27686_29_gram1656_checked

private def box27686_29_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1653_right.bind (run row27686Orientation.signs 17 0x21303210213032104031823021303210a273917321735073a3714371327187317031))).map Grid.toRows)
private def box27686_29_gram1657_run0 : Option (Grid 12) := box27686_29_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1657_run0_eq : (box27686_29_gram1653_right.bind (run row27686Orientation.signs 17 0x21303210213032104031823021303210a273917321735073a3714371327187317031)) = box27686_29_gram1657_run0 := by decide +kernel

private theorem box27686_29_gram1657_run : box27686_29_gram1653_right.bind (run row27686Orientation.signs 17 0x21303210213032104031823021303210a273917321735073a3714371327187317031) = box27686_29_gram1657_run0 :=
  box27686_29_gram1657_run0_eq

private def box27686_29_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1657_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
private def box27686_29_gram1657_left : Option (Grid 12) := box27686_29_gram1657_leftRows.map Grid.ofRows
private theorem box27686_29_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1657_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1657_left := by decide +kernel

private def box27686_29_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1657_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
private def box27686_29_gram1657_right : Option (Grid 12) := box27686_29_gram1657_rightRows.map Grid.ofRows
private theorem box27686_29_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1657_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1657_right := by decide +kernel

private def box27686_29_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1657_left.bind (run row27686Orientation.signs 28 0x98318190918098109174978390838173807387a1984184a08490984084a78493807387a282a198308273807387a3a073a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1658_run0 : Option (Grid 12) := box27686_29_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1658_run0_eq : (box27686_29_gram1657_left.bind (run row27686Orientation.signs 28 0x98318190918098109174978390838173807387a1984184a08490984084a78493807387a282a198308273807387a3a073a471a371a271a051)) = box27686_29_gram1658_run0 := by decide +kernel

private theorem box27686_29_gram1658_run : box27686_29_gram1657_left.bind (run row27686Orientation.signs 28 0x98318190918098109174978390838173807387a1984184a08490984084a78493807387a282a198308273807387a3a073a471a371a271a051) = box27686_29_gram1658_run0 :=
  box27686_29_gram1658_run0_eq

def box27686_29_gram1658 : Tree 12 := .close 28 0x98318190918098109174978390838173807387a1984184a08490984084a78493807387a282a198308273807387a3a073a471a371a271a051
private theorem box27686_29_gram1658_checked : box27686_29_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1657_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1658_run (by decide +kernel)

private def box27686_29_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1657_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_29_gram1659_run0 : Option (Grid 12) := box27686_29_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1659_run0_eq : (box27686_29_gram1657_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_29_gram1659_run0 := by decide +kernel

private theorem box27686_29_gram1659_run : box27686_29_gram1657_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_29_gram1659_run0 :=
  box27686_29_gram1659_run0_eq

private def box27686_29_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1659_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1659_left : Option (Grid 12) := box27686_29_gram1659_leftRows.map Grid.ofRows
private theorem box27686_29_gram1659_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1659_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1659_left := by decide +kernel

private def box27686_29_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1659_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1659_right : Option (Grid 12) := box27686_29_gram1659_rightRows.map Grid.ofRows
private theorem box27686_29_gram1659_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1659_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1659_right := by decide +kernel

private def box27686_29_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1659_left.bind (run row27686Orientation.signs 18 0x81748493817387a1435198a084a0a940984084a787a38493a073807354a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1660_run0 : Option (Grid 12) := box27686_29_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1660_run0_eq : (box27686_29_gram1659_left.bind (run row27686Orientation.signs 18 0x81748493817387a1435198a084a0a940984084a787a38493a073807354a1a471a3717031)) = box27686_29_gram1660_run0 := by decide +kernel

private theorem box27686_29_gram1660_run : box27686_29_gram1659_left.bind (run row27686Orientation.signs 18 0x81748493817387a1435198a084a0a940984084a787a38493a073807354a1a471a3717031) = box27686_29_gram1660_run0 :=
  box27686_29_gram1660_run0_eq

def box27686_29_gram1660 : Tree 12 := .close 18 0x81748493817387a1435198a084a0a940984084a787a38493a073807354a1a471a3717031
private theorem box27686_29_gram1660_checked : box27686_29_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1659_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1660_run (by decide +kernel)

private def box27686_29_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1659_right.bind (run row27686Orientation.signs 18 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a3714371))).map Grid.toRows)
private def box27686_29_gram1661_run0 : Option (Grid 12) := box27686_29_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1661_run0_eq : (box27686_29_gram1659_right.bind (run row27686Orientation.signs 18 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a3714371)) = box27686_29_gram1661_run0 := by decide +kernel

private theorem box27686_29_gram1661_run : box27686_29_gram1659_right.bind (run row27686Orientation.signs 18 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a3714371) = box27686_29_gram1661_run0 :=
  box27686_29_gram1661_run0_eq

def box27686_29_gram1661 : Tree 12 := .close 18 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a3714371
private theorem box27686_29_gram1661_checked : box27686_29_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1659_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1661_run (by decide +kernel)

def box27686_29_gram1659 : Tree 12 := .split 2 0xa051a941 1 7 (-84480856542188) box27686_29_gram1660 box27686_29_gram1661
private theorem box27686_29_gram1659_checked : box27686_29_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1657_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1659_run box27686_29_gram1659_left_eq box27686_29_gram1659_right_eq box27686_29_gram1660_checked box27686_29_gram1661_checked

def box27686_29_gram1657 : Tree 12 := .split 17 0x21303210213032104031823021303210a273917321735073a3714371327187317031 1 10 (85577842500922) box27686_29_gram1658 box27686_29_gram1659
private theorem box27686_29_gram1657_checked : box27686_29_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1653_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1657_run box27686_29_gram1657_left_eq box27686_29_gram1657_right_eq box27686_29_gram1658_checked box27686_29_gram1659_checked

def box27686_29_gram1653 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (80115272322727) box27686_29_gram1654 box27686_29_gram1657
private theorem box27686_29_gram1653_checked : box27686_29_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1649_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1653_run box27686_29_gram1653_left_eq box27686_29_gram1653_right_eq box27686_29_gram1654_checked box27686_29_gram1657_checked

def box27686_29_gram1649 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1650 box27686_29_gram1653
private theorem box27686_29_gram1649_checked : box27686_29_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1648_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1649_run box27686_29_gram1649_left_eq box27686_29_gram1649_right_eq box27686_29_gram1650_checked box27686_29_gram1653_checked

private theorem box27686_29_gram1662_run : box27686_29_gram1648_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1648_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1648_right

private def box27686_29_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1648_right 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1662_left : Option (Grid 12) := box27686_29_gram1662_leftRows.map Grid.ofRows
private theorem box27686_29_gram1662_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1648_right 0 0 1 7 (-95511602917857) false = box27686_29_gram1662_left := by decide +kernel

private def box27686_29_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1648_right 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1662_right : Option (Grid 12) := box27686_29_gram1662_rightRows.map Grid.ofRows
private theorem box27686_29_gram1662_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1648_right 0 0 1 7 (-95511602917857) true = box27686_29_gram1662_right := by decide +kernel

private def box27686_29_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1662_left.bind (run row27686Orientation.signs 16 0xa34140313210213032104351a0512173507375a154a1a4714371327187317031))).map Grid.toRows)
private def box27686_29_gram1663_run0 : Option (Grid 12) := box27686_29_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1663_run0_eq : (box27686_29_gram1662_left.bind (run row27686Orientation.signs 16 0xa34140313210213032104351a0512173507375a154a1a4714371327187317031)) = box27686_29_gram1663_run0 := by decide +kernel

private theorem box27686_29_gram1663_run : box27686_29_gram1662_left.bind (run row27686Orientation.signs 16 0xa34140313210213032104351a0512173507375a154a1a4714371327187317031) = box27686_29_gram1663_run0 :=
  box27686_29_gram1663_run0_eq

private def box27686_29_gram1663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1663_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1663_left : Option (Grid 12) := box27686_29_gram1663_leftRows.map Grid.ofRows
private theorem box27686_29_gram1663_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1663_run0 0 0 3 7 (80115272322727) false = box27686_29_gram1663_left := by decide +kernel

private def box27686_29_gram1663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1663_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1663_right : Option (Grid 12) := box27686_29_gram1663_rightRows.map Grid.ofRows
private theorem box27686_29_gram1663_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1663_run0 0 0 3 7 (80115272322727) true = box27686_29_gram1663_right := by decide +kernel

private def box27686_29_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1663_left.bind (run row27686Orientation.signs 32 0x81948193917384a0a480a0849174978380734081874187a084a0a4908490a980a9409840a084807387a084a0849098408493807387a084a0983084a7807387a0a07380737031))).map Grid.toRows)
private def box27686_29_gram1664_run0 : Option (Grid 12) := box27686_29_gram1664_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1664_run0_eq : (box27686_29_gram1663_left.bind (run row27686Orientation.signs 32 0x81948193917384a0a480a0849174978380734081874187a084a0a4908490a980a9409840a084807387a084a0849098408493807387a084a0983084a7807387a0a07380737031)) = box27686_29_gram1664_run0 := by decide +kernel

private def box27686_29_gram1664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1664_run0.bind (run row27686Orientation.signs 3 0x819481939173))).map Grid.toRows)
private def box27686_29_gram1664_run32 : Option (Grid 12) := box27686_29_gram1664_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1664_run32_eq : (box27686_29_gram1664_run0.bind (run row27686Orientation.signs 3 0x819481939173)) = box27686_29_gram1664_run32 := by decide +kernel

private theorem box27686_29_gram1664_run : box27686_29_gram1663_left.bind (run row27686Orientation.signs 35 0x81948193917384a0a480a0849174978380734081874187a084a0a4908490a980a9409840a084807387a084a0849098408493807387a084a0983084a7807387a0a07380737031) = box27686_29_gram1664_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x81948193917384a0a480a0849174978380734081874187a084a0a4908490a980a9409840a084807387a084a0849098408493807387a084a0983084a7807387a0a07380737031 box27686_29_gram1664_run0_eq (box27686_29_gram1664_run32_eq)

def box27686_29_gram1664 : Tree 12 := .close 35 0x81948193917384a0a480a0849174978380734081874187a084a0a4908490a980a9409840a084807387a084a0849098408493807387a084a0983084a7807387a0a07380737031
private theorem box27686_29_gram1664_checked : box27686_29_gram1664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1663_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1664_run (by decide +kernel)

private def box27686_29_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1663_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531))).map Grid.toRows)
private def box27686_29_gram1665_run0 : Option (Grid 12) := box27686_29_gram1665_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1665_run0_eq : (box27686_29_gram1663_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531)) = box27686_29_gram1665_run0 := by decide +kernel

private theorem box27686_29_gram1665_run : box27686_29_gram1663_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531) = box27686_29_gram1665_run0 :=
  box27686_29_gram1665_run0_eq

def box27686_29_gram1665 : Tree 12 := .close 7 0x73212130321071a5217332717531
private theorem box27686_29_gram1665_checked : box27686_29_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1663_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1665_run (by decide +kernel)

def box27686_29_gram1663 : Tree 12 := .split 16 0xa34140313210213032104351a0512173507375a154a1a4714371327187317031 3 7 (80115272322727) box27686_29_gram1664 box27686_29_gram1665
private theorem box27686_29_gram1663_checked : box27686_29_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1662_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1663_run box27686_29_gram1663_left_eq box27686_29_gram1663_right_eq box27686_29_gram1664_checked box27686_29_gram1665_checked

private def box27686_29_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1662_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031))).map Grid.toRows)
private def box27686_29_gram1666_run0 : Option (Grid 12) := box27686_29_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1666_run0_eq : (box27686_29_gram1662_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031)) = box27686_29_gram1666_run0 := by decide +kernel

private theorem box27686_29_gram1666_run : box27686_29_gram1662_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031) = box27686_29_gram1666_run0 :=
  box27686_29_gram1666_run0_eq

private def box27686_29_gram1666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1666_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1666_left : Option (Grid 12) := box27686_29_gram1666_leftRows.map Grid.ofRows
private theorem box27686_29_gram1666_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1666_run0 0 0 3 7 (80115272322727) false = box27686_29_gram1666_left := by decide +kernel

private def box27686_29_gram1666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1666_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1666_right : Option (Grid 12) := box27686_29_gram1666_rightRows.map Grid.ofRows
private theorem box27686_29_gram1666_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1666_run0 0 0 3 7 (80115272322727) true = box27686_29_gram1666_right := by decide +kernel

private def box27686_29_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1666_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_29_gram1667_run0 : Option (Grid 12) := box27686_29_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1667_run0_eq : (box27686_29_gram1666_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_29_gram1667_run0 := by decide +kernel

private theorem box27686_29_gram1667_run : box27686_29_gram1666_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_29_gram1667_run0 :=
  box27686_29_gram1667_run0_eq

private def box27686_29_gram1667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1667_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1667_left : Option (Grid 12) := box27686_29_gram1667_leftRows.map Grid.ofRows
private theorem box27686_29_gram1667_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1667_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1667_left := by decide +kernel

private def box27686_29_gram1667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1667_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1667_right : Option (Grid 12) := box27686_29_gram1667_rightRows.map Grid.ofRows
private theorem box27686_29_gram1667_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1667_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1667_right := by decide +kernel

private def box27686_29_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1667_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_29_gram1668_run0 : Option (Grid 12) := box27686_29_gram1668_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1668_run0_eq : (box27686_29_gram1667_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_29_gram1668_run0 := by decide +kernel

private theorem box27686_29_gram1668_run : box27686_29_gram1667_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_29_gram1668_run0 :=
  box27686_29_gram1668_run0_eq

private def box27686_29_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1668_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1668_left : Option (Grid 12) := box27686_29_gram1668_leftRows.map Grid.ofRows
private theorem box27686_29_gram1668_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1668_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1668_left := by decide +kernel

private def box27686_29_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1668_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1668_right : Option (Grid 12) := box27686_29_gram1668_rightRows.map Grid.ofRows
private theorem box27686_29_gram1668_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1668_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1668_right := by decide +kernel

private def box27686_29_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1668_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031))).map Grid.toRows)
private def box27686_29_gram1669_run0 : Option (Grid 12) := box27686_29_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1669_run0_eq : (box27686_29_gram1668_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031)) = box27686_29_gram1669_run0 := by decide +kernel

private theorem box27686_29_gram1669_run : box27686_29_gram1668_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031) = box27686_29_gram1669_run0 :=
  box27686_29_gram1669_run0_eq

def box27686_29_gram1669 : Tree 12 := .close 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031
private theorem box27686_29_gram1669_checked : box27686_29_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1668_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1669_run (by decide +kernel)

private def box27686_29_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1668_right.bind (run row27686Orientation.signs 24 0xa08181a080a4a0848193917384a084909810917484939783807387a198719741403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1670_run0 : Option (Grid 12) := box27686_29_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1670_run0_eq : (box27686_29_gram1668_right.bind (run row27686Orientation.signs 24 0xa08181a080a4a0848193917384a084909810917484939783807387a198719741403187a3a0739143a471a37143717031)) = box27686_29_gram1670_run0 := by decide +kernel

private theorem box27686_29_gram1670_run : box27686_29_gram1668_right.bind (run row27686Orientation.signs 24 0xa08181a080a4a0848193917384a084909810917484939783807387a198719741403187a3a0739143a471a37143717031) = box27686_29_gram1670_run0 :=
  box27686_29_gram1670_run0_eq

def box27686_29_gram1670 : Tree 12 := .close 24 0xa08181a080a4a0848193917384a084909810917484939783807387a198719741403187a3a0739143a471a37143717031
private theorem box27686_29_gram1670_checked : box27686_29_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1668_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1670_run (by decide +kernel)

def box27686_29_gram1668 : Tree 12 := .split 2 0xa051a941 1 7 (-84480856542188) box27686_29_gram1669 box27686_29_gram1670
private theorem box27686_29_gram1668_checked : box27686_29_gram1668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1667_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1668_run box27686_29_gram1668_left_eq box27686_29_gram1668_right_eq box27686_29_gram1669_checked box27686_29_gram1670_checked

private def box27686_29_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1667_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_29_gram1671_run0 : Option (Grid 12) := box27686_29_gram1671_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1671_run0_eq : (box27686_29_gram1667_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_29_gram1671_run0 := by decide +kernel

private theorem box27686_29_gram1671_run : box27686_29_gram1667_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_29_gram1671_run0 :=
  box27686_29_gram1671_run0_eq

private def box27686_29_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1671_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1671_left : Option (Grid 12) := box27686_29_gram1671_leftRows.map Grid.ofRows
private theorem box27686_29_gram1671_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1671_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1671_left := by decide +kernel

private def box27686_29_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1671_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1671_right : Option (Grid 12) := box27686_29_gram1671_rightRows.map Grid.ofRows
private theorem box27686_29_gram1671_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1671_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1671_right := by decide +kernel

private def box27686_29_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1671_left.bind (run row27686Orientation.signs 23 0x90a8807387a1a940a084849381938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1672_run0 : Option (Grid 12) := box27686_29_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1672_run0_eq : (box27686_29_gram1671_left.bind (run row27686Orientation.signs 23 0x90a8807387a1a940a084849381938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_29_gram1672_run0 := by decide +kernel

private theorem box27686_29_gram1672_run : box27686_29_gram1671_left.bind (run row27686Orientation.signs 23 0x90a8807387a1a940a084849381938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_29_gram1672_run0 :=
  box27686_29_gram1672_run0_eq

def box27686_29_gram1672 : Tree 12 := .close 23 0x90a8807387a1a940a084849381938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_29_gram1672_checked : box27686_29_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1671_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1672_run (by decide +kernel)

private def box27686_29_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1671_right.bind (run row27686Orientation.signs 32 0x91749783917387a1874181939783917387a1874184a09840917481939783807387a198408493819398a084a0a9409840983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1673_run0 : Option (Grid 12) := box27686_29_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1673_run0_eq : (box27686_29_gram1671_right.bind (run row27686Orientation.signs 32 0x91749783917387a1874181939783917387a1874184a09840917481939783807387a198408493819398a084a0a9409840983084a787a380a3a0739143a471a37143717031)) = box27686_29_gram1673_run0 := by decide +kernel

private def box27686_29_gram1673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1673_run0.bind (run row27686Orientation.signs 2 0x91749783))).map Grid.toRows)
private def box27686_29_gram1673_run32 : Option (Grid 12) := box27686_29_gram1673_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1673_run32_eq : (box27686_29_gram1673_run0.bind (run row27686Orientation.signs 2 0x91749783)) = box27686_29_gram1673_run32 := by decide +kernel

private theorem box27686_29_gram1673_run : box27686_29_gram1671_right.bind (run row27686Orientation.signs 34 0x91749783917387a1874181939783917387a1874184a09840917481939783807387a198408493819398a084a0a9409840983084a787a380a3a0739143a471a37143717031) = box27686_29_gram1673_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x91749783917387a1874181939783917387a1874184a09840917481939783807387a198408493819398a084a0a9409840983084a787a380a3a0739143a471a37143717031 box27686_29_gram1673_run0_eq (box27686_29_gram1673_run32_eq)

def box27686_29_gram1673 : Tree 12 := .close 34 0x91749783917387a1874181939783917387a1874184a09840917481939783807387a198408493819398a084a0a9409840983084a787a380a3a0739143a471a37143717031
private theorem box27686_29_gram1673_checked : box27686_29_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1671_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1673_run (by decide +kernel)

def box27686_29_gram1671 : Tree 12 := .split 2 0xa051a941 1 7 (-84480856542188) box27686_29_gram1672 box27686_29_gram1673
private theorem box27686_29_gram1671_checked : box27686_29_gram1671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1667_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1671_run box27686_29_gram1671_left_eq box27686_29_gram1671_right_eq box27686_29_gram1672_checked box27686_29_gram1673_checked

def box27686_29_gram1667 : Tree 12 := .split 2 0x40314371 1 10 (108078129635756) box27686_29_gram1668 box27686_29_gram1671
private theorem box27686_29_gram1667_checked : box27686_29_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1666_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1667_run box27686_29_gram1667_left_eq box27686_29_gram1667_right_eq box27686_29_gram1668_checked box27686_29_gram1671_checked

private def box27686_29_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1666_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_29_gram1674_run0 : Option (Grid 12) := box27686_29_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1674_run0_eq : (box27686_29_gram1666_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_29_gram1674_run0 := by decide +kernel

private theorem box27686_29_gram1674_run : box27686_29_gram1666_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_29_gram1674_run0 :=
  box27686_29_gram1674_run0_eq

private def box27686_29_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1674_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1674_left : Option (Grid 12) := box27686_29_gram1674_leftRows.map Grid.ofRows
private theorem box27686_29_gram1674_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1674_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1674_left := by decide +kernel

private def box27686_29_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1674_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1674_right : Option (Grid 12) := box27686_29_gram1674_rightRows.map Grid.ofRows
private theorem box27686_29_gram1674_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1674_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1674_right := by decide +kernel

private def box27686_29_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1674_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_29_gram1675_run0 : Option (Grid 12) := box27686_29_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1675_run0_eq : (box27686_29_gram1674_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_29_gram1675_run0 := by decide +kernel

private theorem box27686_29_gram1675_run : box27686_29_gram1674_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_29_gram1675_run0 :=
  box27686_29_gram1675_run0_eq

private def box27686_29_gram1675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1675_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1675_left : Option (Grid 12) := box27686_29_gram1675_leftRows.map Grid.ofRows
private theorem box27686_29_gram1675_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1675_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1675_left := by decide +kernel

private def box27686_29_gram1675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1675_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1675_right : Option (Grid 12) := box27686_29_gram1675_rightRows.map Grid.ofRows
private theorem box27686_29_gram1675_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1675_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1675_right := by decide +kernel

private def box27686_29_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1675_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031))).map Grid.toRows)
private def box27686_29_gram1676_run0 : Option (Grid 12) := box27686_29_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1676_run0_eq : (box27686_29_gram1675_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031)) = box27686_29_gram1676_run0 := by decide +kernel

private theorem box27686_29_gram1676_run : box27686_29_gram1675_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031) = box27686_29_gram1676_run0 :=
  box27686_29_gram1676_run0_eq

def box27686_29_gram1676 : Tree 12 := .close 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031
private theorem box27686_29_gram1676_checked : box27686_29_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1675_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1676_run (by decide +kernel)

private def box27686_29_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1675_right.bind (run row27686Orientation.signs 28 0x1093917397a190a191a0a9809810a0849174849397838173807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1677_run0 : Option (Grid 12) := box27686_29_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1677_run0_eq : (box27686_29_gram1675_right.bind (run row27686Orientation.signs 28 0x1093917397a190a191a0a9809810a0849174849397838173807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_29_gram1677_run0 := by decide +kernel

private theorem box27686_29_gram1677_run : box27686_29_gram1675_right.bind (run row27686Orientation.signs 28 0x1093917397a190a191a0a9809810a0849174849397838173807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_29_gram1677_run0 :=
  box27686_29_gram1677_run0_eq

def box27686_29_gram1677 : Tree 12 := .close 28 0x1093917397a190a191a0a9809810a0849174849397838173807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_29_gram1677_checked : box27686_29_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1675_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1677_run (by decide +kernel)

def box27686_29_gram1675 : Tree 12 := .split 2 0xa051a941 1 7 (-84480856542188) box27686_29_gram1676 box27686_29_gram1677
private theorem box27686_29_gram1675_checked : box27686_29_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1674_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1675_run box27686_29_gram1675_left_eq box27686_29_gram1675_right_eq box27686_29_gram1676_checked box27686_29_gram1677_checked

private def box27686_29_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1674_right.bind (run row27686Orientation.signs 10 0x84a04031435184a7a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram1678_run0 : Option (Grid 12) := box27686_29_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1678_run0_eq : (box27686_29_gram1674_right.bind (run row27686Orientation.signs 10 0x84a04031435184a7a07375a154a1a471a371a051)) = box27686_29_gram1678_run0 := by decide +kernel

private theorem box27686_29_gram1678_run : box27686_29_gram1674_right.bind (run row27686Orientation.signs 10 0x84a04031435184a7a07375a154a1a471a371a051) = box27686_29_gram1678_run0 :=
  box27686_29_gram1678_run0_eq

private def box27686_29_gram1678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1678_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1678_left : Option (Grid 12) := box27686_29_gram1678_leftRows.map Grid.ofRows
private theorem box27686_29_gram1678_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1678_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1678_left := by decide +kernel

private def box27686_29_gram1678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1678_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1678_right : Option (Grid 12) := box27686_29_gram1678_rightRows.map Grid.ofRows
private theorem box27686_29_gram1678_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1678_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1678_right := by decide +kernel

private def box27686_29_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1678_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409840a375a073807375a1a471a371537175317031))).map Grid.toRows)
private def box27686_29_gram1679_run0 : Option (Grid 12) := box27686_29_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1679_run0_eq : (box27686_29_gram1678_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409840a375a073807375a1a471a371537175317031)) = box27686_29_gram1679_run0 := by decide +kernel

private theorem box27686_29_gram1679_run : box27686_29_gram1678_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409840a375a073807375a1a471a371537175317031) = box27686_29_gram1679_run0 :=
  box27686_29_gram1679_run0_eq

def box27686_29_gram1679 : Tree 12 := .close 16 0x93a8a39898a3a98398a0a9409840a375a073807375a1a471a371537175317031
private theorem box27686_29_gram1679_checked : box27686_29_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1678_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1679_run (by decide +kernel)

private def box27686_29_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1678_right.bind (run row27686Orientation.signs 31 0x8174817387a18731849098408193903184a0984091749783807387a1819391739174978387a18493819398a0a940984087a380a3a0739143a471a3714371))).map Grid.toRows)
private def box27686_29_gram1680_run0 : Option (Grid 12) := box27686_29_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1680_run0_eq : (box27686_29_gram1678_right.bind (run row27686Orientation.signs 31 0x8174817387a18731849098408193903184a0984091749783807387a1819391739174978387a18493819398a0a940984087a380a3a0739143a471a3714371)) = box27686_29_gram1680_run0 := by decide +kernel

private theorem box27686_29_gram1680_run : box27686_29_gram1678_right.bind (run row27686Orientation.signs 31 0x8174817387a18731849098408193903184a0984091749783807387a1819391739174978387a18493819398a0a940984087a380a3a0739143a471a3714371) = box27686_29_gram1680_run0 :=
  box27686_29_gram1680_run0_eq

def box27686_29_gram1680 : Tree 12 := .close 31 0x8174817387a18731849098408193903184a0984091749783807387a1819391739174978387a18493819398a0a940984087a380a3a0739143a471a3714371
private theorem box27686_29_gram1680_checked : box27686_29_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1678_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1680_run (by decide +kernel)

def box27686_29_gram1678 : Tree 12 := .split 10 0x84a04031435184a7a07375a154a1a471a371a051 1 7 (-84480856542188) box27686_29_gram1679 box27686_29_gram1680
private theorem box27686_29_gram1678_checked : box27686_29_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1674_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1678_run box27686_29_gram1678_left_eq box27686_29_gram1678_right_eq box27686_29_gram1679_checked box27686_29_gram1680_checked

def box27686_29_gram1674 : Tree 12 := .split 4 0x8073437187317031 1 10 (108078129635756) box27686_29_gram1675 box27686_29_gram1678
private theorem box27686_29_gram1674_checked : box27686_29_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1666_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1674_run box27686_29_gram1674_left_eq box27686_29_gram1674_right_eq box27686_29_gram1675_checked box27686_29_gram1678_checked

def box27686_29_gram1666 : Tree 12 := .split 6 0x5073435175a154a1a4717031 3 7 (80115272322727) box27686_29_gram1667 box27686_29_gram1674
private theorem box27686_29_gram1666_checked : box27686_29_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1662_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1666_run box27686_29_gram1666_left_eq box27686_29_gram1666_right_eq box27686_29_gram1667_checked box27686_29_gram1674_checked

def box27686_29_gram1662 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1663 box27686_29_gram1666
private theorem box27686_29_gram1662_checked : box27686_29_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1648_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1662_run box27686_29_gram1662_left_eq box27686_29_gram1662_right_eq box27686_29_gram1663_checked box27686_29_gram1666_checked

def box27686_29_gram1648 : Tree 12 := .split 0 0x0 1 10 (96827986068339) box27686_29_gram1649 box27686_29_gram1662
private theorem box27686_29_gram1648_checked : box27686_29_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1647_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1648_run box27686_29_gram1648_left_eq box27686_29_gram1648_right_eq box27686_29_gram1649_checked box27686_29_gram1662_checked

private def box27686_29_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1647_right.bind (run row27686Orientation.signs 14 0x8273213032102130321082302130a273917376536372327175317031))).map Grid.toRows)
private def box27686_29_gram1681_run0 : Option (Grid 12) := box27686_29_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1681_run0_eq : (box27686_29_gram1647_right.bind (run row27686Orientation.signs 14 0x8273213032102130321082302130a273917376536372327175317031)) = box27686_29_gram1681_run0 := by decide +kernel

private theorem box27686_29_gram1681_run : box27686_29_gram1647_right.bind (run row27686Orientation.signs 14 0x8273213032102130321082302130a273917376536372327175317031) = box27686_29_gram1681_run0 :=
  box27686_29_gram1681_run0_eq

private def box27686_29_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1681_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram1681_left : Option (Grid 12) := box27686_29_gram1681_leftRows.map Grid.ofRows
private theorem box27686_29_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1681_run0 0 0 1 10 (96827986068339) false = box27686_29_gram1681_left := by decide +kernel

private def box27686_29_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1681_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram1681_right : Option (Grid 12) := box27686_29_gram1681_rightRows.map Grid.ofRows
private theorem box27686_29_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1681_run0 0 0 1 10 (96827986068339) true = box27686_29_gram1681_right := by decide +kernel

private def box27686_29_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1681_left.bind (run row27686Orientation.signs 2 0xa0515021))).map Grid.toRows)
private def box27686_29_gram1682_run0 : Option (Grid 12) := box27686_29_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1682_run0_eq : (box27686_29_gram1681_left.bind (run row27686Orientation.signs 2 0xa0515021)) = box27686_29_gram1682_run0 := by decide +kernel

private theorem box27686_29_gram1682_run : box27686_29_gram1681_left.bind (run row27686Orientation.signs 2 0xa0515021) = box27686_29_gram1682_run0 :=
  box27686_29_gram1682_run0_eq

private def box27686_29_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1682_run0 0 0 1 7 (-90703554197343) false).map Grid.toRows)
private def box27686_29_gram1682_left : Option (Grid 12) := box27686_29_gram1682_leftRows.map Grid.ofRows
private theorem box27686_29_gram1682_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1682_run0 0 0 1 7 (-90703554197343) false = box27686_29_gram1682_left := by decide +kernel

private def box27686_29_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1682_run0 0 0 1 7 (-90703554197343) true).map Grid.toRows)
private def box27686_29_gram1682_right : Option (Grid 12) := box27686_29_gram1682_rightRows.map Grid.ofRows
private theorem box27686_29_gram1682_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1682_run0 0 0 1 7 (-90703554197343) true = box27686_29_gram1682_right := by decide +kernel

private def box27686_29_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1682_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram1683_run0 : Option (Grid 12) := box27686_29_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1683_run0_eq : (box27686_29_gram1682_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram1683_run0 := by decide +kernel

private theorem box27686_29_gram1683_run : box27686_29_gram1682_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram1683_run0 :=
  box27686_29_gram1683_run0_eq

def box27686_29_gram1683 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram1683_checked : box27686_29_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1682_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1683_run (by decide +kernel)

private def box27686_29_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1682_right.bind (run row27686Orientation.signs 23 0x917397a1a980a08771949174a9839783918370838173a073807387a1a081a3219830807387a282a1a27187317031))).map Grid.toRows)
private def box27686_29_gram1684_run0 : Option (Grid 12) := box27686_29_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1684_run0_eq : (box27686_29_gram1682_right.bind (run row27686Orientation.signs 23 0x917397a1a980a08771949174a9839783918370838173a073807387a1a081a3219830807387a282a1a27187317031)) = box27686_29_gram1684_run0 := by decide +kernel

private theorem box27686_29_gram1684_run : box27686_29_gram1682_right.bind (run row27686Orientation.signs 23 0x917397a1a980a08771949174a9839783918370838173a073807387a1a081a3219830807387a282a1a27187317031) = box27686_29_gram1684_run0 :=
  box27686_29_gram1684_run0_eq

def box27686_29_gram1684 : Tree 12 := .close 23 0x917397a1a980a08771949174a9839783918370838173a073807387a1a081a3219830807387a282a1a27187317031
private theorem box27686_29_gram1684_checked : box27686_29_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1682_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1684_run (by decide +kernel)

def box27686_29_gram1682 : Tree 12 := .split 2 0xa0515021 1 7 (-90703554197343) box27686_29_gram1683 box27686_29_gram1684
private theorem box27686_29_gram1682_checked : box27686_29_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1681_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1682_run box27686_29_gram1682_left_eq box27686_29_gram1682_right_eq box27686_29_gram1683_checked box27686_29_gram1684_checked

private def box27686_29_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1681_right.bind (run row27686Orientation.signs 9 0x61734351a0516320507375a154a1a4716021))).map Grid.toRows)
private def box27686_29_gram1685_run0 : Option (Grid 12) := box27686_29_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1685_run0_eq : (box27686_29_gram1681_right.bind (run row27686Orientation.signs 9 0x61734351a0516320507375a154a1a4716021)) = box27686_29_gram1685_run0 := by decide +kernel

private theorem box27686_29_gram1685_run : box27686_29_gram1681_right.bind (run row27686Orientation.signs 9 0x61734351a0516320507375a154a1a4716021) = box27686_29_gram1685_run0 :=
  box27686_29_gram1685_run0_eq

private def box27686_29_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1685_run0 0 0 1 7 (-90703554197343) false).map Grid.toRows)
private def box27686_29_gram1685_left : Option (Grid 12) := box27686_29_gram1685_leftRows.map Grid.ofRows
private theorem box27686_29_gram1685_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1685_run0 0 0 1 7 (-90703554197343) false = box27686_29_gram1685_left := by decide +kernel

private def box27686_29_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1685_run0 0 0 1 7 (-90703554197343) true).map Grid.toRows)
private def box27686_29_gram1685_right : Option (Grid 12) := box27686_29_gram1685_rightRows.map Grid.ofRows
private theorem box27686_29_gram1685_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1685_run0 0 0 1 7 (-90703554197343) true = box27686_29_gram1685_right := by decide +kernel

private def box27686_29_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1685_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram1686_run0 : Option (Grid 12) := box27686_29_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1686_run0_eq : (box27686_29_gram1685_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram1686_run0 := by decide +kernel

private theorem box27686_29_gram1686_run : box27686_29_gram1685_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram1686_run0 :=
  box27686_29_gram1686_run0_eq

def box27686_29_gram1686 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram1686_checked : box27686_29_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1685_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1686_run (by decide +kernel)

private def box27686_29_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1685_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a0735471435170514031a621a321983084a7807375a154a1a4714371a271974187317031))).map Grid.toRows)
private def box27686_29_gram1687_run0 : Option (Grid 12) := box27686_29_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1687_run0_eq : (box27686_29_gram1685_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a0735471435170514031a621a321983084a7807375a154a1a4714371a271974187317031)) = box27686_29_gram1687_run0 := by decide +kernel

private def box27686_29_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1687_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_29_gram1687_run32 : Option (Grid 12) := box27686_29_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1687_run32_eq : (box27686_29_gram1687_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a621)) = box27686_29_gram1687_run32 := by decide +kernel

private theorem box27686_29_gram1687_run : box27686_29_gram1685_right.bind (run row27686Orientation.signs 38 0x61a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a0735471435170514031a621a321983084a7807375a154a1a4714371a271974187317031) = box27686_29_gram1687_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a0735471435170514031a621a321983084a7807375a154a1a4714371a271974187317031 box27686_29_gram1687_run0_eq (box27686_29_gram1687_run32_eq)

private def box27686_29_gram1687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1687_run32 0 0 3 7 (103608754035414) false).map Grid.toRows)
private def box27686_29_gram1687_left : Option (Grid 12) := box27686_29_gram1687_leftRows.map Grid.ofRows
private theorem box27686_29_gram1687_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1687_run32 0 0 3 7 (103608754035414) false = box27686_29_gram1687_left := by decide +kernel

private def box27686_29_gram1687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1687_run32 0 0 3 7 (103608754035414) true).map Grid.toRows)
private def box27686_29_gram1687_right : Option (Grid 12) := box27686_29_gram1687_rightRows.map Grid.ofRows
private theorem box27686_29_gram1687_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1687_run32 0 0 3 7 (103608754035414) true = box27686_29_gram1687_right := by decide +kernel

private def box27686_29_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1687_left.bind (run row27686Orientation.signs 32 0x409898b680739671862187a084a0984086b996b861a582738073a621862187a084a08490984086b996b861a5807382a19671a6218621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621))).map Grid.toRows)
private def box27686_29_gram1688_run0 : Option (Grid 12) := box27686_29_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1688_run0_eq : (box27686_29_gram1687_left.bind (run row27686Orientation.signs 32 0x409898b680739671862187a084a0984086b996b861a582738073a621862187a084a08490984086b996b861a5807382a19671a6218621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621)) = box27686_29_gram1688_run0 := by decide +kernel

private def box27686_29_gram1688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1688_run0.bind (run row27686Orientation.signs 18 0x409898b680739671862187a084a0984086b996b861a582738073a621862187a084a08490))).map Grid.toRows)
private def box27686_29_gram1688_run32 : Option (Grid 12) := box27686_29_gram1688_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1688_run32_eq : (box27686_29_gram1688_run0.bind (run row27686Orientation.signs 18 0x409898b680739671862187a084a0984086b996b861a582738073a621862187a084a08490)) = box27686_29_gram1688_run32 := by decide +kernel

private theorem box27686_29_gram1688_run : box27686_29_gram1687_left.bind (run row27686Orientation.signs 50 0x409898b680739671862187a084a0984086b996b861a582738073a621862187a084a08490984086b996b861a5807382a19671a6218621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621) = box27686_29_gram1688_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409898b680739671862187a084a0984086b996b861a582738073a621862187a084a08490984086b996b861a5807382a19671a6218621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621 box27686_29_gram1688_run0_eq (box27686_29_gram1688_run32_eq)

def box27686_29_gram1688 : Tree 12 := .close 50 0x409898b680739671862187a084a0984086b996b861a582738073a621862187a084a08490984086b996b861a5807382a19671a6218621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621
private theorem box27686_29_gram1688_checked : box27686_29_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1687_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1688_run (by decide +kernel)

private def box27686_29_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1687_right.bind (run row27686Orientation.signs 5 0x7321213071a532717531))).map Grid.toRows)
private def box27686_29_gram1689_run0 : Option (Grid 12) := box27686_29_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1689_run0_eq : (box27686_29_gram1687_right.bind (run row27686Orientation.signs 5 0x7321213071a532717531)) = box27686_29_gram1689_run0 := by decide +kernel

private theorem box27686_29_gram1689_run : box27686_29_gram1687_right.bind (run row27686Orientation.signs 5 0x7321213071a532717531) = box27686_29_gram1689_run0 :=
  box27686_29_gram1689_run0_eq

def box27686_29_gram1689 : Tree 12 := .close 5 0x7321213071a532717531
private theorem box27686_29_gram1689_checked : box27686_29_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1687_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1689_run (by decide +kernel)

def box27686_29_gram1687 : Tree 12 := .split 38 0x61a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a0735471435170514031a621a321983084a7807375a154a1a4714371a271974187317031 3 7 (103608754035414) box27686_29_gram1688 box27686_29_gram1689
private theorem box27686_29_gram1687_checked : box27686_29_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1685_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1687_run box27686_29_gram1687_left_eq box27686_29_gram1687_right_eq box27686_29_gram1688_checked box27686_29_gram1689_checked

def box27686_29_gram1685 : Tree 12 := .split 9 0x61734351a0516320507375a154a1a4716021 1 7 (-90703554197343) box27686_29_gram1686 box27686_29_gram1687
private theorem box27686_29_gram1685_checked : box27686_29_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1681_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1685_run box27686_29_gram1685_left_eq box27686_29_gram1685_right_eq box27686_29_gram1686_checked box27686_29_gram1687_checked

def box27686_29_gram1681 : Tree 12 := .split 14 0x8273213032102130321082302130a273917376536372327175317031 1 10 (96827986068339) box27686_29_gram1682 box27686_29_gram1685
private theorem box27686_29_gram1681_checked : box27686_29_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1647_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1681_run box27686_29_gram1681_left_eq box27686_29_gram1681_right_eq box27686_29_gram1682_checked box27686_29_gram1685_checked

def box27686_29_gram1647 : Tree 12 := .split 3 0x321021303271 3 7 (91862013179071) box27686_29_gram1648 box27686_29_gram1681
theorem box27686_29_gram1647_checked : box27686_29_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1646_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1647_run box27686_29_gram1647_left_eq box27686_29_gram1647_right_eq box27686_29_gram1648_checked box27686_29_gram1681_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
