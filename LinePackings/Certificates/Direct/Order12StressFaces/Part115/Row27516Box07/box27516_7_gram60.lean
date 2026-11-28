module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.Bounds

/-! # Gram checks for row 27516 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_7_gram60_run0 : Option (Grid 12) := box27516_7_gram60_run0Rows.map Grid.ofRows
private theorem box27516_7_gram60_run0_eq : (box27516_7_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_7_gram60_run0 := by decide +kernel

private theorem box27516_7_gram60_run : box27516_7_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_7_gram60_run0 :=
  box27516_7_gram60_run0_eq

private def box27516_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram60_run0 0 0 5 9 (-62621260234894) false).map Grid.toRows)
private def box27516_7_gram60_left : Option (Grid 12) := box27516_7_gram60_leftRows.map Grid.ofRows
private theorem box27516_7_gram60_left_eq : splitChild? row27516Orientation.signs box27516_7_gram60_run0 0 0 5 9 (-62621260234894) false = box27516_7_gram60_left := by decide +kernel

private def box27516_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram60_run0 0 0 5 9 (-62621260234894) true).map Grid.toRows)
private def box27516_7_gram60_right : Option (Grid 12) := box27516_7_gram60_rightRows.map Grid.ofRows
private theorem box27516_7_gram60_right_eq : splitChild? row27516Orientation.signs box27516_7_gram60_run0 0 0 5 9 (-62621260234894) true = box27516_7_gram60_right := by decide +kernel

private def box27516_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram60_left.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_7_gram61_run0 : Option (Grid 12) := box27516_7_gram61_run0Rows.map Grid.ofRows
private theorem box27516_7_gram61_run0_eq : (box27516_7_gram60_left.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_7_gram61_run0 := by decide +kernel

private theorem box27516_7_gram61_run : box27516_7_gram60_left.bind (run row27516Orientation.signs 1 0x65b9) = box27516_7_gram61_run0 :=
  box27516_7_gram61_run0_eq

private def box27516_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram61_run0 0 0 1 9 (153509212796437) false).map Grid.toRows)
private def box27516_7_gram61_left : Option (Grid 12) := box27516_7_gram61_leftRows.map Grid.ofRows
private theorem box27516_7_gram61_left_eq : splitChild? row27516Orientation.signs box27516_7_gram61_run0 0 0 1 9 (153509212796437) false = box27516_7_gram61_left := by decide +kernel

private def box27516_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram61_run0 0 0 1 9 (153509212796437) true).map Grid.toRows)
private def box27516_7_gram61_right : Option (Grid 12) := box27516_7_gram61_rightRows.map Grid.ofRows
private theorem box27516_7_gram61_right_eq : splitChild? row27516Orientation.signs box27516_7_gram61_run0 0 0 1 9 (153509212796437) true = box27516_7_gram61_right := by decide +kernel

private def box27516_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram61_left.bind (run row27516Orientation.signs 17 0x60212160612060944031602121606120639460944381403152108193439150919031))).map Grid.toRows)
private def box27516_7_gram62_run0 : Option (Grid 12) := box27516_7_gram62_run0Rows.map Grid.ofRows
private theorem box27516_7_gram62_run0_eq : (box27516_7_gram61_left.bind (run row27516Orientation.signs 17 0x60212160612060944031602121606120639460944381403152108193439150919031)) = box27516_7_gram62_run0 := by decide +kernel

private theorem box27516_7_gram62_run : box27516_7_gram61_left.bind (run row27516Orientation.signs 17 0x60212160612060944031602121606120639460944381403152108193439150919031) = box27516_7_gram62_run0 :=
  box27516_7_gram62_run0_eq

private def box27516_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram62_run0 0 0 5 9 (-83358589615951) false).map Grid.toRows)
private def box27516_7_gram62_left : Option (Grid 12) := box27516_7_gram62_leftRows.map Grid.ofRows
private theorem box27516_7_gram62_left_eq : splitChild? row27516Orientation.signs box27516_7_gram62_run0 0 0 5 9 (-83358589615951) false = box27516_7_gram62_left := by decide +kernel

private def box27516_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram62_run0 0 0 5 9 (-83358589615951) true).map Grid.toRows)
private def box27516_7_gram62_right : Option (Grid 12) := box27516_7_gram62_rightRows.map Grid.ofRows
private theorem box27516_7_gram62_right_eq : splitChild? row27516Orientation.signs box27516_7_gram62_run0 0 0 5 9 (-83358589615951) true = box27516_7_gram62_right := by decide +kernel

private def box27516_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram62_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_7_gram63_run0 : Option (Grid 12) := box27516_7_gram63_run0Rows.map Grid.ofRows
private theorem box27516_7_gram63_run0_eq : (box27516_7_gram62_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_7_gram63_run0 := by decide +kernel

private theorem box27516_7_gram63_run : box27516_7_gram62_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_7_gram63_run0 :=
  box27516_7_gram63_run0_eq

def box27516_7_gram63 : Tree 12 := .close 1 0x9051
private theorem box27516_7_gram63_checked : box27516_7_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram63_run (by decide +kernel)

private def box27516_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram62_right.bind (run row27516Orientation.signs 23 0x95b2b26192615261923121306120321092b6609465b3326196312130632032b1b261602121603210b19560212160))).map Grid.toRows)
private def box27516_7_gram64_run0 : Option (Grid 12) := box27516_7_gram64_run0Rows.map Grid.ofRows
private theorem box27516_7_gram64_run0_eq : (box27516_7_gram62_right.bind (run row27516Orientation.signs 23 0x95b2b26192615261923121306120321092b6609465b3326196312130632032b1b261602121603210b19560212160)) = box27516_7_gram64_run0 := by decide +kernel

private theorem box27516_7_gram64_run : box27516_7_gram62_right.bind (run row27516Orientation.signs 23 0x95b2b26192615261923121306120321092b6609465b3326196312130632032b1b261602121603210b19560212160) = box27516_7_gram64_run0 :=
  box27516_7_gram64_run0_eq

def box27516_7_gram64 : Tree 12 := .close 23 0x95b2b26192615261923121306120321092b6609465b3326196312130632032b1b261602121603210b19560212160
private theorem box27516_7_gram64_checked : box27516_7_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram64_run (by decide +kernel)

def box27516_7_gram62 : Tree 12 := .split 17 0x60212160612060944031602121606120639460944381403152108193439150919031 5 9 (-83358589615951) box27516_7_gram63 box27516_7_gram64
private theorem box27516_7_gram62_checked : box27516_7_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram62_run box27516_7_gram62_left_eq box27516_7_gram62_right_eq box27516_7_gram63_checked box27516_7_gram64_checked

private def box27516_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram61_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_7_gram65_run0 : Option (Grid 12) := box27516_7_gram65_run0Rows.map Grid.ofRows
private theorem box27516_7_gram65_run0_eq : (box27516_7_gram61_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_7_gram65_run0 := by decide +kernel

private theorem box27516_7_gram65_run : box27516_7_gram61_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_7_gram65_run0 :=
  box27516_7_gram65_run0_eq

def box27516_7_gram65 : Tree 12 := .close 1 0x9051
private theorem box27516_7_gram65_checked : box27516_7_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram65_run (by decide +kernel)

def box27516_7_gram61 : Tree 12 := .split 1 0x65b9 1 9 (153509212796437) box27516_7_gram62 box27516_7_gram65
private theorem box27516_7_gram61_checked : box27516_7_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram61_run box27516_7_gram61_left_eq box27516_7_gram61_right_eq box27516_7_gram62_checked box27516_7_gram65_checked

private theorem box27516_7_gram66_run : box27516_7_gram60_right.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram60_right :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram60_right

private def box27516_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram60_right 0 0 1 9 (167736528519519) false).map Grid.toRows)
private def box27516_7_gram66_left : Option (Grid 12) := box27516_7_gram66_leftRows.map Grid.ofRows
private theorem box27516_7_gram66_left_eq : splitChild? row27516Orientation.signs box27516_7_gram60_right 0 0 1 9 (167736528519519) false = box27516_7_gram66_left := by decide +kernel

private def box27516_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram60_right 0 0 1 9 (167736528519519) true).map Grid.toRows)
private def box27516_7_gram66_right : Option (Grid 12) := box27516_7_gram66_rightRows.map Grid.ofRows
private theorem box27516_7_gram66_right_eq : splitChild? row27516Orientation.signs box27516_7_gram60_right 0 0 1 9 (167736528519519) true = box27516_7_gram66_right := by decide +kernel

private def box27516_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031))).map Grid.toRows)
private def box27516_7_gram67_run0 : Option (Grid 12) := box27516_7_gram67_run0Rows.map Grid.ofRows
private theorem box27516_7_gram67_run0_eq : (box27516_7_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031)) = box27516_7_gram67_run0 := by decide +kernel

private theorem box27516_7_gram67_run : box27516_7_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031) = box27516_7_gram67_run0 :=
  box27516_7_gram67_run0_eq

private def box27516_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram67_run0 0 0 5 9 (-41883930853837) false).map Grid.toRows)
private def box27516_7_gram67_left : Option (Grid 12) := box27516_7_gram67_leftRows.map Grid.ofRows
private theorem box27516_7_gram67_left_eq : splitChild? row27516Orientation.signs box27516_7_gram67_run0 0 0 5 9 (-41883930853837) false = box27516_7_gram67_left := by decide +kernel

private def box27516_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram67_run0 0 0 5 9 (-41883930853837) true).map Grid.toRows)
private def box27516_7_gram67_right : Option (Grid 12) := box27516_7_gram67_rightRows.map Grid.ofRows
private theorem box27516_7_gram67_right_eq : splitChild? row27516Orientation.signs box27516_7_gram67_run0 0 0 5 9 (-41883930853837) true = box27516_7_gram67_right := by decide +kernel

private def box27516_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram67_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_7_gram68_run0 : Option (Grid 12) := box27516_7_gram68_run0Rows.map Grid.ofRows
private theorem box27516_7_gram68_run0_eq : (box27516_7_gram67_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_7_gram68_run0 := by decide +kernel

private theorem box27516_7_gram68_run : box27516_7_gram67_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_7_gram68_run0 :=
  box27516_7_gram68_run0_eq

private def box27516_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram68_run0 0 0 1 9 (148233107582290) false).map Grid.toRows)
private def box27516_7_gram68_left : Option (Grid 12) := box27516_7_gram68_leftRows.map Grid.ofRows
private theorem box27516_7_gram68_left_eq : splitChild? row27516Orientation.signs box27516_7_gram68_run0 0 0 1 9 (148233107582290) false = box27516_7_gram68_left := by decide +kernel

private def box27516_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram68_run0 0 0 1 9 (148233107582290) true).map Grid.toRows)
private def box27516_7_gram68_right : Option (Grid 12) := box27516_7_gram68_rightRows.map Grid.ofRows
private theorem box27516_7_gram68_right_eq : splitChild? row27516Orientation.signs box27516_7_gram68_run0 0 0 1 9 (148233107582290) true = box27516_7_gram68_right := by decide +kernel

private def box27516_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram68_left.bind (run row27516Orientation.signs 24 0x539885a787a587907590974075a870628741602187907190216097407640609480437062403176406094819343919031))).map Grid.toRows)
private def box27516_7_gram69_run0 : Option (Grid 12) := box27516_7_gram69_run0Rows.map Grid.ofRows
private theorem box27516_7_gram69_run0_eq : (box27516_7_gram68_left.bind (run row27516Orientation.signs 24 0x539885a787a587907590974075a870628741602187907190216097407640609480437062403176406094819343919031)) = box27516_7_gram69_run0 := by decide +kernel

private theorem box27516_7_gram69_run : box27516_7_gram68_left.bind (run row27516Orientation.signs 24 0x539885a787a587907590974075a870628741602187907190216097407640609480437062403176406094819343919031) = box27516_7_gram69_run0 :=
  box27516_7_gram69_run0_eq

def box27516_7_gram69 : Tree 12 := .close 24 0x539885a787a587907590974075a870628741602187907190216097407640609480437062403176406094819343919031
private theorem box27516_7_gram69_checked : box27516_7_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram69_run (by decide +kernel)

private def box27516_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram68_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031))).map Grid.toRows)
private def box27516_7_gram70_run0 : Option (Grid 12) := box27516_7_gram70_run0Rows.map Grid.ofRows
private theorem box27516_7_gram70_run0_eq : (box27516_7_gram68_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031)) = box27516_7_gram70_run0 := by decide +kernel

private theorem box27516_7_gram70_run : box27516_7_gram68_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031) = box27516_7_gram70_run0 :=
  box27516_7_gram70_run0_eq

def box27516_7_gram70 : Tree 12 := .close 8 0x6120609440818031819396b184919031
private theorem box27516_7_gram70_checked : box27516_7_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram70_run (by decide +kernel)

def box27516_7_gram68 : Tree 12 := .split 1 0x8593 1 9 (148233107582290) box27516_7_gram69 box27516_7_gram70
private theorem box27516_7_gram68_checked : box27516_7_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram68_run box27516_7_gram68_left_eq box27516_7_gram68_right_eq box27516_7_gram69_checked box27516_7_gram70_checked

private def box27516_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram67_right.bind (run row27516Orientation.signs 3 0x85b953b98593))).map Grid.toRows)
private def box27516_7_gram71_run0 : Option (Grid 12) := box27516_7_gram71_run0Rows.map Grid.ofRows
private theorem box27516_7_gram71_run0_eq : (box27516_7_gram67_right.bind (run row27516Orientation.signs 3 0x85b953b98593)) = box27516_7_gram71_run0 := by decide +kernel

private theorem box27516_7_gram71_run : box27516_7_gram67_right.bind (run row27516Orientation.signs 3 0x85b953b98593) = box27516_7_gram71_run0 :=
  box27516_7_gram71_run0_eq

private def box27516_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram71_run0 0 0 1 9 (148233107582290) false).map Grid.toRows)
private def box27516_7_gram71_left : Option (Grid 12) := box27516_7_gram71_leftRows.map Grid.ofRows
private theorem box27516_7_gram71_left_eq : splitChild? row27516Orientation.signs box27516_7_gram71_run0 0 0 1 9 (148233107582290) false = box27516_7_gram71_left := by decide +kernel

private def box27516_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram71_run0 0 0 1 9 (148233107582290) true).map Grid.toRows)
private def box27516_7_gram71_right : Option (Grid 12) := box27516_7_gram71_rightRows.map Grid.ofRows
private theorem box27516_7_gram71_right_eq : splitChild? row27516Orientation.signs box27516_7_gram71_run0 0 0 1 9 (148233107582290) true = box27516_7_gram71_right := by decide +kernel

private def box27516_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram71_left.bind (run row27516Orientation.signs 15 0x85a787a58541543187907590549075a88493819380435491439150919031))).map Grid.toRows)
private def box27516_7_gram72_run0 : Option (Grid 12) := box27516_7_gram72_run0Rows.map Grid.ofRows
private theorem box27516_7_gram72_run0_eq : (box27516_7_gram71_left.bind (run row27516Orientation.signs 15 0x85a787a58541543187907590549075a88493819380435491439150919031)) = box27516_7_gram72_run0 := by decide +kernel

private theorem box27516_7_gram72_run : box27516_7_gram71_left.bind (run row27516Orientation.signs 15 0x85a787a58541543187907590549075a88493819380435491439150919031) = box27516_7_gram72_run0 :=
  box27516_7_gram72_run0_eq

def box27516_7_gram72 : Tree 12 := .close 15 0x85a787a58541543187907590549075a88493819380435491439150919031
private theorem box27516_7_gram72_checked : box27516_7_gram72.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram72_run (by decide +kernel)

private def box27516_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram71_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031))).map Grid.toRows)
private def box27516_7_gram73_run0 : Option (Grid 12) := box27516_7_gram73_run0Rows.map Grid.ofRows
private theorem box27516_7_gram73_run0_eq : (box27516_7_gram71_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031)) = box27516_7_gram73_run0 := by decide +kernel

private theorem box27516_7_gram73_run : box27516_7_gram71_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031) = box27516_7_gram73_run0 :=
  box27516_7_gram73_run0_eq

def box27516_7_gram73 : Tree 12 := .close 8 0x6120609440818031819396b184919031
private theorem box27516_7_gram73_checked : box27516_7_gram73.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram73_run (by decide +kernel)

def box27516_7_gram71 : Tree 12 := .split 3 0x85b953b98593 1 9 (148233107582290) box27516_7_gram72 box27516_7_gram73
private theorem box27516_7_gram71_checked : box27516_7_gram71.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram71_run box27516_7_gram71_left_eq box27516_7_gram71_right_eq box27516_7_gram72_checked box27516_7_gram73_checked

def box27516_7_gram67 : Tree 12 := .split 11 0x87907062764060944031438181938043439180919031 5 9 (-41883930853837) box27516_7_gram68 box27516_7_gram71
private theorem box27516_7_gram67_checked : box27516_7_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram66_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram67_run box27516_7_gram67_left_eq box27516_7_gram67_right_eq box27516_7_gram68_checked box27516_7_gram71_checked

private def box27516_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram66_right.bind (run row27516Orientation.signs 23 0x321021b621b332b1b26121606120b210321060944081b031803184902160b19381938093804396b14391b0919031))).map Grid.toRows)
private def box27516_7_gram74_run0 : Option (Grid 12) := box27516_7_gram74_run0Rows.map Grid.ofRows
private theorem box27516_7_gram74_run0_eq : (box27516_7_gram66_right.bind (run row27516Orientation.signs 23 0x321021b621b332b1b26121606120b210321060944081b031803184902160b19381938093804396b14391b0919031)) = box27516_7_gram74_run0 := by decide +kernel

private theorem box27516_7_gram74_run : box27516_7_gram66_right.bind (run row27516Orientation.signs 23 0x321021b621b332b1b26121606120b210321060944081b031803184902160b19381938093804396b14391b0919031) = box27516_7_gram74_run0 :=
  box27516_7_gram74_run0_eq

def box27516_7_gram74 : Tree 12 := .close 23 0x321021b621b332b1b26121606120b210321060944081b031803184902160b19381938093804396b14391b0919031
private theorem box27516_7_gram74_checked : box27516_7_gram74.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram74_run (by decide +kernel)

def box27516_7_gram66 : Tree 12 := .split 0 0x0 1 9 (167736528519519) box27516_7_gram67 box27516_7_gram74
private theorem box27516_7_gram66_checked : box27516_7_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram66_run box27516_7_gram66_left_eq box27516_7_gram66_right_eq box27516_7_gram67_checked box27516_7_gram74_checked

def box27516_7_gram60 : Tree 12 := .split 1 0x96b1 5 9 (-62621260234894) box27516_7_gram61 box27516_7_gram66
theorem box27516_7_gram60_checked : box27516_7_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram60_run box27516_7_gram60_left_eq box27516_7_gram60_right_eq box27516_7_gram61_checked box27516_7_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
