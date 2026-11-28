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
private theorem box17503_8_gram600_run : box17503_8_gram599_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram599_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram599_left

private def box17503_8_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram599_left 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram600_left : Option (Grid 11) := box17503_8_gram600_leftRows.map Grid.ofRows
private theorem box17503_8_gram600_left_eq : splitChild? row17503Orientation.signs box17503_8_gram599_left 0 0 8 10 (-122349429750259) false = box17503_8_gram600_left := by decide +kernel

private def box17503_8_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram599_left 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram600_right : Option (Grid 11) := box17503_8_gram600_rightRows.map Grid.ofRows
private theorem box17503_8_gram600_right_eq : splitChild? row17503Orientation.signs box17503_8_gram599_left 0 0 8 10 (-122349429750259) true = box17503_8_gram600_right := by decide +kernel

private def box17503_8_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram600_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_8_gram601_run0 : Option (Grid 11) := box17503_8_gram601_run0Rows.map Grid.ofRows
private theorem box17503_8_gram601_run0_eq : (box17503_8_gram600_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_8_gram601_run0 := by decide +kernel

private theorem box17503_8_gram601_run : box17503_8_gram600_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_8_gram601_run0 :=
  box17503_8_gram601_run0_eq

private def box17503_8_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram601_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram601_left : Option (Grid 11) := box17503_8_gram601_leftRows.map Grid.ofRows
private theorem box17503_8_gram601_left_eq : splitChild? row17503Orientation.signs box17503_8_gram601_run0 0 0 1 8 (124662301298082) false = box17503_8_gram601_left := by decide +kernel

private def box17503_8_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram601_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram601_right : Option (Grid 11) := box17503_8_gram601_rightRows.map Grid.ofRows
private theorem box17503_8_gram601_right_eq : splitChild? row17503Orientation.signs box17503_8_gram601_run0 0 0 1 8 (124662301298082) true = box17503_8_gram601_right := by decide +kernel

private def box17503_8_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram601_left.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_8_gram602_run0 : Option (Grid 11) := box17503_8_gram602_run0Rows.map Grid.ofRows
private theorem box17503_8_gram602_run0_eq : (box17503_8_gram601_left.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_8_gram602_run0 := by decide +kernel

private theorem box17503_8_gram602_run : box17503_8_gram601_left.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_8_gram602_run0 :=
  box17503_8_gram602_run0_eq

private def box17503_8_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram602_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram602_left : Option (Grid 11) := box17503_8_gram602_leftRows.map Grid.ofRows
private theorem box17503_8_gram602_left_eq : splitChild? row17503Orientation.signs box17503_8_gram602_run0 0 0 1 10 (109726581454583) false = box17503_8_gram602_left := by decide +kernel

private def box17503_8_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram602_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram602_right : Option (Grid 11) := box17503_8_gram602_rightRows.map Grid.ofRows
private theorem box17503_8_gram602_right_eq : splitChild? row17503Orientation.signs box17503_8_gram602_run0 0 0 1 10 (109726581454583) true = box17503_8_gram602_right := by decide +kernel

private def box17503_8_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram602_left.bind (run row17503Orientation.signs 4 0x9041408184a1a081))).map Grid.toRows)
private def box17503_8_gram603_run0 : Option (Grid 11) := box17503_8_gram603_run0Rows.map Grid.ofRows
private theorem box17503_8_gram603_run0_eq : (box17503_8_gram602_left.bind (run row17503Orientation.signs 4 0x9041408184a1a081)) = box17503_8_gram603_run0 := by decide +kernel

private theorem box17503_8_gram603_run : box17503_8_gram602_left.bind (run row17503Orientation.signs 4 0x9041408184a1a081) = box17503_8_gram603_run0 :=
  box17503_8_gram603_run0_eq

private def box17503_8_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram603_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram603_left : Option (Grid 11) := box17503_8_gram603_leftRows.map Grid.ofRows
private theorem box17503_8_gram603_left_eq : splitChild? row17503Orientation.signs box17503_8_gram603_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram603_left := by decide +kernel

private def box17503_8_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram603_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram603_right : Option (Grid 11) := box17503_8_gram603_rightRows.map Grid.ofRows
private theorem box17503_8_gram603_right_eq : splitChild? row17503Orientation.signs box17503_8_gram603_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram603_right := by decide +kernel

private def box17503_8_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram603_left.bind (run row17503Orientation.signs 8 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a882a59384918487a1a3814381a08184a0))).map Grid.toRows)
private def box17503_8_gram604_run0 : Option (Grid 11) := box17503_8_gram604_run0Rows.map Grid.ofRows
private theorem box17503_8_gram604_run0_eq : (box17503_8_gram603_left.bind (run row17503Orientation.signs 8 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a882a59384918487a1a3814381a08184a0)) = box17503_8_gram604_run0 := by decide +kernel

private def box17503_8_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram604_run0.bind (run row17503Orientation.signs 8 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a8))).map Grid.toRows)
private def box17503_8_gram604_run8 : Option (Grid 11) := box17503_8_gram604_run8Rows.map Grid.ofRows
private theorem box17503_8_gram604_run8_eq : (box17503_8_gram604_run0.bind (run row17503Orientation.signs 8 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a8)) = box17503_8_gram604_run8 := by decide +kernel

private def box17503_8_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram604_run8.bind (run row17503Orientation.signs 8 0x7251918495439062605275a154a190a1))).map Grid.toRows)
private def box17503_8_gram604_run16 : Option (Grid 11) := box17503_8_gram604_run16Rows.map Grid.ofRows
private theorem box17503_8_gram604_run16_eq : (box17503_8_gram604_run8.bind (run row17503Orientation.signs 8 0x7251918495439062605275a154a190a1)) = box17503_8_gram604_run16 := by decide +kernel

private theorem box17503_8_gram604_run : box17503_8_gram603_left.bind (run row17503Orientation.signs 24 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a882a59384918487a1a3814381a08184a0) = box17503_8_gram604_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a882a59384918487a1a3814381a08184a0 box17503_8_gram604_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a8 box17503_8_gram604_run8_eq (box17503_8_gram604_run16_eq))

private def box17503_8_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram604_run16 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram604_left : Option (Grid 11) := box17503_8_gram604_leftRows.map Grid.ofRows
private theorem box17503_8_gram604_left_eq : splitChild? row17503Orientation.signs box17503_8_gram604_run16 0 0 1 8 (112424931593711) false = box17503_8_gram604_left := by decide +kernel

private def box17503_8_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram604_run16 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram604_right : Option (Grid 11) := box17503_8_gram604_rightRows.map Grid.ofRows
private theorem box17503_8_gram604_right_eq : splitChild? row17503Orientation.signs box17503_8_gram604_run16 0 0 1 8 (112424931593711) true = box17503_8_gram604_right := by decide +kernel

private def box17503_8_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram604_left.bind (run row17503Orientation.signs 8 0x809490a2a082905284a192a1a281a08140818271a251a9802180))).map Grid.toRows)
private def box17503_8_gram605_run0 : Option (Grid 11) := box17503_8_gram605_run0Rows.map Grid.ofRows
private theorem box17503_8_gram605_run0_eq : (box17503_8_gram604_left.bind (run row17503Orientation.signs 8 0x809490a2a082905284a192a1a281a08140818271a251a9802180)) = box17503_8_gram605_run0 := by decide +kernel

private def box17503_8_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram605_run0.bind (run row17503Orientation.signs 5 0x809490a2a082905284a1))).map Grid.toRows)
private def box17503_8_gram605_run8 : Option (Grid 11) := box17503_8_gram605_run8Rows.map Grid.ofRows
private theorem box17503_8_gram605_run8_eq : (box17503_8_gram605_run0.bind (run row17503Orientation.signs 5 0x809490a2a082905284a1)) = box17503_8_gram605_run8 := by decide +kernel

private theorem box17503_8_gram605_run : box17503_8_gram604_left.bind (run row17503Orientation.signs 13 0x809490a2a082905284a192a1a281a08140818271a251a9802180) = box17503_8_gram605_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a2a082905284a192a1a281a08140818271a251a9802180 box17503_8_gram605_run0_eq (box17503_8_gram605_run8_eq)

def box17503_8_gram605 : Tree 11 := .close 13 0x809490a2a082905284a192a1a281a08140818271a251a9802180
private theorem box17503_8_gram605_checked : box17503_8_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram604_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram605_run (by decide +kernel)

private def box17503_8_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram604_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25184a082a0a980218051a89276908484a19781a08140818031))).map Grid.toRows)
private def box17503_8_gram606_run0 : Option (Grid 11) := box17503_8_gram606_run0Rows.map Grid.ofRows
private theorem box17503_8_gram606_run0_eq : (box17503_8_gram604_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25184a082a0a980218051a89276908484a19781a08140818031)) = box17503_8_gram606_run0 := by decide +kernel

private def box17503_8_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram606_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25184a082a0a9802180))).map Grid.toRows)
private def box17503_8_gram606_run8 : Option (Grid 11) := box17503_8_gram606_run8Rows.map Grid.ofRows
private theorem box17503_8_gram606_run8_eq : (box17503_8_gram606_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25184a082a0a9802180)) = box17503_8_gram606_run8 := by decide +kernel

private def box17503_8_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram606_run8.bind (run row17503Orientation.signs 3 0x809490a2a082))).map Grid.toRows)
private def box17503_8_gram606_run16 : Option (Grid 11) := box17503_8_gram606_run16Rows.map Grid.ofRows
private theorem box17503_8_gram606_run16_eq : (box17503_8_gram606_run8.bind (run row17503Orientation.signs 3 0x809490a2a082)) = box17503_8_gram606_run16 := by decide +kernel

private theorem box17503_8_gram606_run : box17503_8_gram604_right.bind (run row17503Orientation.signs 19 0x809490a2a082905292a14081a25184a082a0a980218051a89276908484a19781a08140818031) = box17503_8_gram606_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2a082905292a14081a25184a082a0a980218051a89276908484a19781a08140818031 box17503_8_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2a082905292a14081a25184a082a0a9802180 box17503_8_gram606_run8_eq (box17503_8_gram606_run16_eq))

def box17503_8_gram606 : Tree 11 := .close 19 0x809490a2a082905292a14081a25184a082a0a980218051a89276908484a19781a08140818031
private theorem box17503_8_gram606_checked : box17503_8_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram604_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram606_run (by decide +kernel)

def box17503_8_gram604 : Tree 11 := .split 24 0x7251918495439062605275a154a190a1a251903184a0a98075a853a851a850a882a59384918487a1a3814381a08184a0 1 8 (112424931593711) box17503_8_gram605 box17503_8_gram606
private theorem box17503_8_gram604_checked : box17503_8_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram603_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram604_run box17503_8_gram604_left_eq box17503_8_gram604_right_eq box17503_8_gram605_checked box17503_8_gram606_checked

private def box17503_8_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram603_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a850a89184718387a184a1a381a08184a0))).map Grid.toRows)
private def box17503_8_gram607_run0 : Option (Grid 11) := box17503_8_gram607_run0Rows.map Grid.ofRows
private theorem box17503_8_gram607_run0_eq : (box17503_8_gram603_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a850a89184718387a184a1a381a08184a0)) = box17503_8_gram607_run0 := by decide +kernel

private def box17503_8_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram607_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a8))).map Grid.toRows)
private def box17503_8_gram607_run8 : Option (Grid 11) := box17503_8_gram607_run8Rows.map Grid.ofRows
private theorem box17503_8_gram607_run8_eq : (box17503_8_gram607_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a8)) = box17503_8_gram607_run8 := by decide +kernel

private def box17503_8_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram607_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a981978184a082a02150))).map Grid.toRows)
private def box17503_8_gram607_run16 : Option (Grid 11) := box17503_8_gram607_run16Rows.map Grid.ofRows
private theorem box17503_8_gram607_run16_eq : (box17503_8_gram607_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a981978184a082a02150)) = box17503_8_gram607_run16 := by decide +kernel

private def box17503_8_gram607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram607_run16.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_8_gram607_run24 : Option (Grid 11) := box17503_8_gram607_run24Rows.map Grid.ofRows
private theorem box17503_8_gram607_run24_eq : (box17503_8_gram607_run16.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_8_gram607_run24 := by decide +kernel

private theorem box17503_8_gram607_run : box17503_8_gram603_right.bind (run row17503Orientation.signs 28 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a850a89184718387a184a1a381a08184a0) = box17503_8_gram607_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a850a89184718387a184a1a381a08184a0 box17503_8_gram607_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a8 box17503_8_gram607_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a89276a28572859184a981978184a082a02150 box17503_8_gram607_run16_eq (box17503_8_gram607_run24_eq)))

def box17503_8_gram607 : Tree 11 := .close 28 0x321021a932a89276a28572859184a981978184a082a0215050a275a14081a371a251873175a851a850a89184718387a184a1a381a08184a0
private theorem box17503_8_gram607_checked : box17503_8_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram607_run (by decide +kernel)

def box17503_8_gram603 : Tree 11 := .split 4 0x9041408184a1a081 8 10 (-134972278045934) box17503_8_gram604 box17503_8_gram607
private theorem box17503_8_gram603_checked : box17503_8_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram602_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram603_run box17503_8_gram603_left_eq box17503_8_gram603_right_eq box17503_8_gram604_checked box17503_8_gram607_checked

private def box17503_8_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram602_right.bind (run row17503Orientation.signs 5 0x9041408191a451a484a1))).map Grid.toRows)
private def box17503_8_gram608_run0 : Option (Grid 11) := box17503_8_gram608_run0Rows.map Grid.ofRows
private theorem box17503_8_gram608_run0_eq : (box17503_8_gram602_right.bind (run row17503Orientation.signs 5 0x9041408191a451a484a1)) = box17503_8_gram608_run0 := by decide +kernel

private theorem box17503_8_gram608_run : box17503_8_gram602_right.bind (run row17503Orientation.signs 5 0x9041408191a451a484a1) = box17503_8_gram608_run0 :=
  box17503_8_gram608_run0_eq

private def box17503_8_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram608_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram608_left : Option (Grid 11) := box17503_8_gram608_leftRows.map Grid.ofRows
private theorem box17503_8_gram608_left_eq : splitChild? row17503Orientation.signs box17503_8_gram608_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram608_left := by decide +kernel

private def box17503_8_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram608_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram608_right : Option (Grid 11) := box17503_8_gram608_rightRows.map Grid.ofRows
private theorem box17503_8_gram608_right_eq : splitChild? row17503Orientation.signs box17503_8_gram608_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram608_right := by decide +kernel

private def box17503_8_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram608_left.bind (run row17503Orientation.signs 8 0x90a1a9809184605284a051a850a882a5a081))).map Grid.toRows)
private def box17503_8_gram609_run0 : Option (Grid 11) := box17503_8_gram609_run0Rows.map Grid.ofRows
private theorem box17503_8_gram609_run0_eq : (box17503_8_gram608_left.bind (run row17503Orientation.signs 8 0x90a1a9809184605284a051a850a882a5a081)) = box17503_8_gram609_run0 := by decide +kernel

private def box17503_8_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram609_run0.bind (run row17503Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box17503_8_gram609_run8 : Option (Grid 11) := box17503_8_gram609_run8Rows.map Grid.ofRows
private theorem box17503_8_gram609_run8_eq : (box17503_8_gram609_run0.bind (run row17503Orientation.signs 1 0x90a1)) = box17503_8_gram609_run8 := by decide +kernel

private theorem box17503_8_gram609_run : box17503_8_gram608_left.bind (run row17503Orientation.signs 9 0x90a1a9809184605284a051a850a882a5a081) = box17503_8_gram609_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90a1a9809184605284a051a850a882a5a081 box17503_8_gram609_run0_eq (box17503_8_gram609_run8_eq)

private def box17503_8_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram609_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram609_left : Option (Grid 11) := box17503_8_gram609_leftRows.map Grid.ofRows
private theorem box17503_8_gram609_left_eq : splitChild? row17503Orientation.signs box17503_8_gram609_run8 0 0 1 8 (112424931593711) false = box17503_8_gram609_left := by decide +kernel

private def box17503_8_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram609_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram609_right : Option (Grid 11) := box17503_8_gram609_rightRows.map Grid.ofRows
private theorem box17503_8_gram609_right_eq : splitChild? row17503Orientation.signs box17503_8_gram609_run8 0 0 1 8 (112424931593711) true = box17503_8_gram609_right := by decide +kernel

private def box17503_8_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram609_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a28591849084a08284a182a1a081a25180312180))).map Grid.toRows)
private def box17503_8_gram610_run0 : Option (Grid 11) := box17503_8_gram610_run0Rows.map Grid.ofRows
private theorem box17503_8_gram610_run0_eq : (box17503_8_gram609_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a28591849084a08284a182a1a081a25180312180)) = box17503_8_gram610_run0 := by decide +kernel

private def box17503_8_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram610_run0.bind (run row17503Orientation.signs 5 0xa92121a0a980a2859184))).map Grid.toRows)
private def box17503_8_gram610_run8 : Option (Grid 11) := box17503_8_gram610_run8Rows.map Grid.ofRows
private theorem box17503_8_gram610_run8_eq : (box17503_8_gram610_run0.bind (run row17503Orientation.signs 5 0xa92121a0a980a2859184)) = box17503_8_gram610_run8 := by decide +kernel

private theorem box17503_8_gram610_run : box17503_8_gram609_left.bind (run row17503Orientation.signs 13 0xa92121a0a980a28591849084a08284a182a1a081a25180312180) = box17503_8_gram610_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa92121a0a980a28591849084a08284a182a1a081a25180312180 box17503_8_gram610_run0_eq (box17503_8_gram610_run8_eq)

def box17503_8_gram610 : Tree 11 := .close 13 0xa92121a0a980a28591849084a08284a182a1a081a25180312180
private theorem box17503_8_gram610_checked : box17503_8_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram609_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram610_run (by decide +kernel)

private def box17503_8_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram609_right.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25142a06480218084a1a0818031))).map Grid.toRows)
private def box17503_8_gram611_run0 : Option (Grid 11) := box17503_8_gram611_run0Rows.map Grid.ofRows
private theorem box17503_8_gram611_run0_eq : (box17503_8_gram609_right.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25142a06480218084a1a0818031)) = box17503_8_gram611_run0 := by decide +kernel

private def box17503_8_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram611_run0.bind (run row17503Orientation.signs 4 0x8420429692a142a1))).map Grid.toRows)
private def box17503_8_gram611_run8 : Option (Grid 11) := box17503_8_gram611_run8Rows.map Grid.ofRows
private theorem box17503_8_gram611_run8_eq : (box17503_8_gram611_run0.bind (run row17503Orientation.signs 4 0x8420429692a142a1)) = box17503_8_gram611_run8 := by decide +kernel

private theorem box17503_8_gram611_run : box17503_8_gram609_right.bind (run row17503Orientation.signs 12 0x8420429692a142a14081a25142a06480218084a1a0818031) = box17503_8_gram611_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8420429692a142a14081a25142a06480218084a1a0818031 box17503_8_gram611_run0_eq (box17503_8_gram611_run8_eq)

def box17503_8_gram611 : Tree 11 := .close 12 0x8420429692a142a14081a25142a06480218084a1a0818031
private theorem box17503_8_gram611_checked : box17503_8_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram609_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram611_run (by decide +kernel)

def box17503_8_gram609 : Tree 11 := .split 9 0x90a1a9809184605284a051a850a882a5a081 1 8 (112424931593711) box17503_8_gram610 box17503_8_gram611
private theorem box17503_8_gram609_checked : box17503_8_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram608_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram609_run box17503_8_gram609_left_eq box17503_8_gram609_right_eq box17503_8_gram610_checked box17503_8_gram611_checked

private def box17503_8_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram608_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081a25184a053a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_8_gram612_run0 : Option (Grid 11) := box17503_8_gram612_run0Rows.map Grid.ofRows
private theorem box17503_8_gram612_run0_eq : (box17503_8_gram608_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081a25184a053a851a850a884a1a381a081)) = box17503_8_gram612_run0 := by decide +kernel

private def box17503_8_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram612_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081))).map Grid.toRows)
private def box17503_8_gram612_run8 : Option (Grid 11) := box17503_8_gram612_run8Rows.map Grid.ofRows
private theorem box17503_8_gram612_run8_eq : (box17503_8_gram612_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081)) = box17503_8_gram612_run8 := by decide +kernel

private def box17503_8_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram612_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0))).map Grid.toRows)
private def box17503_8_gram612_run16 : Option (Grid 11) := box17503_8_gram612_run16Rows.map Grid.ofRows
private theorem box17503_8_gram612_run16_eq : (box17503_8_gram612_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0)) = box17503_8_gram612_run16 := by decide +kernel

private def box17503_8_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram612_run16.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a980))).map Grid.toRows)
private def box17503_8_gram612_run24 : Option (Grid 11) := box17503_8_gram612_run24Rows.map Grid.ofRows
private theorem box17503_8_gram612_run24_eq : (box17503_8_gram612_run16.bind (run row17503Orientation.signs 8 0x809490a2a082905292a184a082a0a980)) = box17503_8_gram612_run24 := by decide +kernel

private theorem box17503_8_gram612_run : box17503_8_gram608_right.bind (run row17503Orientation.signs 32 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081a25184a053a851a850a884a1a381a081) = box17503_8_gram612_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081a25184a053a851a850a884a1a381a081 box17503_8_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081 box17503_8_gram612_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0 box17503_8_gram612_run16_eq (box17503_8_gram612_run24_eq)))

def box17503_8_gram612 : Tree 11 := .close 32 0x809490a2a082905292a184a082a0a9802180213032a8a2854081904184a082a0918495439062605254a1938143814081a25184a053a851a850a884a1a381a081
private theorem box17503_8_gram612_checked : box17503_8_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram608_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram612_run (by decide +kernel)

def box17503_8_gram608 : Tree 11 := .split 5 0x9041408191a451a484a1 8 10 (-134972278045934) box17503_8_gram609 box17503_8_gram612
private theorem box17503_8_gram608_checked : box17503_8_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram602_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram608_run box17503_8_gram608_left_eq box17503_8_gram608_right_eq box17503_8_gram609_checked box17503_8_gram612_checked

def box17503_8_gram602 : Tree 11 := .split 3 0xa04140818031 1 10 (109726581454583) box17503_8_gram603 box17503_8_gram608
private theorem box17503_8_gram602_checked : box17503_8_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram601_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram602_run box17503_8_gram602_left_eq box17503_8_gram602_right_eq box17503_8_gram603_checked box17503_8_gram608_checked

private def box17503_8_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram601_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram613_run0 : Option (Grid 11) := box17503_8_gram613_run0Rows.map Grid.ofRows
private theorem box17503_8_gram613_run0_eq : (box17503_8_gram601_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram613_run0 := by decide +kernel

private theorem box17503_8_gram613_run : box17503_8_gram601_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram613_run0 :=
  box17503_8_gram613_run0_eq

private def box17503_8_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram613_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram613_left : Option (Grid 11) := box17503_8_gram613_leftRows.map Grid.ofRows
private theorem box17503_8_gram613_left_eq : splitChild? row17503Orientation.signs box17503_8_gram613_run0 0 0 1 10 (109726581454583) false = box17503_8_gram613_left := by decide +kernel

private def box17503_8_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram613_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram613_right : Option (Grid 11) := box17503_8_gram613_rightRows.map Grid.ofRows
private theorem box17503_8_gram613_right_eq : splitChild? row17503Orientation.signs box17503_8_gram613_run0 0 0 1 10 (109726581454583) true = box17503_8_gram613_right := by decide +kernel

private theorem box17503_8_gram614_run : box17503_8_gram613_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram613_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram613_left

private def box17503_8_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram613_left 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram614_left : Option (Grid 11) := box17503_8_gram614_leftRows.map Grid.ofRows
private theorem box17503_8_gram614_left_eq : splitChild? row17503Orientation.signs box17503_8_gram613_left 0 0 8 10 (-134972278045934) false = box17503_8_gram614_left := by decide +kernel

private def box17503_8_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram613_left 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram614_right : Option (Grid 11) := box17503_8_gram614_rightRows.map Grid.ofRows
private theorem box17503_8_gram614_right_eq : splitChild? row17503Orientation.signs box17503_8_gram613_left 0 0 8 10 (-134972278045934) true = box17503_8_gram614_right := by decide +kernel

private def box17503_8_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram614_left.bind (run row17503Orientation.signs 7 0x90839381a03191a882a5a285a381))).map Grid.toRows)
private def box17503_8_gram615_run0 : Option (Grid 11) := box17503_8_gram615_run0Rows.map Grid.ofRows
private theorem box17503_8_gram615_run0_eq : (box17503_8_gram614_left.bind (run row17503Orientation.signs 7 0x90839381a03191a882a5a285a381)) = box17503_8_gram615_run0 := by decide +kernel

private theorem box17503_8_gram615_run : box17503_8_gram614_left.bind (run row17503Orientation.signs 7 0x90839381a03191a882a5a285a381) = box17503_8_gram615_run0 :=
  box17503_8_gram615_run0_eq

private def box17503_8_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram615_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram615_left : Option (Grid 11) := box17503_8_gram615_leftRows.map Grid.ofRows
private theorem box17503_8_gram615_left_eq : splitChild? row17503Orientation.signs box17503_8_gram615_run0 0 0 1 8 (136899671002453) false = box17503_8_gram615_left := by decide +kernel

private def box17503_8_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram615_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram615_right : Option (Grid 11) := box17503_8_gram615_rightRows.map Grid.ofRows
private theorem box17503_8_gram615_right_eq : splitChild? row17503Orientation.signs box17503_8_gram615_run0 0 0 1 8 (136899671002453) true = box17503_8_gram615_right := by decide +kernel

private def box17503_8_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram615_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_8_gram616_run0 : Option (Grid 11) := box17503_8_gram616_run0Rows.map Grid.ofRows
private theorem box17503_8_gram616_run0_eq : (box17503_8_gram615_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a140a1a981a0818031)) = box17503_8_gram616_run0 := by decide +kernel

private def box17503_8_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram616_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8))).map Grid.toRows)
private def box17503_8_gram616_run8 : Option (Grid 11) := box17503_8_gram616_run8Rows.map Grid.ofRows
private theorem box17503_8_gram616_run8_eq : (box17503_8_gram616_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8)) = box17503_8_gram616_run8 := by decide +kernel

private def box17503_8_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram616_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_8_gram616_run16 : Option (Grid 11) := box17503_8_gram616_run16Rows.map Grid.ofRows
private theorem box17503_8_gram616_run16_eq : (box17503_8_gram616_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_8_gram616_run16 := by decide +kernel

private theorem box17503_8_gram616_run : box17503_8_gram615_left.bind (run row17503Orientation.signs 20 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a140a1a981a0818031) = box17503_8_gram616_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a140a1a981a0818031 box17503_8_gram616_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a1a25182a0a9802180215051a850a8 box17503_8_gram616_run8_eq (box17503_8_gram616_run16_eq))

def box17503_8_gram616 : Tree 11 := .close 20 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a140a1a981a0818031
private theorem box17503_8_gram616_checked : box17503_8_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram615_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram616_run (by decide +kernel)

private def box17503_8_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram615_right.bind (run row17503Orientation.signs 8 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a887a184a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram617_run0 : Option (Grid 11) := box17503_8_gram617_run0Rows.map Grid.ofRows
private theorem box17503_8_gram617_run0_eq : (box17503_8_gram615_right.bind (run row17503Orientation.signs 8 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a887a184a190a140a1a981a381a0818031)) = box17503_8_gram617_run0 := by decide +kernel

private def box17503_8_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram617_run0.bind (run row17503Orientation.signs 8 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a8))).map Grid.toRows)
private def box17503_8_gram617_run8 : Option (Grid 11) := box17503_8_gram617_run8Rows.map Grid.ofRows
private theorem box17503_8_gram617_run8_eq : (box17503_8_gram617_run0.bind (run row17503Orientation.signs 8 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a8)) = box17503_8_gram617_run8 := by decide +kernel

private def box17503_8_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram617_run8.bind (run row17503Orientation.signs 8 0x4296927697a192a172a142a142a0a9806480))).map Grid.toRows)
private def box17503_8_gram617_run16 : Option (Grid 11) := box17503_8_gram617_run16Rows.map Grid.ofRows
private theorem box17503_8_gram617_run16_eq : (box17503_8_gram617_run8.bind (run row17503Orientation.signs 8 0x4296927697a192a172a142a142a0a9806480)) = box17503_8_gram617_run16 := by decide +kernel

private def box17503_8_gram617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram617_run16.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_8_gram617_run24 : Option (Grid 11) := box17503_8_gram617_run24Rows.map Grid.ofRows
private theorem box17503_8_gram617_run24_eq : (box17503_8_gram617_run16.bind (run row17503Orientation.signs 1 0x4296)) = box17503_8_gram617_run24 := by decide +kernel

private theorem box17503_8_gram617_run : box17503_8_gram615_right.bind (run row17503Orientation.signs 25 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a887a184a190a140a1a981a381a0818031) = box17503_8_gram617_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a887a184a190a140a1a981a381a0818031 box17503_8_gram617_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a8 box17503_8_gram617_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927697a192a172a142a142a0a9806480 box17503_8_gram617_run16_eq (box17503_8_gram617_run24_eq)))

def box17503_8_gram617 : Tree 11 := .close 25 0x4296927697a192a172a142a142a0a9806480213032a8a28571836052908182a050a887a184a190a140a1a981a381a0818031
private theorem box17503_8_gram617_checked : box17503_8_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram615_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram617_run (by decide +kernel)

def box17503_8_gram615 : Tree 11 := .split 7 0x90839381a03191a882a5a285a381 1 8 (136899671002453) box17503_8_gram616 box17503_8_gram617
private theorem box17503_8_gram615_checked : box17503_8_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram614_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram615_run box17503_8_gram615_left_eq box17503_8_gram615_right_eq box17503_8_gram616_checked box17503_8_gram617_checked

private def box17503_8_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram614_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_8_gram618_run0 : Option (Grid 11) := box17503_8_gram618_run0Rows.map Grid.ofRows
private theorem box17503_8_gram618_run0_eq : (box17503_8_gram614_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_8_gram618_run0 := by decide +kernel

private theorem box17503_8_gram618_run : box17503_8_gram614_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_8_gram618_run0 :=
  box17503_8_gram618_run0_eq

private def box17503_8_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram618_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram618_left : Option (Grid 11) := box17503_8_gram618_leftRows.map Grid.ofRows
private theorem box17503_8_gram618_left_eq : splitChild? row17503Orientation.signs box17503_8_gram618_run0 0 0 1 8 (136899671002453) false = box17503_8_gram618_left := by decide +kernel

private def box17503_8_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram618_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram618_right : Option (Grid 11) := box17503_8_gram618_rightRows.map Grid.ofRows
private theorem box17503_8_gram618_right_eq : splitChild? row17503Orientation.signs box17503_8_gram618_run0 0 0 1 8 (136899671002453) true = box17503_8_gram618_right := by decide +kernel

private def box17503_8_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram618_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a981a25182a0215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram619_run0 : Option (Grid 11) := box17503_8_gram619_run0Rows.map Grid.ofRows
private theorem box17503_8_gram619_run0_eq : (box17503_8_gram618_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a981a25182a0215051a850a8918484a1a0818031)) = box17503_8_gram619_run0 := by decide +kernel

private def box17503_8_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram619_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a981a251))).map Grid.toRows)
private def box17503_8_gram619_run8 : Option (Grid 11) := box17503_8_gram619_run8Rows.map Grid.ofRows
private theorem box17503_8_gram619_run8_eq : (box17503_8_gram619_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a981a251)) = box17503_8_gram619_run8 := by decide +kernel

private theorem box17503_8_gram619_run : box17503_8_gram618_left.bind (run row17503Orientation.signs 15 0x21a77296a28597a192a1a981a25182a0215051a850a8918484a1a0818031) = box17503_8_gram619_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28597a192a1a981a25182a0215051a850a8918484a1a0818031 box17503_8_gram619_run0_eq (box17503_8_gram619_run8_eq)

def box17503_8_gram619 : Tree 11 := .close 15 0x21a77296a28597a192a1a981a25182a0215051a850a8918484a1a0818031
private theorem box17503_8_gram619_checked : box17503_8_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram618_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram619_run (by decide +kernel)

private def box17503_8_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram618_right.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a1903182a0918484a140a1a9819381a0818031))).map Grid.toRows)
private def box17503_8_gram620_run0 : Option (Grid 11) := box17503_8_gram620_run0Rows.map Grid.ofRows
private theorem box17503_8_gram620_run0_eq : (box17503_8_gram618_right.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a1903182a0918484a140a1a9819381a0818031)) = box17503_8_gram620_run0 := by decide +kernel

private def box17503_8_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram620_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a19031))).map Grid.toRows)
private def box17503_8_gram620_run8 : Option (Grid 11) := box17503_8_gram620_run8Rows.map Grid.ofRows
private theorem box17503_8_gram620_run8_eq : (box17503_8_gram620_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a19031)) = box17503_8_gram620_run8 := by decide +kernel

private def box17503_8_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram620_run8.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_8_gram620_run16 : Option (Grid 11) := box17503_8_gram620_run16Rows.map Grid.ofRows
private theorem box17503_8_gram620_run16_eq : (box17503_8_gram620_run8.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_8_gram620_run16 := by decide +kernel

private theorem box17503_8_gram620_run : box17503_8_gram618_right.bind (run row17503Orientation.signs 18 0x927697a192a172a121a0a980a285908490a1903182a0918484a140a1a9819381a0818031) = box17503_8_gram620_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a121a0a980a285908490a1903182a0918484a140a1a9819381a0818031 box17503_8_gram620_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a121a0a980a285908490a19031 box17503_8_gram620_run8_eq (box17503_8_gram620_run16_eq))

def box17503_8_gram620 : Tree 11 := .close 18 0x927697a192a172a121a0a980a285908490a1903182a0918484a140a1a9819381a0818031
private theorem box17503_8_gram620_checked : box17503_8_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram618_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram620_run (by decide +kernel)

def box17503_8_gram618 : Tree 11 := .split 2 0xa083a381 1 8 (136899671002453) box17503_8_gram619 box17503_8_gram620
private theorem box17503_8_gram618_checked : box17503_8_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram614_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram618_run box17503_8_gram618_left_eq box17503_8_gram618_right_eq box17503_8_gram619_checked box17503_8_gram620_checked

def box17503_8_gram614 : Tree 11 := .split 0 0x0 8 10 (-134972278045934) box17503_8_gram615 box17503_8_gram618
private theorem box17503_8_gram614_checked : box17503_8_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram613_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram614_run box17503_8_gram614_left_eq box17503_8_gram614_right_eq box17503_8_gram615_checked box17503_8_gram618_checked

private def box17503_8_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram613_right.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_8_gram621_run0 : Option (Grid 11) := box17503_8_gram621_run0Rows.map Grid.ofRows
private theorem box17503_8_gram621_run0_eq : (box17503_8_gram613_right.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_8_gram621_run0 := by decide +kernel

private theorem box17503_8_gram621_run : box17503_8_gram613_right.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_8_gram621_run0 :=
  box17503_8_gram621_run0_eq

private def box17503_8_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram621_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram621_left : Option (Grid 11) := box17503_8_gram621_leftRows.map Grid.ofRows
private theorem box17503_8_gram621_left_eq : splitChild? row17503Orientation.signs box17503_8_gram621_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram621_left := by decide +kernel

private def box17503_8_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram621_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram621_right : Option (Grid 11) := box17503_8_gram621_rightRows.map Grid.ofRows
private theorem box17503_8_gram621_right_eq : splitChild? row17503Orientation.signs box17503_8_gram621_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram621_right := by decide +kernel

private def box17503_8_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram621_left.bind (run row17503Orientation.signs 8 0x54a1a941903153a891a851a882a5a285a381))).map Grid.toRows)
private def box17503_8_gram622_run0 : Option (Grid 11) := box17503_8_gram622_run0Rows.map Grid.ofRows
private theorem box17503_8_gram622_run0_eq : (box17503_8_gram621_left.bind (run row17503Orientation.signs 8 0x54a1a941903153a891a851a882a5a285a381)) = box17503_8_gram622_run0 := by decide +kernel

private def box17503_8_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram622_run0.bind (run row17503Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box17503_8_gram622_run8 : Option (Grid 11) := box17503_8_gram622_run8Rows.map Grid.ofRows
private theorem box17503_8_gram622_run8_eq : (box17503_8_gram622_run0.bind (run row17503Orientation.signs 1 0x54a1)) = box17503_8_gram622_run8 := by decide +kernel

private theorem box17503_8_gram622_run : box17503_8_gram621_left.bind (run row17503Orientation.signs 9 0x54a1a941903153a891a851a882a5a285a381) = box17503_8_gram622_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x54a1a941903153a891a851a882a5a285a381 box17503_8_gram622_run0_eq (box17503_8_gram622_run8_eq)

private def box17503_8_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram622_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram622_left : Option (Grid 11) := box17503_8_gram622_leftRows.map Grid.ofRows
private theorem box17503_8_gram622_left_eq : splitChild? row17503Orientation.signs box17503_8_gram622_run8 0 0 1 8 (136899671002453) false = box17503_8_gram622_left := by decide +kernel

private def box17503_8_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram622_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram622_right : Option (Grid 11) := box17503_8_gram622_rightRows.map Grid.ofRows
private theorem box17503_8_gram622_right_eq : splitChild? row17503Orientation.signs box17503_8_gram622_run8 0 0 1 8 (136899671002453) true = box17503_8_gram622_right := by decide +kernel

private def box17503_8_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram622_left.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381a0817183a08387a184a1a38193818031))).map Grid.toRows)
private def box17503_8_gram623_run0 : Option (Grid 11) := box17503_8_gram623_run0Rows.map Grid.ofRows
private theorem box17503_8_gram623_run0_eq : (box17503_8_gram622_left.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381a0817183a08387a184a1a38193818031)) = box17503_8_gram623_run0 := by decide +kernel

private def box17503_8_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram623_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381))).map Grid.toRows)
private def box17503_8_gram623_run8 : Option (Grid 11) := box17503_8_gram623_run8Rows.map Grid.ofRows
private theorem box17503_8_gram623_run8_eq : (box17503_8_gram623_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381)) = box17503_8_gram623_run8 := by decide +kernel

private def box17503_8_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram623_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a0))).map Grid.toRows)
private def box17503_8_gram623_run16 : Option (Grid 11) := box17503_8_gram623_run16Rows.map Grid.ofRows
private theorem box17503_8_gram623_run16_eq : (box17503_8_gram623_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a0)) = box17503_8_gram623_run16 := by decide +kernel

private def box17503_8_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram623_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a8))).map Grid.toRows)
private def box17503_8_gram623_run24 : Option (Grid 11) := box17503_8_gram623_run24Rows.map Grid.ofRows
private theorem box17503_8_gram623_run24_eq : (box17503_8_gram623_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a8)) = box17503_8_gram623_run24 := by decide +kernel

private def box17503_8_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram623_run24.bind (run row17503Orientation.signs 6 0x217661947183645387a26592))).map Grid.toRows)
private def box17503_8_gram623_run32 : Option (Grid 11) := box17503_8_gram623_run32Rows.map Grid.ofRows
private theorem box17503_8_gram623_run32_eq : (box17503_8_gram623_run24.bind (run row17503Orientation.signs 6 0x217661947183645387a26592)) = box17503_8_gram623_run32 := by decide +kernel

private theorem box17503_8_gram623_run : box17503_8_gram622_left.bind (run row17503Orientation.signs 38 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381a0817183a08387a184a1a38193818031) = box17503_8_gram623_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381a0817183a08387a184a1a38193818031 box17503_8_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381 box17503_8_gram623_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a0 box17503_8_gram623_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x217661947183645387a2659263729172976292a172a12180321032a8 box17503_8_gram623_run24_eq (box17503_8_gram623_run32_eq))))

def box17503_8_gram623 : Tree 11 := .close 38 0x217661947183645387a2659263729172976292a172a12180321032a87296a2859543615254a192a1a25182a02180215051a850a85198954397a14381a0817183a08387a184a1a38193818031
private theorem box17503_8_gram623_checked : box17503_8_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram622_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram623_run (by decide +kernel)

private def box17503_8_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram622_right.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a8748371837083504387a184a140a1a3814381a08140818031))).map Grid.toRows)
private def box17503_8_gram624_run0 : Option (Grid 11) := box17503_8_gram624_run0Rows.map Grid.ofRows
private theorem box17503_8_gram624_run0_eq : (box17503_8_gram622_right.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a8748371837083504387a184a140a1a3814381a08140818031)) = box17503_8_gram624_run0 := by decide +kernel

private def box17503_8_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram624_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a87483718370835043))).map Grid.toRows)
private def box17503_8_gram624_run8 : Option (Grid 11) := box17503_8_gram624_run8Rows.map Grid.ofRows
private theorem box17503_8_gram624_run8_eq : (box17503_8_gram624_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a87483718370835043)) = box17503_8_gram624_run8 := by decide +kernel

private def box17503_8_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram624_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a9417031))).map Grid.toRows)
private def box17503_8_gram624_run16 : Option (Grid 11) := box17503_8_gram624_run16Rows.map Grid.ofRows
private theorem box17503_8_gram624_run16_eq : (box17503_8_gram624_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a9417031)) = box17503_8_gram624_run16 := by decide +kernel

private def box17503_8_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram624_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a1))).map Grid.toRows)
private def box17503_8_gram624_run24 : Option (Grid 11) := box17503_8_gram624_run24Rows.map Grid.ofRows
private theorem box17503_8_gram624_run24_eq : (box17503_8_gram624_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a1)) = box17503_8_gram624_run24 := by decide +kernel

private def box17503_8_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram624_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a1))).map Grid.toRows)
private def box17503_8_gram624_run32 : Option (Grid 11) := box17503_8_gram624_run32Rows.map Grid.ofRows
private theorem box17503_8_gram624_run32_eq : (box17503_8_gram624_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a1)) = box17503_8_gram624_run32 := by decide +kernel

private def box17503_8_gram624_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram624_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543))).map Grid.toRows)
private def box17503_8_gram624_run40 : Option (Grid 11) := box17503_8_gram624_run40Rows.map Grid.ofRows
private theorem box17503_8_gram624_run40_eq : (box17503_8_gram624_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543)) = box17503_8_gram624_run40 := by decide +kernel

private def box17503_8_gram624_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram624_run40.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a21032104296927621769076619461526052))).map Grid.toRows)
private def box17503_8_gram624_run48 : Option (Grid 11) := box17503_8_gram624_run48Rows.map Grid.ofRows
private theorem box17503_8_gram624_run48_eq : (box17503_8_gram624_run40.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a21032104296927621769076619461526052)) = box17503_8_gram624_run48 := by decide +kernel

private def box17503_8_gram624_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram624_run48.bind (run row17503Orientation.signs 7 0xa941a9219180218082402130a210))).map Grid.toRows)
private def box17503_8_gram624_run56 : Option (Grid 11) := box17503_8_gram624_run56Rows.map Grid.ofRows
private theorem box17503_8_gram624_run56_eq : (box17503_8_gram624_run48.bind (run row17503Orientation.signs 7 0xa941a9219180218082402130a210)) = box17503_8_gram624_run56 := by decide +kernel

private theorem box17503_8_gram624_run : box17503_8_gram622_right.bind (run row17503Orientation.signs 63 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a8748371837083504387a184a140a1a3814381a08140818031) = box17503_8_gram624_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a8748371837083504387a184a140a1a3814381a08140818031 box17503_8_gram624_run0_eq (run_from_eq row17503Orientation.signs 8 47 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a87483718370835043 box17503_8_gram624_run8_eq (run_from_eq row17503Orientation.signs 8 39 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a9417031 box17503_8_gram624_run16_eq (run_from_eq row17503Orientation.signs 8 31 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a1 box17503_8_gram624_run24_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a1 box17503_8_gram624_run32_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543 box17503_8_gram624_run40_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a9219180218082402130a21032104296927621769076619461526052 box17503_8_gram624_run48_eq (box17503_8_gram624_run56_eq)))))))

def box17503_8_gram624 : Tree 11 := .close 63 0xa941a9219180218082402130a2103210429692762176907661946152605265717251425164806120519850849543605275a154a1657151986194954375a154a1612051a8519864a79543605297a174a154a192a1978193814381a941703153a891a851a850a8748371837083504387a184a140a1a3814381a08140818031
private theorem box17503_8_gram624_checked : box17503_8_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram622_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram624_run (by decide +kernel)

def box17503_8_gram622 : Tree 11 := .split 9 0x54a1a941903153a891a851a882a5a285a381 1 8 (136899671002453) box17503_8_gram623 box17503_8_gram624
private theorem box17503_8_gram622_checked : box17503_8_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram621_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram622_run box17503_8_gram622_left_eq box17503_8_gram622_right_eq box17503_8_gram623_checked box17503_8_gram624_checked

private def box17503_8_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram621_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381))).map Grid.toRows)
private def box17503_8_gram625_run0 : Option (Grid 11) := box17503_8_gram625_run0Rows.map Grid.ofRows
private theorem box17503_8_gram625_run0_eq : (box17503_8_gram621_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381)) = box17503_8_gram625_run0 := by decide +kernel

private theorem box17503_8_gram625_run : box17503_8_gram621_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381) = box17503_8_gram625_run0 :=
  box17503_8_gram625_run0_eq

private def box17503_8_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram625_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram625_left : Option (Grid 11) := box17503_8_gram625_leftRows.map Grid.ofRows
private theorem box17503_8_gram625_left_eq : splitChild? row17503Orientation.signs box17503_8_gram625_run0 0 0 1 8 (136899671002453) false = box17503_8_gram625_left := by decide +kernel

private def box17503_8_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram625_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram625_right : Option (Grid 11) := box17503_8_gram625_rightRows.map Grid.ofRows
private theorem box17503_8_gram625_right_eq : splitChild? row17503Orientation.signs box17503_8_gram625_run0 0 0 1 8 (136899671002453) true = box17503_8_gram625_right := by decide +kernel

private def box17503_8_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram625_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184908484a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram626_run0 : Option (Grid 11) := box17503_8_gram626_run0Rows.map Grid.ofRows
private theorem box17503_8_gram626_run0_eq : (box17503_8_gram625_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184908484a190a140a1a981a381a0818031)) = box17503_8_gram626_run0 := by decide +kernel

private def box17503_8_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram626_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184))).map Grid.toRows)
private def box17503_8_gram626_run8 : Option (Grid 11) := box17503_8_gram626_run8Rows.map Grid.ofRows
private theorem box17503_8_gram626_run8_eq : (box17503_8_gram626_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184)) = box17503_8_gram626_run8 := by decide +kernel

private def box17503_8_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram626_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0))).map Grid.toRows)
private def box17503_8_gram626_run16 : Option (Grid 11) := box17503_8_gram626_run16Rows.map Grid.ofRows
private theorem box17503_8_gram626_run16_eq : (box17503_8_gram626_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0)) = box17503_8_gram626_run16 := by decide +kernel

private def box17503_8_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram626_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a285))).map Grid.toRows)
private def box17503_8_gram626_run24 : Option (Grid 11) := box17503_8_gram626_run24Rows.map Grid.ofRows
private theorem box17503_8_gram626_run24_eq : (box17503_8_gram626_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a1918021806120321032a87296a285)) = box17503_8_gram626_run24 := by decide +kernel

private def box17503_8_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram626_run24.bind (run row17503Orientation.signs 7 0x21766194645391a26592637292a1))).map Grid.toRows)
private def box17503_8_gram626_run32 : Option (Grid 11) := box17503_8_gram626_run32Rows.map Grid.ofRows
private theorem box17503_8_gram626_run32_eq : (box17503_8_gram626_run24.bind (run row17503Orientation.signs 7 0x21766194645391a26592637292a1)) = box17503_8_gram626_run32 := by decide +kernel

private theorem box17503_8_gram626_run : box17503_8_gram625_left.bind (run row17503Orientation.signs 39 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184908484a190a140a1a981a381a0818031) = box17503_8_gram626_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184908484a190a140a1a981a381a0818031 box17503_8_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184 box17503_8_gram626_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0 box17503_8_gram626_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194645391a26592637292a172a1918021806120321032a87296a285 box17503_8_gram626_run24_eq (box17503_8_gram626_run32_eq))))

def box17503_8_gram626 : Tree 11 := .close 39 0x21766194645391a26592637292a172a1918021806120321032a87296a2859052605297a154a192a14381a25182a0a98095802180215053a851a850a89184908484a190a140a1a981a381a0818031
private theorem box17503_8_gram626_checked : box17503_8_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram625_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram626_run (by decide +kernel)

private def box17503_8_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram625_right.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a887a3718387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram627_run0 : Option (Grid 11) := box17503_8_gram627_run0Rows.map Grid.ofRows
private theorem box17503_8_gram627_run0_eq : (box17503_8_gram625_right.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a887a3718387a184a1a3819381a0818031)) = box17503_8_gram627_run0 := by decide +kernel

private def box17503_8_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram627_run0.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a8))).map Grid.toRows)
private def box17503_8_gram627_run8 : Option (Grid 11) := box17503_8_gram627_run8Rows.map Grid.ofRows
private theorem box17503_8_gram627_run8_eq : (box17503_8_gram627_run0.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a8)) = box17503_8_gram627_run8 := by decide +kernel

private def box17503_8_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram627_run8.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a9439543))).map Grid.toRows)
private def box17503_8_gram627_run16 : Option (Grid 11) := box17503_8_gram627_run16Rows.map Grid.ofRows
private theorem box17503_8_gram627_run16_eq : (box17503_8_gram627_run8.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a9439543)) = box17503_8_gram627_run16 := by decide +kernel

private def box17503_8_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram627_run16.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a17251))).map Grid.toRows)
private def box17503_8_gram627_run24 : Option (Grid 11) := box17503_8_gram627_run24Rows.map Grid.ofRows
private theorem box17503_8_gram627_run24_eq : (box17503_8_gram627_run16.bind (run row17503Orientation.signs 8 0x953292a193812130321021a921a772969276a28597a192a17251)) = box17503_8_gram627_run24 := by decide +kernel

private def box17503_8_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram627_run24.bind (run row17503Orientation.signs 5 0x953292a1938121303210))).map Grid.toRows)
private def box17503_8_gram627_run32 : Option (Grid 11) := box17503_8_gram627_run32Rows.map Grid.ofRows
private theorem box17503_8_gram627_run32_eq : (box17503_8_gram627_run24.bind (run row17503Orientation.signs 5 0x953292a1938121303210)) = box17503_8_gram627_run32 := by decide +kernel

private theorem box17503_8_gram627_run : box17503_8_gram625_right.bind (run row17503Orientation.signs 37 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a887a3718387a184a1a3819381a0818031) = box17503_8_gram627_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a887a3718387a184a1a3819381a0818031 box17503_8_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a8 box17503_8_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a9439543 box17503_8_gram627_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x953292a193812130321021a921a772969276a28597a192a17251 box17503_8_gram627_run24_eq (box17503_8_gram627_run32_eq))))

def box17503_8_gram627 : Tree 11 := .close 37 0x953292a193812130321021a921a772969276a28597a192a1725182a02180213032a8a2857183a943954375a154a1438182a0a98053a891a851a887a3718387a184a1a3819381a0818031
private theorem box17503_8_gram627_checked : box17503_8_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram625_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram627_run (by decide +kernel)

def box17503_8_gram625 : Tree 11 := .split 4 0xa031903191a8a381 1 8 (136899671002453) box17503_8_gram626 box17503_8_gram627
private theorem box17503_8_gram625_checked : box17503_8_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram621_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram625_run box17503_8_gram625_left_eq box17503_8_gram625_right_eq box17503_8_gram626_checked box17503_8_gram627_checked

def box17503_8_gram621 : Tree 11 := .split 3 0x938191a451a4 8 10 (-134972278045934) box17503_8_gram622 box17503_8_gram625
private theorem box17503_8_gram621_checked : box17503_8_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram613_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram621_run box17503_8_gram621_left_eq box17503_8_gram621_right_eq box17503_8_gram622_checked box17503_8_gram625_checked

def box17503_8_gram613 : Tree 11 := .split 1 0x8031 1 10 (109726581454583) box17503_8_gram614 box17503_8_gram621
private theorem box17503_8_gram613_checked : box17503_8_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram601_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram613_run box17503_8_gram613_left_eq box17503_8_gram613_right_eq box17503_8_gram614_checked box17503_8_gram621_checked

def box17503_8_gram601 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (124662301298082) box17503_8_gram602 box17503_8_gram613
private theorem box17503_8_gram601_checked : box17503_8_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram600_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram601_run box17503_8_gram601_left_eq box17503_8_gram601_right_eq box17503_8_gram602_checked box17503_8_gram613_checked

private theorem box17503_8_gram628_run : box17503_8_gram600_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram600_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram600_right

private def box17503_8_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram600_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram628_left : Option (Grid 11) := box17503_8_gram628_leftRows.map Grid.ofRows
private theorem box17503_8_gram628_left_eq : splitChild? row17503Orientation.signs box17503_8_gram600_right 0 0 1 8 (124662301298082) false = box17503_8_gram628_left := by decide +kernel

private def box17503_8_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram600_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram628_right : Option (Grid 11) := box17503_8_gram628_rightRows.map Grid.ofRows
private theorem box17503_8_gram628_right_eq : splitChild? row17503Orientation.signs box17503_8_gram600_right 0 0 1 8 (124662301298082) true = box17503_8_gram628_right := by decide +kernel

private def box17503_8_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram628_left.bind (run row17503Orientation.signs 8 0x918484a051a050a8a0814081a08384a1a38187318031))).map Grid.toRows)
private def box17503_8_gram629_run0 : Option (Grid 11) := box17503_8_gram629_run0Rows.map Grid.ofRows
private theorem box17503_8_gram629_run0_eq : (box17503_8_gram628_left.bind (run row17503Orientation.signs 8 0x918484a051a050a8a0814081a08384a1a38187318031)) = box17503_8_gram629_run0 := by decide +kernel

private def box17503_8_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram629_run0.bind (run row17503Orientation.signs 3 0x918484a051a0))).map Grid.toRows)
private def box17503_8_gram629_run8 : Option (Grid 11) := box17503_8_gram629_run8Rows.map Grid.ofRows
private theorem box17503_8_gram629_run8_eq : (box17503_8_gram629_run0.bind (run row17503Orientation.signs 3 0x918484a051a0)) = box17503_8_gram629_run8 := by decide +kernel

private theorem box17503_8_gram629_run : box17503_8_gram628_left.bind (run row17503Orientation.signs 11 0x918484a051a050a8a0814081a08384a1a38187318031) = box17503_8_gram629_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x918484a051a050a8a0814081a08384a1a38187318031 box17503_8_gram629_run0_eq (box17503_8_gram629_run8_eq)

private def box17503_8_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram629_run8 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram629_left : Option (Grid 11) := box17503_8_gram629_leftRows.map Grid.ofRows
private theorem box17503_8_gram629_left_eq : splitChild? row17503Orientation.signs box17503_8_gram629_run8 0 0 8 10 (-109726581454584) false = box17503_8_gram629_left := by decide +kernel

private def box17503_8_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram629_run8 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram629_right : Option (Grid 11) := box17503_8_gram629_rightRows.map Grid.ofRows
private theorem box17503_8_gram629_right_eq : splitChild? row17503Orientation.signs box17503_8_gram629_run8 0 0 8 10 (-109726581454584) true = box17503_8_gram629_right := by decide +kernel

private def box17503_8_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram629_left.bind (run row17503Orientation.signs 8 0x408184a0408184a075a851a8a08140819041))).map Grid.toRows)
private def box17503_8_gram630_run0 : Option (Grid 11) := box17503_8_gram630_run0Rows.map Grid.ofRows
private theorem box17503_8_gram630_run0_eq : (box17503_8_gram629_left.bind (run row17503Orientation.signs 8 0x408184a0408184a075a851a8a08140819041)) = box17503_8_gram630_run0 := by decide +kernel

private def box17503_8_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram630_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_8_gram630_run8 : Option (Grid 11) := box17503_8_gram630_run8Rows.map Grid.ofRows
private theorem box17503_8_gram630_run8_eq : (box17503_8_gram630_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_8_gram630_run8 := by decide +kernel

private theorem box17503_8_gram630_run : box17503_8_gram629_left.bind (run row17503Orientation.signs 9 0x408184a0408184a075a851a8a08140819041) = box17503_8_gram630_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x408184a0408184a075a851a8a08140819041 box17503_8_gram630_run0_eq (box17503_8_gram630_run8_eq)

private def box17503_8_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram630_run8 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram630_left : Option (Grid 11) := box17503_8_gram630_leftRows.map Grid.ofRows
private theorem box17503_8_gram630_left_eq : splitChild? row17503Orientation.signs box17503_8_gram630_run8 0 0 1 10 (109726581454583) false = box17503_8_gram630_left := by decide +kernel

private def box17503_8_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram630_run8 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram630_right : Option (Grid 11) := box17503_8_gram630_rightRows.map Grid.ofRows
private theorem box17503_8_gram630_right_eq : splitChild? row17503Orientation.signs box17503_8_gram630_run8 0 0 1 10 (109726581454583) true = box17503_8_gram630_right := by decide +kernel

private def box17503_8_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram630_left.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a28591849084718387a184a182a1a081a251))).map Grid.toRows)
private def box17503_8_gram631_run0 : Option (Grid 11) := box17503_8_gram631_run0Rows.map Grid.ofRows
private theorem box17503_8_gram631_run0_eq : (box17503_8_gram630_left.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a28591849084718387a184a182a1a081a251)) = box17503_8_gram631_run0 := by decide +kernel

private def box17503_8_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram631_run0.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a285))).map Grid.toRows)
private def box17503_8_gram631_run8 : Option (Grid 11) := box17503_8_gram631_run8Rows.map Grid.ofRows
private theorem box17503_8_gram631_run8_eq : (box17503_8_gram631_run0.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a285)) = box17503_8_gram631_run8 := by decide +kernel

private def box17503_8_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram631_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_8_gram631_run16 : Option (Grid 11) := box17503_8_gram631_run16Rows.map Grid.ofRows
private theorem box17503_8_gram631_run16_eq : (box17503_8_gram631_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_8_gram631_run16 := by decide +kernel

private theorem box17503_8_gram631_run : box17503_8_gram630_left.bind (run row17503Orientation.signs 18 0x92769285728575a1978182a0958050a8a087a28591849084718387a184a182a1a081a251) = box17503_8_gram631_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92769285728575a1978182a0958050a8a087a28591849084718387a184a182a1a081a251 box17503_8_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92769285728575a1978182a0958050a8a087a285 box17503_8_gram631_run8_eq (box17503_8_gram631_run16_eq))

def box17503_8_gram631 : Tree 11 := .close 18 0x92769285728575a1978182a0958050a8a087a28591849084718387a184a182a1a081a251
private theorem box17503_8_gram631_checked : box17503_8_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram630_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram631_run (by decide +kernel)

private def box17503_8_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram630_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a082a5918487a175a1a25184a051a887a3a381a081))).map Grid.toRows)
private def box17503_8_gram632_run0 : Option (Grid 11) := box17503_8_gram632_run0Rows.map Grid.ofRows
private theorem box17503_8_gram632_run0_eq : (box17503_8_gram630_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a082a5918487a175a1a25184a051a887a3a381a081)) = box17503_8_gram632_run0 := by decide +kernel

private def box17503_8_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram632_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a082a59184))).map Grid.toRows)
private def box17503_8_gram632_run8 : Option (Grid 11) := box17503_8_gram632_run8Rows.map Grid.ofRows
private theorem box17503_8_gram632_run8_eq : (box17503_8_gram632_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a082a59184)) = box17503_8_gram632_run8 := by decide +kernel

private def box17503_8_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram632_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_8_gram632_run16 : Option (Grid 11) := box17503_8_gram632_run16Rows.map Grid.ofRows
private theorem box17503_8_gram632_run16_eq : (box17503_8_gram632_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_8_gram632_run16 := by decide +kernel

private theorem box17503_8_gram632_run : box17503_8_gram630_right.bind (run row17503Orientation.signs 18 0xa21021a99276a2857285a981978182a082a5918487a175a1a25184a051a887a3a381a081) = box17503_8_gram632_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a2857285a981978182a082a5918487a175a1a25184a051a887a3a381a081 box17503_8_gram632_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a2857285a981978182a082a59184 box17503_8_gram632_run8_eq (box17503_8_gram632_run16_eq))

def box17503_8_gram632 : Tree 11 := .close 18 0xa21021a99276a2857285a981978182a082a5918487a175a1a25184a051a887a3a381a081
private theorem box17503_8_gram632_checked : box17503_8_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram630_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram632_run (by decide +kernel)

def box17503_8_gram630 : Tree 11 := .split 9 0x408184a0408184a075a851a8a08140819041 1 10 (109726581454583) box17503_8_gram631 box17503_8_gram632
private theorem box17503_8_gram630_checked : box17503_8_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram629_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram630_run box17503_8_gram630_left_eq box17503_8_gram630_right_eq box17503_8_gram631_checked box17503_8_gram632_checked

private def box17503_8_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram629_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081a25184a075a851a870a887a3a381a081))).map Grid.toRows)
private def box17503_8_gram633_run0 : Option (Grid 11) := box17503_8_gram633_run0Rows.map Grid.ofRows
private theorem box17503_8_gram633_run0_eq : (box17503_8_gram629_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081a25184a075a851a870a887a3a381a081)) = box17503_8_gram633_run0 := by decide +kernel

private def box17503_8_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram633_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081))).map Grid.toRows)
private def box17503_8_gram633_run8 : Option (Grid 11) := box17503_8_gram633_run8Rows.map Grid.ofRows
private theorem box17503_8_gram633_run8_eq : (box17503_8_gram633_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081)) = box17503_8_gram633_run8 := by decide +kernel

private def box17503_8_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram633_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781873184a082a075a8))).map Grid.toRows)
private def box17503_8_gram633_run16 : Option (Grid 11) := box17503_8_gram633_run16Rows.map Grid.ofRows
private theorem box17503_8_gram633_run16_eq : (box17503_8_gram633_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a9819781873184a082a075a8)) = box17503_8_gram633_run16 := by decide +kernel

private def box17503_8_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram633_run16.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285))).map Grid.toRows)
private def box17503_8_gram633_run24 : Option (Grid 11) := box17503_8_gram633_run24Rows.map Grid.ofRows
private theorem box17503_8_gram633_run24_eq : (box17503_8_gram633_run16.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285)) = box17503_8_gram633_run24 := by decide +kernel

private theorem box17503_8_gram633_run : box17503_8_gram629_right.bind (run row17503Orientation.signs 29 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081a25184a075a851a870a887a3a381a081) = box17503_8_gram633_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081a25184a075a851a870a887a3a381a081 box17503_8_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081 box17503_8_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9a0879276a28572859184a9819781873184a082a075a8 box17503_8_gram633_run16_eq (box17503_8_gram633_run24_eq)))

def box17503_8_gram633 : Tree 11 := .close 29 0xa21021a9a0879276a28572859184a9819781873184a082a075a870a8a0879184718387a187a575a14081a25184a075a851a870a887a3a381a081
private theorem box17503_8_gram633_checked : box17503_8_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram629_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram633_run (by decide +kernel)

def box17503_8_gram629 : Tree 11 := .split 11 0x918484a051a050a8a0814081a08384a1a38187318031 8 10 (-109726581454584) box17503_8_gram630 box17503_8_gram633
private theorem box17503_8_gram629_checked : box17503_8_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram628_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram629_run box17503_8_gram629_left_eq box17503_8_gram629_right_eq box17503_8_gram630_checked box17503_8_gram633_checked

private def box17503_8_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram628_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_8_gram634_run0 : Option (Grid 11) := box17503_8_gram634_run0Rows.map Grid.ofRows
private theorem box17503_8_gram634_run0_eq : (box17503_8_gram628_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_8_gram634_run0 := by decide +kernel

private theorem box17503_8_gram634_run : box17503_8_gram628_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_8_gram634_run0 :=
  box17503_8_gram634_run0_eq

private def box17503_8_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram634_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram634_left : Option (Grid 11) := box17503_8_gram634_leftRows.map Grid.ofRows
private theorem box17503_8_gram634_left_eq : splitChild? row17503Orientation.signs box17503_8_gram634_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram634_left := by decide +kernel

private def box17503_8_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram634_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram634_right : Option (Grid 11) := box17503_8_gram634_rightRows.map Grid.ofRows
private theorem box17503_8_gram634_right_eq : splitChild? row17503Orientation.signs box17503_8_gram634_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram634_right := by decide +kernel

private def box17503_8_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram634_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_8_gram635_run0 : Option (Grid 11) := box17503_8_gram635_run0Rows.map Grid.ofRows
private theorem box17503_8_gram635_run0_eq : (box17503_8_gram634_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_8_gram635_run0 := by decide +kernel

private theorem box17503_8_gram635_run : box17503_8_gram634_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_8_gram635_run0 :=
  box17503_8_gram635_run0_eq

private def box17503_8_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram635_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram635_left : Option (Grid 11) := box17503_8_gram635_leftRows.map Grid.ofRows
private theorem box17503_8_gram635_left_eq : splitChild? row17503Orientation.signs box17503_8_gram635_run0 0 0 1 10 (109726581454583) false = box17503_8_gram635_left := by decide +kernel

private def box17503_8_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram635_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram635_right : Option (Grid 11) := box17503_8_gram635_rightRows.map Grid.ofRows
private theorem box17503_8_gram635_right_eq : splitChild? row17503Orientation.signs box17503_8_gram635_run0 0 0 1 10 (109726581454583) true = box17503_8_gram635_right := by decide +kernel

private def box17503_8_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram635_left.bind (run row17503Orientation.signs 8 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081a25151a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_8_gram636_run0 : Option (Grid 11) := box17503_8_gram636_run0Rows.map Grid.ofRows
private theorem box17503_8_gram636_run0_eq : (box17503_8_gram635_left.bind (run row17503Orientation.signs 8 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081a25151a8918487a384a1a381a081a371)) = box17503_8_gram636_run0 := by decide +kernel

private def box17503_8_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram636_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081))).map Grid.toRows)
private def box17503_8_gram636_run8 : Option (Grid 11) := box17503_8_gram636_run8Rows.map Grid.ofRows
private theorem box17503_8_gram636_run8_eq : (box17503_8_gram636_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081)) = box17503_8_gram636_run8 := by decide +kernel

private def box17503_8_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram636_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a1978121a0a28591a282a042a0))).map Grid.toRows)
private def box17503_8_gram636_run16 : Option (Grid 11) := box17503_8_gram636_run16Rows.map Grid.ofRows
private theorem box17503_8_gram636_run16_eq : (box17503_8_gram636_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a1978121a0a28591a282a042a0)) = box17503_8_gram636_run16 := by decide +kernel

private def box17503_8_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram636_run16.bind (run row17503Orientation.signs 3 0x4298927692a1))).map Grid.toRows)
private def box17503_8_gram636_run24 : Option (Grid 11) := box17503_8_gram636_run24Rows.map Grid.ofRows
private theorem box17503_8_gram636_run24_eq : (box17503_8_gram636_run16.bind (run row17503Orientation.signs 3 0x4298927692a1)) = box17503_8_gram636_run24 := by decide +kernel

private theorem box17503_8_gram636_run : box17503_8_gram635_left.bind (run row17503Orientation.signs 27 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081a25151a8918487a384a1a381a081a371) = box17503_8_gram636_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081a25151a8918487a384a1a381a081a371 box17503_8_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081 box17503_8_gram636_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4298927692a172a142a1978121a0a28591a282a042a0 box17503_8_gram636_run16_eq (box17503_8_gram636_run24_eq)))

def box17503_8_gram636 : Tree 11 := .close 27 0x4298927692a172a142a1978121a0a28591a282a042a021a0a980a285904182a082a587a14081a25151a8918487a384a1a381a081a371
private theorem box17503_8_gram636_checked : box17503_8_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram635_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram636_run (by decide +kernel)

private def box17503_8_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram635_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1a9814381a25151a850a891a451a4a081))).map Grid.toRows)
private def box17503_8_gram637_run0 : Option (Grid 11) := box17503_8_gram637_run0Rows.map Grid.ofRows
private theorem box17503_8_gram637_run0_eq : (box17503_8_gram635_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1a9814381a25151a850a891a451a4a081)) = box17503_8_gram637_run0 := by decide +kernel

private def box17503_8_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram637_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1))).map Grid.toRows)
private def box17503_8_gram637_run8 : Option (Grid 11) := box17503_8_gram637_run8Rows.map Grid.ofRows
private theorem box17503_8_gram637_run8_eq : (box17503_8_gram637_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1)) = box17503_8_gram637_run8 := by decide +kernel

private def box17503_8_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram637_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a285))).map Grid.toRows)
private def box17503_8_gram637_run16 : Option (Grid 11) := box17503_8_gram637_run16Rows.map Grid.ofRows
private theorem box17503_8_gram637_run16_eq : (box17503_8_gram637_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a285)) = box17503_8_gram637_run16 := by decide +kernel

private def box17503_8_gram637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram637_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381))).map Grid.toRows)
private def box17503_8_gram637_run24 : Option (Grid 11) := box17503_8_gram637_run24Rows.map Grid.ofRows
private theorem box17503_8_gram637_run24_eq : (box17503_8_gram637_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381)) = box17503_8_gram637_run24 := by decide +kernel

private def box17503_8_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram637_run24.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941))).map Grid.toRows)
private def box17503_8_gram637_run32 : Option (Grid 11) := box17503_8_gram637_run32Rows.map Grid.ofRows
private theorem box17503_8_gram637_run32_eq : (box17503_8_gram637_run24.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941)) = box17503_8_gram637_run32 := by decide +kernel

private def box17503_8_gram637_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram637_run32.bind (run row17503Orientation.signs 6 0x90a290a1a941a041a9809180))).map Grid.toRows)
private def box17503_8_gram637_run40 : Option (Grid 11) := box17503_8_gram637_run40Rows.map Grid.ofRows
private theorem box17503_8_gram637_run40_eq : (box17503_8_gram637_run32.bind (run row17503Orientation.signs 6 0x90a290a1a941a041a9809180)) = box17503_8_gram637_run40 := by decide +kernel

private theorem box17503_8_gram637_run : box17503_8_gram635_right.bind (run row17503Orientation.signs 46 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1a9814381a25151a850a891a451a4a081) = box17503_8_gram637_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1a9814381a25151a850a891a451a4a081 box17503_8_gram637_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1 box17503_8_gram637_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a285 box17503_8_gram637_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381 box17503_8_gram637_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941 box17503_8_gram637_run32_eq (box17503_8_gram637_run40_eq)))))

def box17503_8_gram637 : Tree 11 := .close 46 0x90a290a1a941a041a98091804098927690a2905297a192a190a1a941954391a2a94191a2a941903191a29381a94153a8927691a272a121a09276a28572a182a021a0a28582a0a28582a054a1a9814381a25151a850a891a451a4a081
private theorem box17503_8_gram637_checked : box17503_8_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram635_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram637_run (by decide +kernel)

def box17503_8_gram635 : Tree 11 := .split 3 0xa041408184a1 1 10 (109726581454583) box17503_8_gram636 box17503_8_gram637
private theorem box17503_8_gram635_checked : box17503_8_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram634_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram635_run box17503_8_gram635_left_eq box17503_8_gram635_right_eq box17503_8_gram636_checked box17503_8_gram637_checked

private def box17503_8_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram634_right.bind (run row17503Orientation.signs 8 0x87a187a575a151a8518375a853a8a381))).map Grid.toRows)
private def box17503_8_gram638_run0 : Option (Grid 11) := box17503_8_gram638_run0Rows.map Grid.ofRows
private theorem box17503_8_gram638_run0_eq : (box17503_8_gram634_right.bind (run row17503Orientation.signs 8 0x87a187a575a151a8518375a853a8a381)) = box17503_8_gram638_run0 := by decide +kernel

private theorem box17503_8_gram638_run : box17503_8_gram634_right.bind (run row17503Orientation.signs 8 0x87a187a575a151a8518375a853a8a381) = box17503_8_gram638_run0 :=
  box17503_8_gram638_run0_eq

private def box17503_8_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram638_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram638_left : Option (Grid 11) := box17503_8_gram638_leftRows.map Grid.ofRows
private theorem box17503_8_gram638_left_eq : splitChild? row17503Orientation.signs box17503_8_gram638_run0 0 0 1 10 (109726581454583) false = box17503_8_gram638_left := by decide +kernel

private def box17503_8_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram638_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram638_right : Option (Grid 11) := box17503_8_gram638_rightRows.map Grid.ofRows
private theorem box17503_8_gram638_right_eq : splitChild? row17503Orientation.signs box17503_8_gram638_run0 0 0 1 10 (109726581454583) true = box17503_8_gram638_right := by decide +kernel

private def box17503_8_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram638_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a082a051a8918487a184a140a1a081a251))).map Grid.toRows)
private def box17503_8_gram639_run0 : Option (Grid 11) := box17503_8_gram639_run0Rows.map Grid.ofRows
private theorem box17503_8_gram639_run0_eq : (box17503_8_gram638_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a082a051a8918487a184a140a1a081a251)) = box17503_8_gram639_run0 := by decide +kernel

private def box17503_8_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram639_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a0))).map Grid.toRows)
private def box17503_8_gram639_run8 : Option (Grid 11) := box17503_8_gram639_run8Rows.map Grid.ofRows
private theorem box17503_8_gram639_run8_eq : (box17503_8_gram639_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a0)) = box17503_8_gram639_run8 := by decide +kernel

private def box17503_8_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram639_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285728591a292a1a98182a021a021a9))).map Grid.toRows)
private def box17503_8_gram639_run16 : Option (Grid 11) := box17503_8_gram639_run16Rows.map Grid.ofRows
private theorem box17503_8_gram639_run16_eq : (box17503_8_gram639_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285728591a292a1a98182a021a021a9)) = box17503_8_gram639_run16 := by decide +kernel

private def box17503_8_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram639_run16.bind (run row17503Orientation.signs 4 0x219821a772969276))).map Grid.toRows)
private def box17503_8_gram639_run24 : Option (Grid 11) := box17503_8_gram639_run24Rows.map Grid.ofRows
private theorem box17503_8_gram639_run24_eq : (box17503_8_gram639_run16.bind (run row17503Orientation.signs 4 0x219821a772969276)) = box17503_8_gram639_run24 := by decide +kernel

private theorem box17503_8_gram639_run : box17503_8_gram638_left.bind (run row17503Orientation.signs 28 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a082a051a8918487a184a140a1a081a251) = box17503_8_gram639_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a082a051a8918487a184a140a1a081a251 box17503_8_gram639_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a0 box17503_8_gram639_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x219821a772969276a285728591a292a1a98182a021a021a9 box17503_8_gram639_run16_eq (box17503_8_gram639_run24_eq)))

def box17503_8_gram639 : Tree 11 := .close 28 0x219821a772969276a285728591a292a1a98182a021a021a99276a2857285918475a1a981978184a082a051a8918487a184a140a1a081a251
private theorem box17503_8_gram639_checked : box17503_8_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram638_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram639_run (by decide +kernel)

private def box17503_8_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram638_right.bind (run row17503Orientation.signs 8 0xa1424298927692a172a19781a28591a282a042a021a0a980a285904182a0a285408182a0918484a1a081a251))).map Grid.toRows)
private def box17503_8_gram640_run0 : Option (Grid 11) := box17503_8_gram640_run0Rows.map Grid.ofRows
private theorem box17503_8_gram640_run0_eq : (box17503_8_gram638_right.bind (run row17503Orientation.signs 8 0xa1424298927692a172a19781a28591a282a042a021a0a980a285904182a0a285408182a0918484a1a081a251)) = box17503_8_gram640_run0 := by decide +kernel

private def box17503_8_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram640_run0.bind (run row17503Orientation.signs 8 0xa1424298927692a172a19781a28591a282a042a021a0a980a2859041))).map Grid.toRows)
private def box17503_8_gram640_run8 : Option (Grid 11) := box17503_8_gram640_run8Rows.map Grid.ofRows
private theorem box17503_8_gram640_run8_eq : (box17503_8_gram640_run0.bind (run row17503Orientation.signs 8 0xa1424298927692a172a19781a28591a282a042a021a0a980a2859041)) = box17503_8_gram640_run8 := by decide +kernel

private def box17503_8_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram640_run8.bind (run row17503Orientation.signs 6 0xa1424298927692a172a19781))).map Grid.toRows)
private def box17503_8_gram640_run16 : Option (Grid 11) := box17503_8_gram640_run16Rows.map Grid.ofRows
private theorem box17503_8_gram640_run16_eq : (box17503_8_gram640_run8.bind (run row17503Orientation.signs 6 0xa1424298927692a172a19781)) = box17503_8_gram640_run16 := by decide +kernel

private theorem box17503_8_gram640_run : box17503_8_gram638_right.bind (run row17503Orientation.signs 22 0xa1424298927692a172a19781a28591a282a042a021a0a980a285904182a0a285408182a0918484a1a081a251) = box17503_8_gram640_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa1424298927692a172a19781a28591a282a042a021a0a980a285904182a0a285408182a0918484a1a081a251 box17503_8_gram640_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa1424298927692a172a19781a28591a282a042a021a0a980a2859041 box17503_8_gram640_run8_eq (box17503_8_gram640_run16_eq))

def box17503_8_gram640 : Tree 11 := .close 22 0xa1424298927692a172a19781a28591a282a042a021a0a980a285904182a0a285408182a0918484a1a081a251
private theorem box17503_8_gram640_checked : box17503_8_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram638_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram640_run (by decide +kernel)

def box17503_8_gram638 : Tree 11 := .split 8 0x87a187a575a151a8518375a853a8a381 1 10 (109726581454583) box17503_8_gram639 box17503_8_gram640
private theorem box17503_8_gram638_checked : box17503_8_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram634_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram638_run box17503_8_gram638_left_eq box17503_8_gram638_right_eq box17503_8_gram639_checked box17503_8_gram640_checked

def box17503_8_gram634 : Tree 11 := .split 3 0xa083a3818031 8 10 (-109726581454584) box17503_8_gram635 box17503_8_gram638
private theorem box17503_8_gram634_checked : box17503_8_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram628_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram634_run box17503_8_gram634_left_eq box17503_8_gram634_right_eq box17503_8_gram635_checked box17503_8_gram638_checked

def box17503_8_gram628 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram629 box17503_8_gram634
private theorem box17503_8_gram628_checked : box17503_8_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram600_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram628_run box17503_8_gram628_left_eq box17503_8_gram628_right_eq box17503_8_gram629_checked box17503_8_gram634_checked

def box17503_8_gram600 : Tree 11 := .split 0 0x0 8 10 (-122349429750259) box17503_8_gram601 box17503_8_gram628
theorem box17503_8_gram600_checked : box17503_8_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram599_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram600_run box17503_8_gram600_left_eq box17503_8_gram600_right_eq box17503_8_gram601_checked box17503_8_gram628_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
