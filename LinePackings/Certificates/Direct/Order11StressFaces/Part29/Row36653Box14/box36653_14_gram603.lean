module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram561_right.bind (run row36653Orientation.signs 2 0x60834083))).map Grid.toRows)
private def box36653_14_gram603_run0 : Option (Grid 11) := box36653_14_gram603_run0Rows.map Grid.ofRows
private theorem box36653_14_gram603_run0_eq : (box36653_14_gram561_right.bind (run row36653Orientation.signs 2 0x60834083)) = box36653_14_gram603_run0 := by decide +kernel

private theorem box36653_14_gram603_run : box36653_14_gram561_right.bind (run row36653Orientation.signs 2 0x60834083) = box36653_14_gram603_run0 :=
  box36653_14_gram603_run0_eq

private def box36653_14_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram603_run0 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram603_left : Option (Grid 11) := box36653_14_gram603_leftRows.map Grid.ofRows
private theorem box36653_14_gram603_left_eq : splitChild? row36653Orientation.signs box36653_14_gram603_run0 0 0 5 8 (-52726045636846) false = box36653_14_gram603_left := by decide +kernel

private def box36653_14_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram603_run0 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram603_right : Option (Grid 11) := box36653_14_gram603_rightRows.map Grid.ofRows
private theorem box36653_14_gram603_right_eq : splitChild? row36653Orientation.signs box36653_14_gram603_run0 0 0 5 8 (-52726045636846) true = box36653_14_gram603_right := by decide +kernel

private theorem box36653_14_gram604_run : box36653_14_gram603_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram603_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram603_left

private def box36653_14_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram603_left 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram604_left : Option (Grid 11) := box36653_14_gram604_leftRows.map Grid.ofRows
private theorem box36653_14_gram604_left_eq : splitChild? row36653Orientation.signs box36653_14_gram603_left 0 0 0 5 (126695877778564) false = box36653_14_gram604_left := by decide +kernel

private def box36653_14_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram603_left 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram604_right : Option (Grid 11) := box36653_14_gram604_rightRows.map Grid.ofRows
private theorem box36653_14_gram604_right_eq : splitChild? row36653Orientation.signs box36653_14_gram603_left 0 0 0 5 (126695877778564) true = box36653_14_gram604_right := by decide +kernel

private def box36653_14_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram604_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram605_run0 : Option (Grid 11) := box36653_14_gram605_run0Rows.map Grid.ofRows
private theorem box36653_14_gram605_run0_eq : (box36653_14_gram604_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram605_run0 := by decide +kernel

private theorem box36653_14_gram605_run : box36653_14_gram604_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram605_run0 :=
  box36653_14_gram605_run0_eq

private def box36653_14_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram605_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram605_left : Option (Grid 11) := box36653_14_gram605_leftRows.map Grid.ofRows
private theorem box36653_14_gram605_left_eq : splitChild? row36653Orientation.signs box36653_14_gram605_run0 0 0 0 8 (176009099206376) false = box36653_14_gram605_left := by decide +kernel

private def box36653_14_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram605_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram605_right : Option (Grid 11) := box36653_14_gram605_rightRows.map Grid.ofRows
private theorem box36653_14_gram605_right_eq : splitChild? row36653Orientation.signs box36653_14_gram605_run0 0 0 0 8 (176009099206376) true = box36653_14_gram605_right := by decide +kernel

private def box36653_14_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram605_left.bind (run row36653Orientation.signs 8 0xa3844380531042104083438031804083815243808210))).map Grid.toRows)
private def box36653_14_gram606_run0 : Option (Grid 11) := box36653_14_gram606_run0Rows.map Grid.ofRows
private theorem box36653_14_gram606_run0_eq : (box36653_14_gram605_left.bind (run row36653Orientation.signs 8 0xa3844380531042104083438031804083815243808210)) = box36653_14_gram606_run0 := by decide +kernel

private def box36653_14_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram606_run0.bind (run row36653Orientation.signs 3 0xa38443805310))).map Grid.toRows)
private def box36653_14_gram606_run8 : Option (Grid 11) := box36653_14_gram606_run8Rows.map Grid.ofRows
private theorem box36653_14_gram606_run8_eq : (box36653_14_gram606_run0.bind (run row36653Orientation.signs 3 0xa38443805310)) = box36653_14_gram606_run8 := by decide +kernel

private theorem box36653_14_gram606_run : box36653_14_gram605_left.bind (run row36653Orientation.signs 11 0xa3844380531042104083438031804083815243808210) = box36653_14_gram606_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa3844380531042104083438031804083815243808210 box36653_14_gram606_run0_eq (box36653_14_gram606_run8_eq)

private def box36653_14_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram606_run8 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram606_left : Option (Grid 11) := box36653_14_gram606_leftRows.map Grid.ofRows
private theorem box36653_14_gram606_left_eq : splitChild? row36653Orientation.signs box36653_14_gram606_run8 0 0 5 8 (-77382656350752) false = box36653_14_gram606_left := by decide +kernel

private def box36653_14_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram606_run8 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram606_right : Option (Grid 11) := box36653_14_gram606_rightRows.map Grid.ofRows
private theorem box36653_14_gram606_right_eq : splitChild? row36653Orientation.signs box36653_14_gram606_run8 0 0 5 8 (-77382656350752) true = box36653_14_gram606_right := by decide +kernel

private def box36653_14_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram606_left.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313150312053a83285a34253805360326053a84286a2856052658282108150))).map Grid.toRows)
private def box36653_14_gram607_run0 : Option (Grid 11) := box36653_14_gram607_run0Rows.map Grid.ofRows
private theorem box36653_14_gram607_run0_eq : (box36653_14_gram606_left.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313150312053a83285a34253805360326053a84286a2856052658282108150)) = box36653_14_gram607_run0 := by decide +kernel

private def box36653_14_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram607_run0.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313150312053a83285a34253805360))).map Grid.toRows)
private def box36653_14_gram607_run8 : Option (Grid 11) := box36653_14_gram607_run8Rows.map Grid.ofRows
private theorem box36653_14_gram607_run8_eq : (box36653_14_gram607_run0.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313150312053a83285a34253805360)) = box36653_14_gram607_run8 := by decide +kernel

private def box36653_14_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram607_run8.bind (run row36653Orientation.signs 4 0x325053a832a8a354))).map Grid.toRows)
private def box36653_14_gram607_run16 : Option (Grid 11) := box36653_14_gram607_run16Rows.map Grid.ofRows
private theorem box36653_14_gram607_run16_eq : (box36653_14_gram607_run8.bind (run row36653Orientation.signs 4 0x325053a832a8a354)) = box36653_14_gram607_run16 := by decide +kernel

private theorem box36653_14_gram607_run : box36653_14_gram606_left.bind (run row36653Orientation.signs 20 0x325053a832a8a35454313150312053a83285a34253805360326053a84286a2856052658282108150) = box36653_14_gram607_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x325053a832a8a35454313150312053a83285a34253805360326053a84286a2856052658282108150 box36653_14_gram607_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x325053a832a8a35454313150312053a83285a34253805360 box36653_14_gram607_run8_eq (box36653_14_gram607_run16_eq))

def box36653_14_gram607 : Tree 11 := .close 20 0x325053a832a8a35454313150312053a83285a34253805360326053a84286a2856052658282108150
private theorem box36653_14_gram607_checked : box36653_14_gram607.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram606_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram607_run (by decide +kernel)

private def box36653_14_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram606_right.bind (run row36653Orientation.signs 8 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a185508353808150215053a8a385508353a8a2855380))).map Grid.toRows)
private def box36653_14_gram608_run0 : Option (Grid 11) := box36653_14_gram608_run0Rows.map Grid.ofRows
private theorem box36653_14_gram608_run0_eq : (box36653_14_gram606_right.bind (run row36653Orientation.signs 8 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a185508353808150215053a8a385508353a8a2855380)) = box36653_14_gram608_run0 := by decide +kernel

private def box36653_14_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram608_run0.bind (run row36653Orientation.signs 8 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a18550835380))).map Grid.toRows)
private def box36653_14_gram608_run8 : Option (Grid 11) := box36653_14_gram608_run8Rows.map Grid.ofRows
private theorem box36653_14_gram608_run8_eq : (box36653_14_gram608_run0.bind (run row36653Orientation.signs 8 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a18550835380)) = box36653_14_gram608_run8 := by decide +kernel

private def box36653_14_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram608_run8.bind (run row36653Orientation.signs 8 0x83a5a385a354543153808530312053a832855083a32153802150))).map Grid.toRows)
private def box36653_14_gram608_run16 : Option (Grid 11) := box36653_14_gram608_run16Rows.map Grid.ofRows
private theorem box36653_14_gram608_run16_eq : (box36653_14_gram608_run8.bind (run row36653Orientation.signs 8 0x83a5a385a354543153808530312053a832855083a32153802150)) = box36653_14_gram608_run16 := by decide +kernel

private def box36653_14_gram608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram608_run16.bind (run row36653Orientation.signs 5 0x83a5a385a35454315380))).map Grid.toRows)
private def box36653_14_gram608_run24 : Option (Grid 11) := box36653_14_gram608_run24Rows.map Grid.ofRows
private theorem box36653_14_gram608_run24_eq : (box36653_14_gram608_run16.bind (run row36653Orientation.signs 5 0x83a5a385a35454315380)) = box36653_14_gram608_run24 := by decide +kernel

private theorem box36653_14_gram608_run : box36653_14_gram606_right.bind (run row36653Orientation.signs 29 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a185508353808150215053a8a385508353a8a2855380) = box36653_14_gram608_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a185508353808150215053a8a385508353a8a2855380 box36653_14_gram608_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a18550835380 box36653_14_gram608_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x83a5a385a354543153808530312053a832855083a32153802150 box36653_14_gram608_run16_eq (box36653_14_gram608_run24_eq)))

def box36653_14_gram608 : Tree 11 := .close 29 0x83a5a385a354543153808530312053a832855083a321538021503120821053a8a3853285a185508353808150215053a8a385508353a8a2855380
private theorem box36653_14_gram608_checked : box36653_14_gram608.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram606_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram608_run (by decide +kernel)

def box36653_14_gram606 : Tree 11 := .split 11 0xa3844380531042104083438031804083815243808210 5 8 (-77382656350752) box36653_14_gram607 box36653_14_gram608
private theorem box36653_14_gram606_checked : box36653_14_gram606.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram605_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram606_run box36653_14_gram606_left_eq box36653_14_gram606_right_eq box36653_14_gram607_checked box36653_14_gram608_checked

private def box36653_14_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram605_right.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a354543153203120541053a832a8a3424380326042104286a2856083408343808210))).map Grid.toRows)
private def box36653_14_gram609_run0 : Option (Grid 11) := box36653_14_gram609_run0Rows.map Grid.ofRows
private theorem box36653_14_gram609_run0_eq : (box36653_14_gram605_right.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a354543153203120541053a832a8a3424380326042104286a2856083408343808210)) = box36653_14_gram609_run0 := by decide +kernel

private def box36653_14_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram609_run0.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a354543153203120541053a832a8a3424380))).map Grid.toRows)
private def box36653_14_gram609_run8 : Option (Grid 11) := box36653_14_gram609_run8Rows.map Grid.ofRows
private theorem box36653_14_gram609_run8_eq : (box36653_14_gram609_run0.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a354543153203120541053a832a8a3424380)) = box36653_14_gram609_run8 := by decide +kernel

private def box36653_14_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram609_run8.bind (run row36653Orientation.signs 6 0x20535032325053a832a8a354))).map Grid.toRows)
private def box36653_14_gram609_run16 : Option (Grid 11) := box36653_14_gram609_run16Rows.map Grid.ofRows
private theorem box36653_14_gram609_run16_eq : (box36653_14_gram609_run8.bind (run row36653Orientation.signs 6 0x20535032325053a832a8a354)) = box36653_14_gram609_run16 := by decide +kernel

private theorem box36653_14_gram609_run : box36653_14_gram605_right.bind (run row36653Orientation.signs 22 0x20535032325053a832a8a354543153203120541053a832a8a3424380326042104286a2856083408343808210) = box36653_14_gram609_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x20535032325053a832a8a354543153203120541053a832a8a3424380326042104286a2856083408343808210 box36653_14_gram609_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x20535032325053a832a8a354543153203120541053a832a8a3424380 box36653_14_gram609_run8_eq (box36653_14_gram609_run16_eq))

def box36653_14_gram609 : Tree 11 := .close 22 0x20535032325053a832a8a354543153203120541053a832a8a3424380326042104286a2856083408343808210
private theorem box36653_14_gram609_checked : box36653_14_gram609.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram605_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram609_run (by decide +kernel)

def box36653_14_gram605 : Tree 11 := .split 1 0x2150 0 8 (176009099206376) box36653_14_gram606 box36653_14_gram609
private theorem box36653_14_gram605_checked : box36653_14_gram605.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram604_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram605_run box36653_14_gram605_left_eq box36653_14_gram605_right_eq box36653_14_gram606_checked box36653_14_gram609_checked

private def box36653_14_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram604_right.bind (run row36653Orientation.signs 3 0x813040512150))).map Grid.toRows)
private def box36653_14_gram610_run0 : Option (Grid 11) := box36653_14_gram610_run0Rows.map Grid.ofRows
private theorem box36653_14_gram610_run0_eq : (box36653_14_gram604_right.bind (run row36653Orientation.signs 3 0x813040512150)) = box36653_14_gram610_run0 := by decide +kernel

private theorem box36653_14_gram610_run : box36653_14_gram604_right.bind (run row36653Orientation.signs 3 0x813040512150) = box36653_14_gram610_run0 :=
  box36653_14_gram610_run0_eq

private def box36653_14_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram610_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram610_left : Option (Grid 11) := box36653_14_gram610_leftRows.map Grid.ofRows
private theorem box36653_14_gram610_left_eq : splitChild? row36653Orientation.signs box36653_14_gram610_run0 0 0 0 8 (176009099206376) false = box36653_14_gram610_left := by decide +kernel

private def box36653_14_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram610_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram610_right : Option (Grid 11) := box36653_14_gram610_rightRows.map Grid.ofRows
private theorem box36653_14_gram610_right_eq : splitChild? row36653Orientation.signs box36653_14_gram610_run0 0 0 0 8 (176009099206376) true = box36653_14_gram610_right := by decide +kernel

private def box36653_14_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram610_left.bind (run row36653Orientation.signs 4 0xa384438040834380))).map Grid.toRows)
private def box36653_14_gram611_run0 : Option (Grid 11) := box36653_14_gram611_run0Rows.map Grid.ofRows
private theorem box36653_14_gram611_run0_eq : (box36653_14_gram610_left.bind (run row36653Orientation.signs 4 0xa384438040834380)) = box36653_14_gram611_run0 := by decide +kernel

private theorem box36653_14_gram611_run : box36653_14_gram610_left.bind (run row36653Orientation.signs 4 0xa384438040834380) = box36653_14_gram611_run0 :=
  box36653_14_gram611_run0_eq

private def box36653_14_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram611_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram611_left : Option (Grid 11) := box36653_14_gram611_leftRows.map Grid.ofRows
private theorem box36653_14_gram611_left_eq : splitChild? row36653Orientation.signs box36653_14_gram611_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram611_left := by decide +kernel

private def box36653_14_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram611_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram611_right : Option (Grid 11) := box36653_14_gram611_rightRows.map Grid.ofRows
private theorem box36653_14_gram611_right_eq : splitChild? row36653Orientation.signs box36653_14_gram611_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram611_right := by decide +kernel

private def box36653_14_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram611_left.bind (run row36653Orientation.signs 8 0x63414360316063506520612053a8a385438561532153605254313150653053a8a354543153603260652053a86052658031808150))).map Grid.toRows)
private def box36653_14_gram612_run0 : Option (Grid 11) := box36653_14_gram612_run0Rows.map Grid.ofRows
private theorem box36653_14_gram612_run0_eq : (box36653_14_gram611_left.bind (run row36653Orientation.signs 8 0x63414360316063506520612053a8a385438561532153605254313150653053a8a354543153603260652053a86052658031808150)) = box36653_14_gram612_run0 := by decide +kernel

private def box36653_14_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram612_run0.bind (run row36653Orientation.signs 8 0x63414360316063506520612053a8a385438561532153605254313150653053a8a3545431))).map Grid.toRows)
private def box36653_14_gram612_run8 : Option (Grid 11) := box36653_14_gram612_run8Rows.map Grid.ofRows
private theorem box36653_14_gram612_run8_eq : (box36653_14_gram612_run0.bind (run row36653Orientation.signs 8 0x63414360316063506520612053a8a385438561532153605254313150653053a8a3545431)) = box36653_14_gram612_run8 := by decide +kernel

private def box36653_14_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram612_run8.bind (run row36653Orientation.signs 8 0x63414360316063506520612053a8a38543856153))).map Grid.toRows)
private def box36653_14_gram612_run16 : Option (Grid 11) := box36653_14_gram612_run16Rows.map Grid.ofRows
private theorem box36653_14_gram612_run16_eq : (box36653_14_gram612_run8.bind (run row36653Orientation.signs 8 0x63414360316063506520612053a8a38543856153)) = box36653_14_gram612_run16 := by decide +kernel

private def box36653_14_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram612_run16.bind (run row36653Orientation.signs 2 0x63414360))).map Grid.toRows)
private def box36653_14_gram612_run24 : Option (Grid 11) := box36653_14_gram612_run24Rows.map Grid.ofRows
private theorem box36653_14_gram612_run24_eq : (box36653_14_gram612_run16.bind (run row36653Orientation.signs 2 0x63414360)) = box36653_14_gram612_run24 := by decide +kernel

private theorem box36653_14_gram612_run : box36653_14_gram611_left.bind (run row36653Orientation.signs 26 0x63414360316063506520612053a8a385438561532153605254313150653053a8a354543153603260652053a86052658031808150) = box36653_14_gram612_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x63414360316063506520612053a8a385438561532153605254313150653053a8a354543153603260652053a86052658031808150 box36653_14_gram612_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x63414360316063506520612053a8a385438561532153605254313150653053a8a3545431 box36653_14_gram612_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x63414360316063506520612053a8a38543856153 box36653_14_gram612_run16_eq (box36653_14_gram612_run24_eq)))

def box36653_14_gram612 : Tree 11 := .close 26 0x63414360316063506520612053a8a385438561532153605254313150653053a8a354543153603260652053a86052658031808150
private theorem box36653_14_gram612_checked : box36653_14_gram612.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram611_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram612_run (by decide +kernel)

private def box36653_14_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram611_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram613_run0 : Option (Grid 11) := box36653_14_gram613_run0Rows.map Grid.ofRows
private theorem box36653_14_gram613_run0_eq : (box36653_14_gram611_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram613_run0 := by decide +kernel

private theorem box36653_14_gram613_run : box36653_14_gram611_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram613_run0 :=
  box36653_14_gram613_run0_eq

private def box36653_14_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram613_run0 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram613_left : Option (Grid 11) := box36653_14_gram613_leftRows.map Grid.ofRows
private theorem box36653_14_gram613_left_eq : splitChild? row36653Orientation.signs box36653_14_gram613_run0 0 0 0 5 (139024183135517) false = box36653_14_gram613_left := by decide +kernel

private def box36653_14_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram613_run0 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram613_right : Option (Grid 11) := box36653_14_gram613_rightRows.map Grid.ofRows
private theorem box36653_14_gram613_right_eq : splitChild? row36653Orientation.signs box36653_14_gram613_run0 0 0 0 5 (139024183135517) true = box36653_14_gram613_right := by decide +kernel

private def box36653_14_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram613_left.bind (run row36653Orientation.signs 8 0x325053a83285a354543153803180825081505340))).map Grid.toRows)
private def box36653_14_gram614_run0 : Option (Grid 11) := box36653_14_gram614_run0Rows.map Grid.ofRows
private theorem box36653_14_gram614_run0_eq : (box36653_14_gram613_left.bind (run row36653Orientation.signs 8 0x325053a83285a354543153803180825081505340)) = box36653_14_gram614_run0 := by decide +kernel

private def box36653_14_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram614_run0.bind (run row36653Orientation.signs 2 0x325053a8))).map Grid.toRows)
private def box36653_14_gram614_run8 : Option (Grid 11) := box36653_14_gram614_run8Rows.map Grid.ofRows
private theorem box36653_14_gram614_run8_eq : (box36653_14_gram614_run0.bind (run row36653Orientation.signs 2 0x325053a8)) = box36653_14_gram614_run8 := by decide +kernel

private theorem box36653_14_gram614_run : box36653_14_gram613_left.bind (run row36653Orientation.signs 10 0x325053a83285a354543153803180825081505340) = box36653_14_gram614_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x325053a83285a354543153803180825081505340 box36653_14_gram614_run0_eq (box36653_14_gram614_run8_eq)

def box36653_14_gram614 : Tree 11 := .close 10 0x325053a83285a354543153803180825081505340
private theorem box36653_14_gram614_checked : box36653_14_gram614.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram613_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram614_run (by decide +kernel)

private def box36653_14_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram613_right.bind (run row36653Orientation.signs 8 0x2053325131505320312053a83285a354538053603260821053a8a354605265808150215053405410))).map Grid.toRows)
private def box36653_14_gram615_run0 : Option (Grid 11) := box36653_14_gram615_run0Rows.map Grid.ofRows
private theorem box36653_14_gram615_run0_eq : (box36653_14_gram613_right.bind (run row36653Orientation.signs 8 0x2053325131505320312053a83285a354538053603260821053a8a354605265808150215053405410)) = box36653_14_gram615_run0 := by decide +kernel

private def box36653_14_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram615_run0.bind (run row36653Orientation.signs 8 0x2053325131505320312053a83285a3545380536032608210))).map Grid.toRows)
private def box36653_14_gram615_run8 : Option (Grid 11) := box36653_14_gram615_run8Rows.map Grid.ofRows
private theorem box36653_14_gram615_run8_eq : (box36653_14_gram615_run0.bind (run row36653Orientation.signs 8 0x2053325131505320312053a83285a3545380536032608210)) = box36653_14_gram615_run8 := by decide +kernel

private def box36653_14_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram615_run8.bind (run row36653Orientation.signs 4 0x2053325131505320))).map Grid.toRows)
private def box36653_14_gram615_run16 : Option (Grid 11) := box36653_14_gram615_run16Rows.map Grid.ofRows
private theorem box36653_14_gram615_run16_eq : (box36653_14_gram615_run8.bind (run row36653Orientation.signs 4 0x2053325131505320)) = box36653_14_gram615_run16 := by decide +kernel

private theorem box36653_14_gram615_run : box36653_14_gram613_right.bind (run row36653Orientation.signs 20 0x2053325131505320312053a83285a354538053603260821053a8a354605265808150215053405410) = box36653_14_gram615_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x2053325131505320312053a83285a354538053603260821053a8a354605265808150215053405410 box36653_14_gram615_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x2053325131505320312053a83285a3545380536032608210 box36653_14_gram615_run8_eq (box36653_14_gram615_run16_eq))

def box36653_14_gram615 : Tree 11 := .close 20 0x2053325131505320312053a83285a354538053603260821053a8a354605265808150215053405410
private theorem box36653_14_gram615_checked : box36653_14_gram615.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram613_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram615_run (by decide +kernel)

def box36653_14_gram613 : Tree 11 := .split 1 0x53a8 0 5 (139024183135517) box36653_14_gram614 box36653_14_gram615
private theorem box36653_14_gram613_checked : box36653_14_gram613.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram611_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram613_run box36653_14_gram613_left_eq box36653_14_gram613_right_eq box36653_14_gram614_checked box36653_14_gram615_checked

def box36653_14_gram611 : Tree 11 := .split 4 0xa384438040834380 5 8 (-77382656350752) box36653_14_gram612 box36653_14_gram613
private theorem box36653_14_gram611_checked : box36653_14_gram611.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram610_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram611_run box36653_14_gram611_left_eq box36653_14_gram611_right_eq box36653_14_gram612_checked box36653_14_gram613_checked

private def box36653_14_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram610_right.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286a285a384408381526052658043808210))).map Grid.toRows)
private def box36653_14_gram616_run0 : Option (Grid 11) := box36653_14_gram616_run0Rows.map Grid.ofRows
private theorem box36653_14_gram616_run0_eq : (box36653_14_gram610_right.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286a285a384408381526052658043808210)) = box36653_14_gram616_run0 := by decide +kernel

private def box36653_14_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram616_run0.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286))).map Grid.toRows)
private def box36653_14_gram616_run8 : Option (Grid 11) := box36653_14_gram616_run8Rows.map Grid.ofRows
private theorem box36653_14_gram616_run8_eq : (box36653_14_gram616_run0.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286)) = box36653_14_gram616_run8 := by decide +kernel

private def box36653_14_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram616_run8.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a34264314380318053608260))).map Grid.toRows)
private def box36653_14_gram616_run16 : Option (Grid 11) := box36653_14_gram616_run16Rows.map Grid.ofRows
private theorem box36653_14_gram616_run16_eq : (box36653_14_gram616_run8.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a34264314380318053608260)) = box36653_14_gram616_run16 := by decide +kernel

private def box36653_14_gram616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram616_run16.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a3544063))).map Grid.toRows)
private def box36653_14_gram616_run24 : Option (Grid 11) := box36653_14_gram616_run24Rows.map Grid.ofRows
private theorem box36653_14_gram616_run24_eq : (box36653_14_gram616_run16.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a3544063)) = box36653_14_gram616_run24 := by decide +kernel

private def box36653_14_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram616_run24.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a4536453815361536543614354318160316065205320612031204385614360526531543143803260))).map Grid.toRows)
private def box36653_14_gram616_run32 : Option (Grid 11) := box36653_14_gram616_run32Rows.map Grid.ofRows
private theorem box36653_14_gram616_run32_eq : (box36653_14_gram616_run24.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a4536453815361536543614354318160316065205320612031204385614360526531543143803260)) = box36653_14_gram616_run32 := by decide +kernel

private def box36653_14_gram616_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram616_run32.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120))).map Grid.toRows)
private def box36653_14_gram616_run40 : Option (Grid 11) := box36653_14_gram616_run40Rows.map Grid.ofRows
private theorem box36653_14_gram616_run40_eq : (box36653_14_gram616_run32.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120)) = box36653_14_gram616_run40 := by decide +kernel

private def box36653_14_gram616_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram616_run40.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a453645381536153))).map Grid.toRows)
private def box36653_14_gram616_run48 : Option (Grid 11) := box36653_14_gram616_run48Rows.map Grid.ofRows
private theorem box36653_14_gram616_run48_eq : (box36653_14_gram616_run40.bind (run row36653Orientation.signs 8 0x316553a4658461848164a354a453645381536153)) = box36653_14_gram616_run48 := by decide +kernel

private def box36653_14_gram616_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram616_run48.bind (run row36653Orientation.signs 2 0x316553a4))).map Grid.toRows)
private def box36653_14_gram616_run56 : Option (Grid 11) := box36653_14_gram616_run56Rows.map Grid.ofRows
private theorem box36653_14_gram616_run56_eq : (box36653_14_gram616_run48.bind (run row36653Orientation.signs 2 0x316553a4)) = box36653_14_gram616_run56 := by decide +kernel

private theorem box36653_14_gram616_run : box36653_14_gram610_right.bind (run row36653Orientation.signs 58 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286a285a384408381526052658043808210) = box36653_14_gram616_run56 :=
  run_from_eq row36653Orientation.signs 8 50 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286a285a384408381526052658043808210 box36653_14_gram616_run0_eq (run_from_eq row36653Orientation.signs 8 42 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286 box36653_14_gram616_run8_eq (run_from_eq row36653Orientation.signs 8 34 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a34264314380318053608260 box36653_14_gram616_run16_eq (run_from_eq row36653Orientation.signs 8 26 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a3544063 box36653_14_gram616_run24_eq (run_from_eq row36653Orientation.signs 8 18 0x316553a4658461848164a354a4536453815361536543614354318160316065205320612031204385614360526531543143803260 box36653_14_gram616_run32_eq (run_from_eq row36653Orientation.signs 8 10 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120 box36653_14_gram616_run40_eq (run_from_eq row36653Orientation.signs 8 2 0x316553a4658461848164a354a453645381536153 box36653_14_gram616_run48_eq (box36653_14_gram616_run56_eq)))))))

def box36653_14_gram616 : Tree 11 := .close 58 0x316553a4658461848164a354a45364538153615365436143543181603160652053206120312043856143605265315431438032603160325053a832a8a2856184a354406381526052a3426431438031805360826081606150652061205410421053a84286a285a384408381526052658043808210
private theorem box36653_14_gram616_checked : box36653_14_gram616.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram610_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram616_run (by decide +kernel)

def box36653_14_gram610 : Tree 11 := .split 3 0x813040512150 0 8 (176009099206376) box36653_14_gram611 box36653_14_gram616
private theorem box36653_14_gram610_checked : box36653_14_gram610.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram604_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram610_run box36653_14_gram610_left_eq box36653_14_gram610_right_eq box36653_14_gram611_checked box36653_14_gram616_checked

def box36653_14_gram604 : Tree 11 := .split 0 0x0 0 5 (126695877778564) box36653_14_gram605 box36653_14_gram610
private theorem box36653_14_gram604_checked : box36653_14_gram604.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram603_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram604_run box36653_14_gram604_left_eq box36653_14_gram604_right_eq box36653_14_gram605_checked box36653_14_gram610_checked

private def box36653_14_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram603_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram617_run0 : Option (Grid 11) := box36653_14_gram617_run0Rows.map Grid.ofRows
private theorem box36653_14_gram617_run0_eq : (box36653_14_gram603_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram617_run0 := by decide +kernel

private theorem box36653_14_gram617_run : box36653_14_gram603_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram617_run0 :=
  box36653_14_gram617_run0_eq

private def box36653_14_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram617_run0 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram617_left : Option (Grid 11) := box36653_14_gram617_leftRows.map Grid.ofRows
private theorem box36653_14_gram617_left_eq : splitChild? row36653Orientation.signs box36653_14_gram617_run0 0 0 0 5 (126695877778564) false = box36653_14_gram617_left := by decide +kernel

private def box36653_14_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram617_run0 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram617_right : Option (Grid 11) := box36653_14_gram617_rightRows.map Grid.ofRows
private theorem box36653_14_gram617_right_eq : splitChild? row36653Orientation.signs box36653_14_gram617_run0 0 0 0 5 (126695877778564) true = box36653_14_gram617_right := by decide +kernel

private def box36653_14_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram617_left.bind (run row36653Orientation.signs 4 0x8152821021505320))).map Grid.toRows)
private def box36653_14_gram618_run0 : Option (Grid 11) := box36653_14_gram618_run0Rows.map Grid.ofRows
private theorem box36653_14_gram618_run0_eq : (box36653_14_gram617_left.bind (run row36653Orientation.signs 4 0x8152821021505320)) = box36653_14_gram618_run0 := by decide +kernel

private theorem box36653_14_gram618_run : box36653_14_gram617_left.bind (run row36653Orientation.signs 4 0x8152821021505320) = box36653_14_gram618_run0 :=
  box36653_14_gram618_run0_eq

private def box36653_14_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram618_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram618_left : Option (Grid 11) := box36653_14_gram618_leftRows.map Grid.ofRows
private theorem box36653_14_gram618_left_eq : splitChild? row36653Orientation.signs box36653_14_gram618_run0 0 0 0 8 (176009099206376) false = box36653_14_gram618_left := by decide +kernel

private def box36653_14_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram618_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram618_right : Option (Grid 11) := box36653_14_gram618_rightRows.map Grid.ofRows
private theorem box36653_14_gram618_right_eq : splitChild? row36653Orientation.signs box36653_14_gram618_run0 0 0 0 8 (176009099206376) true = box36653_14_gram618_right := by decide +kernel

private def box36653_14_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram618_left.bind (run row36653Orientation.signs 2 0x40834380))).map Grid.toRows)
private def box36653_14_gram619_run0 : Option (Grid 11) := box36653_14_gram619_run0Rows.map Grid.ofRows
private theorem box36653_14_gram619_run0_eq : (box36653_14_gram618_left.bind (run row36653Orientation.signs 2 0x40834380)) = box36653_14_gram619_run0 := by decide +kernel

private theorem box36653_14_gram619_run : box36653_14_gram618_left.bind (run row36653Orientation.signs 2 0x40834380) = box36653_14_gram619_run0 :=
  box36653_14_gram619_run0_eq

private def box36653_14_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram619_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram619_left : Option (Grid 11) := box36653_14_gram619_leftRows.map Grid.ofRows
private theorem box36653_14_gram619_left_eq : splitChild? row36653Orientation.signs box36653_14_gram619_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram619_left := by decide +kernel

private def box36653_14_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram619_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram619_right : Option (Grid 11) := box36653_14_gram619_rightRows.map Grid.ofRows
private theorem box36653_14_gram619_right_eq : splitChild? row36653Orientation.signs box36653_14_gram619_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram619_right := by decide +kernel

private def box36653_14_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram619_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram620_run0 : Option (Grid 11) := box36653_14_gram620_run0Rows.map Grid.ofRows
private theorem box36653_14_gram620_run0_eq : (box36653_14_gram619_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram620_run0 := by decide +kernel

private theorem box36653_14_gram620_run : box36653_14_gram619_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram620_run0 :=
  box36653_14_gram620_run0_eq

def box36653_14_gram620 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram620_checked : box36653_14_gram620.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram619_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram620_run (by decide +kernel)

private def box36653_14_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram619_right.bind (run row36653Orientation.signs 8 0x853053a4a35443805410a385405154805380))).map Grid.toRows)
private def box36653_14_gram621_run0 : Option (Grid 11) := box36653_14_gram621_run0Rows.map Grid.ofRows
private theorem box36653_14_gram621_run0_eq : (box36653_14_gram619_right.bind (run row36653Orientation.signs 8 0x853053a4a35443805410a385405154805380)) = box36653_14_gram621_run0 := by decide +kernel

private def box36653_14_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram621_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_14_gram621_run8 : Option (Grid 11) := box36653_14_gram621_run8Rows.map Grid.ofRows
private theorem box36653_14_gram621_run8_eq : (box36653_14_gram621_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_14_gram621_run8 := by decide +kernel

private theorem box36653_14_gram621_run : box36653_14_gram619_right.bind (run row36653Orientation.signs 9 0x853053a4a35443805410a385405154805380) = box36653_14_gram621_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a4a35443805410a385405154805380 box36653_14_gram621_run0_eq (box36653_14_gram621_run8_eq)

def box36653_14_gram621 : Tree 11 := .close 9 0x853053a4a35443805410a385405154805380
private theorem box36653_14_gram621_checked : box36653_14_gram621.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram619_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram621_run (by decide +kernel)

def box36653_14_gram619 : Tree 11 := .split 2 0x40834380 5 8 (-28069434922940) box36653_14_gram620 box36653_14_gram621
private theorem box36653_14_gram619_checked : box36653_14_gram619.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram618_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram619_run box36653_14_gram619_left_eq box36653_14_gram619_right_eq box36653_14_gram620_checked box36653_14_gram621_checked

private def box36653_14_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram618_right.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410438540836143643154104210438561846483408354104385408343805360612054106083408365824380318081508210))).map Grid.toRows)
private def box36653_14_gram622_run0 : Option (Grid 11) := box36653_14_gram622_run0Rows.map Grid.ofRows
private theorem box36653_14_gram622_run0_eq : (box36653_14_gram618_right.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410438540836143643154104210438561846483408354104385408343805360612054106083408365824380318081508210)) = box36653_14_gram622_run0 := by decide +kernel

private def box36653_14_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run0.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a38440836143605253603160651054104385408361436052316065105410438540836143316054104385408361435360316065105410438540836143316054104385408361436431541042104385618464834083541043854083438053606120))).map Grid.toRows)
private def box36653_14_gram622_run8 : Option (Grid 11) := box36653_14_gram622_run8Rows.map Grid.ofRows
private theorem box36653_14_gram622_run8_eq : (box36653_14_gram622_run0.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a38440836143605253603160651054104385408361436052316065105410438540836143316054104385408361435360316065105410438540836143316054104385408361436431541042104385618464834083541043854083438053606120)) = box36653_14_gram622_run8 := by decide +kernel

private def box36653_14_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run8.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a384408361436052536031606510541043854083614360523160651054104385408361433160541043854083614353603160651054104385408361433160541043854083614364315410421043856184))).map Grid.toRows)
private def box36653_14_gram622_run16 : Option (Grid 11) := box36653_14_gram622_run16Rows.map Grid.ofRows
private theorem box36653_14_gram622_run16_eq : (box36653_14_gram622_run8.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a384408361436052536031606510541043854083614360523160651054104385408361433160541043854083614353603160651054104385408361433160541043854083614364315410421043856184)) = box36653_14_gram622_run16 := by decide +kernel

private def box36653_14_gram622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run16.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410))).map Grid.toRows)
private def box36653_14_gram622_run24 : Option (Grid 11) := box36653_14_gram622_run24Rows.map Grid.ofRows
private theorem box36653_14_gram622_run24_eq : (box36653_14_gram622_run16.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410)) = box36653_14_gram622_run24 := by decide +kernel

private def box36653_14_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run24.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a38440836143605253603160651054104385408361436052316065105410438540836143316054104385408361435360))).map Grid.toRows)
private def box36653_14_gram622_run32 : Option (Grid 11) := box36653_14_gram622_run32Rows.map Grid.ofRows
private theorem box36653_14_gram622_run32_eq : (box36653_14_gram622_run24.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a38440836143605253603160651054104385408361436052316065105410438540836143316054104385408361435360)) = box36653_14_gram622_run32 := by decide +kernel

private def box36653_14_gram622_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run32.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a384408361436052536031606510541043854083614360523160651054104385))).map Grid.toRows)
private def box36653_14_gram622_run40 : Option (Grid 11) := box36653_14_gram622_run40Rows.map Grid.ofRows
private theorem box36653_14_gram622_run40_eq : (box36653_14_gram622_run32.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a384408361436052536031606510541043854083614360523160651054104385)) = box36653_14_gram622_run40 := by decide +kernel

private def box36653_14_gram622_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run40.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410))).map Grid.toRows)
private def box36653_14_gram622_run48 : Option (Grid 11) := box36653_14_gram622_run48Rows.map Grid.ofRows
private theorem box36653_14_gram622_run48_eq : (box36653_14_gram622_run40.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410)) = box36653_14_gram622_run48 := by decide +kernel

private def box36653_14_gram622_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run48.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385))).map Grid.toRows)
private def box36653_14_gram622_run56 : Option (Grid 11) := box36653_14_gram622_run56Rows.map Grid.ofRows
private theorem box36653_14_gram622_run56_eq : (box36653_14_gram622_run48.bind (run row36653Orientation.signs 8 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385)) = box36653_14_gram622_run56 := by decide +kernel

private def box36653_14_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run56.bind (run row36653Orientation.signs 8 0x92864286438553a49864a354614360526431543153603160651043856143615260525431536031606510))).map Grid.toRows)
private def box36653_14_gram622_run64 : Option (Grid 11) := box36653_14_gram622_run64Rows.map Grid.ofRows
private theorem box36653_14_gram622_run64_eq : (box36653_14_gram622_run56.bind (run row36653Orientation.signs 8 0x92864286438553a49864a354614360526431543153603160651043856143615260525431536031606510)) = box36653_14_gram622_run64 := by decide +kernel

private def box36653_14_gram622_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run64.bind (run row36653Orientation.signs 8 0x92864286438553a49864a3546143605264315431536031606510))).map Grid.toRows)
private def box36653_14_gram622_run72 : Option (Grid 11) := box36653_14_gram622_run72Rows.map Grid.ofRows
private theorem box36653_14_gram622_run72_eq : (box36653_14_gram622_run64.bind (run row36653Orientation.signs 8 0x92864286438553a49864a3546143605264315431536031606510)) = box36653_14_gram622_run72 := by decide +kernel

private def box36653_14_gram622_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_run72.bind (run row36653Orientation.signs 5 0x92864286438553a49864))).map Grid.toRows)
private def box36653_14_gram622_run80 : Option (Grid 11) := box36653_14_gram622_run80Rows.map Grid.ofRows
private theorem box36653_14_gram622_run80_eq : (box36653_14_gram622_run72.bind (run row36653Orientation.signs 5 0x92864286438553a49864)) = box36653_14_gram622_run80 := by decide +kernel

private theorem box36653_14_gram622_run : box36653_14_gram618_right.bind (run row36653Orientation.signs 85 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410438540836143643154104210438561846483408354104385408343805360612054106083408365824380318081508210) = box36653_14_gram622_run80 :=
  run_from_eq row36653Orientation.signs 8 77 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410438540836143643154104210438561846483408354104385408343805360612054106083408365824380318081508210 box36653_14_gram622_run0_eq (run_from_eq row36653Orientation.signs 8 69 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a38440836143605253603160651054104385408361436052316065105410438540836143316054104385408361435360316065105410438540836143316054104385408361436431541042104385618464834083541043854083438053606120 box36653_14_gram622_run8_eq (run_from_eq row36653Orientation.signs 8 61 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a384408361436052536031606510541043854083614360523160651054104385408361433160541043854083614353603160651054104385408361433160541043854083614364315410421043856184 box36653_14_gram622_run16_eq (run_from_eq row36653Orientation.signs 8 53 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410 box36653_14_gram622_run24_eq (run_from_eq row36653Orientation.signs 8 45 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a38440836143605253603160651054104385408361436052316065105410438540836143316054104385408361435360 box36653_14_gram622_run32_eq (run_from_eq row36653Orientation.signs 8 37 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a384408361436052536031606510541043854083614360523160651054104385 box36653_14_gram622_run40_eq (run_from_eq row36653Orientation.signs 8 29 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410 box36653_14_gram622_run48_eq (run_from_eq row36653Orientation.signs 8 21 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385 box36653_14_gram622_run56_eq (run_from_eq row36653Orientation.signs 8 13 0x92864286438553a49864a354614360526431543153603160651043856143615260525431536031606510 box36653_14_gram622_run64_eq (run_from_eq row36653Orientation.signs 8 5 0x92864286438553a49864a3546143605264315431536031606510 box36653_14_gram622_run72_eq (box36653_14_gram622_run80_eq))))))))))

private def box36653_14_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram622_run80 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram622_left : Option (Grid 11) := box36653_14_gram622_leftRows.map Grid.ofRows
private theorem box36653_14_gram622_left_eq : splitChild? row36653Orientation.signs box36653_14_gram622_run80 0 0 5 8 (-28069434922940) false = box36653_14_gram622_left := by decide +kernel

private def box36653_14_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram622_run80 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram622_right : Option (Grid 11) := box36653_14_gram622_rightRows.map Grid.ofRows
private theorem box36653_14_gram622_right_eq : splitChild? row36653Orientation.signs box36653_14_gram622_run80 0 0 5 8 (-28069434922940) true = box36653_14_gram622_right := by decide +kernel

private def box36653_14_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_left.bind (run row36653Orientation.signs 8 0x4296928642859854825495626531643154313160))).map Grid.toRows)
private def box36653_14_gram623_run0 : Option (Grid 11) := box36653_14_gram623_run0Rows.map Grid.ofRows
private theorem box36653_14_gram623_run0_eq : (box36653_14_gram622_left.bind (run row36653Orientation.signs 8 0x4296928642859854825495626531643154313160)) = box36653_14_gram623_run0 := by decide +kernel

private def box36653_14_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram623_run0.bind (run row36653Orientation.signs 2 0x42969286))).map Grid.toRows)
private def box36653_14_gram623_run8 : Option (Grid 11) := box36653_14_gram623_run8Rows.map Grid.ofRows
private theorem box36653_14_gram623_run8_eq : (box36653_14_gram623_run0.bind (run row36653Orientation.signs 2 0x42969286)) = box36653_14_gram623_run8 := by decide +kernel

private theorem box36653_14_gram623_run : box36653_14_gram622_left.bind (run row36653Orientation.signs 10 0x4296928642859854825495626531643154313160) = box36653_14_gram623_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4296928642859854825495626531643154313160 box36653_14_gram623_run0_eq (box36653_14_gram623_run8_eq)

def box36653_14_gram623 : Tree 11 := .close 10 0x4296928642859854825495626531643154313160
private theorem box36653_14_gram623_checked : box36653_14_gram623.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram622_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram623_run (by decide +kernel)

private def box36653_14_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram622_right.bind (run row36653Orientation.signs 8 0x318481545483816361435431538031608530))).map Grid.toRows)
private def box36653_14_gram624_run0 : Option (Grid 11) := box36653_14_gram624_run0Rows.map Grid.ofRows
private theorem box36653_14_gram624_run0_eq : (box36653_14_gram622_right.bind (run row36653Orientation.signs 8 0x318481545483816361435431538031608530)) = box36653_14_gram624_run0 := by decide +kernel

private def box36653_14_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram624_run0.bind (run row36653Orientation.signs 1 0x3184))).map Grid.toRows)
private def box36653_14_gram624_run8 : Option (Grid 11) := box36653_14_gram624_run8Rows.map Grid.ofRows
private theorem box36653_14_gram624_run8_eq : (box36653_14_gram624_run0.bind (run row36653Orientation.signs 1 0x3184)) = box36653_14_gram624_run8 := by decide +kernel

private theorem box36653_14_gram624_run : box36653_14_gram622_right.bind (run row36653Orientation.signs 9 0x318481545483816361435431538031608530) = box36653_14_gram624_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x318481545483816361435431538031608530 box36653_14_gram624_run0_eq (box36653_14_gram624_run8_eq)

def box36653_14_gram624 : Tree 11 := .close 9 0x318481545483816361435431538031608530
private theorem box36653_14_gram624_checked : box36653_14_gram624.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram622_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram624_run (by decide +kernel)

def box36653_14_gram622 : Tree 11 := .split 85 0x92864286438553a49864a35461436052643154315360316065104385614361526052543153603160651043856143605253603160651054104385a3844083614360525360316065105410438540836143605231606510541043854083614331605410438540836143536031606510541043854083614331605410438540836143643154104210438561846483408354104385408343805360612054106083408365824380318081508210 5 8 (-28069434922940) box36653_14_gram623 box36653_14_gram624
private theorem box36653_14_gram622_checked : box36653_14_gram622.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram618_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram622_run box36653_14_gram622_left_eq box36653_14_gram622_right_eq box36653_14_gram623_checked box36653_14_gram624_checked

def box36653_14_gram618 : Tree 11 := .split 4 0x8152821021505320 0 8 (176009099206376) box36653_14_gram619 box36653_14_gram622
private theorem box36653_14_gram618_checked : box36653_14_gram618.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram617_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram618_run box36653_14_gram618_left_eq box36653_14_gram618_right_eq box36653_14_gram619_checked box36653_14_gram622_checked

private def box36653_14_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram617_right.bind (run row36653Orientation.signs 5 0x81526120821040512150))).map Grid.toRows)
private def box36653_14_gram625_run0 : Option (Grid 11) := box36653_14_gram625_run0Rows.map Grid.ofRows
private theorem box36653_14_gram625_run0_eq : (box36653_14_gram617_right.bind (run row36653Orientation.signs 5 0x81526120821040512150)) = box36653_14_gram625_run0 := by decide +kernel

private theorem box36653_14_gram625_run : box36653_14_gram617_right.bind (run row36653Orientation.signs 5 0x81526120821040512150) = box36653_14_gram625_run0 :=
  box36653_14_gram625_run0_eq

private def box36653_14_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram625_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram625_left : Option (Grid 11) := box36653_14_gram625_leftRows.map Grid.ofRows
private theorem box36653_14_gram625_left_eq : splitChild? row36653Orientation.signs box36653_14_gram625_run0 0 0 0 8 (176009099206376) false = box36653_14_gram625_left := by decide +kernel

private def box36653_14_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram625_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram625_right : Option (Grid 11) := box36653_14_gram625_rightRows.map Grid.ofRows
private theorem box36653_14_gram625_right_eq : splitChild? row36653Orientation.signs box36653_14_gram625_run0 0 0 0 8 (176009099206376) true = box36653_14_gram625_right := by decide +kernel

private def box36653_14_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram625_left.bind (run row36653Orientation.signs 8 0x54106184408364314385538054105310618464834083438031808150))).map Grid.toRows)
private def box36653_14_gram626_run0 : Option (Grid 11) := box36653_14_gram626_run0Rows.map Grid.ofRows
private theorem box36653_14_gram626_run0_eq : (box36653_14_gram625_left.bind (run row36653Orientation.signs 8 0x54106184408364314385538054105310618464834083438031808150)) = box36653_14_gram626_run0 := by decide +kernel

private def box36653_14_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram626_run0.bind (run row36653Orientation.signs 6 0x541061844083643143855380))).map Grid.toRows)
private def box36653_14_gram626_run8 : Option (Grid 11) := box36653_14_gram626_run8Rows.map Grid.ofRows
private theorem box36653_14_gram626_run8_eq : (box36653_14_gram626_run0.bind (run row36653Orientation.signs 6 0x541061844083643143855380)) = box36653_14_gram626_run8 := by decide +kernel

private theorem box36653_14_gram626_run : box36653_14_gram625_left.bind (run row36653Orientation.signs 14 0x54106184408364314385538054105310618464834083438031808150) = box36653_14_gram626_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x54106184408364314385538054105310618464834083438031808150 box36653_14_gram626_run0_eq (box36653_14_gram626_run8_eq)

private def box36653_14_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram626_run8 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram626_left : Option (Grid 11) := box36653_14_gram626_leftRows.map Grid.ofRows
private theorem box36653_14_gram626_left_eq : splitChild? row36653Orientation.signs box36653_14_gram626_run8 0 0 5 8 (-28069434922940) false = box36653_14_gram626_left := by decide +kernel

private def box36653_14_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram626_run8 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram626_right : Option (Grid 11) := box36653_14_gram626_rightRows.map Grid.ofRows
private theorem box36653_14_gram626_right_eq : splitChild? row36653Orientation.signs box36653_14_gram626_run8 0 0 5 8 (-28069434922940) true = box36653_14_gram626_right := by decide +kernel

private def box36653_14_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram626_left.bind (run row36653Orientation.signs 8 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385a35461436431543153a84385a3845380))).map Grid.toRows)
private def box36653_14_gram627_run0 : Option (Grid 11) := box36653_14_gram627_run0Rows.map Grid.ofRows
private theorem box36653_14_gram627_run0_eq : (box36653_14_gram626_left.bind (run row36653Orientation.signs 8 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385a35461436431543153a84385a3845380)) = box36653_14_gram627_run0 := by decide +kernel

private def box36653_14_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram627_run0.bind (run row36653Orientation.signs 8 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385))).map Grid.toRows)
private def box36653_14_gram627_run8 : Option (Grid 11) := box36653_14_gram627_run8Rows.map Grid.ofRows
private theorem box36653_14_gram627_run8_eq : (box36653_14_gram627_run0.bind (run row36653Orientation.signs 8 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385)) = box36653_14_gram627_run8 := by decide +kernel

private def box36653_14_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram627_run8.bind (run row36653Orientation.signs 8 0x614061204086408564538053405360526531543153803160615021506520))).map Grid.toRows)
private def box36653_14_gram627_run16 : Option (Grid 11) := box36653_14_gram627_run16Rows.map Grid.ofRows
private theorem box36653_14_gram627_run16_eq : (box36653_14_gram627_run8.bind (run row36653Orientation.signs 8 0x614061204086408564538053405360526531543153803160615021506520)) = box36653_14_gram627_run16 := by decide +kernel

private def box36653_14_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram627_run16.bind (run row36653Orientation.signs 7 0x6140612040864085645380534053))).map Grid.toRows)
private def box36653_14_gram627_run24 : Option (Grid 11) := box36653_14_gram627_run24Rows.map Grid.ofRows
private theorem box36653_14_gram627_run24_eq : (box36653_14_gram627_run16.bind (run row36653Orientation.signs 7 0x6140612040864085645380534053)) = box36653_14_gram627_run24 := by decide +kernel

private theorem box36653_14_gram627_run : box36653_14_gram626_left.bind (run row36653Orientation.signs 31 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385a35461436431543153a84385a3845380) = box36653_14_gram627_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385a35461436431543153a84385a3845380 box36653_14_gram627_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385 box36653_14_gram627_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x614061204086408564538053405360526531543153803160615021506520 box36653_14_gram627_run16_eq (box36653_14_gram627_run24_eq)))

def box36653_14_gram627 : Tree 11 := .close 31 0x61406120408640856453805340536052653154315380316061502150652043855083614360526531543153a84385a35461436431543153a84385a3845380
private theorem box36653_14_gram627_checked : box36653_14_gram627.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram626_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram627_run (by decide +kernel)

private def box36653_14_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram626_right.bind (run row36653Orientation.signs 8 0x504154a0a0844083a043a052405154a84385a2855380))).map Grid.toRows)
private def box36653_14_gram628_run0 : Option (Grid 11) := box36653_14_gram628_run0Rows.map Grid.ofRows
private theorem box36653_14_gram628_run0_eq : (box36653_14_gram626_right.bind (run row36653Orientation.signs 8 0x504154a0a0844083a043a052405154a84385a2855380)) = box36653_14_gram628_run0 := by decide +kernel

private def box36653_14_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram628_run0.bind (run row36653Orientation.signs 3 0x504154a0a084))).map Grid.toRows)
private def box36653_14_gram628_run8 : Option (Grid 11) := box36653_14_gram628_run8Rows.map Grid.ofRows
private theorem box36653_14_gram628_run8_eq : (box36653_14_gram628_run0.bind (run row36653Orientation.signs 3 0x504154a0a084)) = box36653_14_gram628_run8 := by decide +kernel

private theorem box36653_14_gram628_run : box36653_14_gram626_right.bind (run row36653Orientation.signs 11 0x504154a0a0844083a043a052405154a84385a2855380) = box36653_14_gram628_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x504154a0a0844083a043a052405154a84385a2855380 box36653_14_gram628_run0_eq (box36653_14_gram628_run8_eq)

def box36653_14_gram628 : Tree 11 := .close 11 0x504154a0a0844083a043a052405154a84385a2855380
private theorem box36653_14_gram628_checked : box36653_14_gram628.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram626_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram628_run (by decide +kernel)

def box36653_14_gram626 : Tree 11 := .split 14 0x54106184408364314385538054105310618464834083438031808150 5 8 (-28069434922940) box36653_14_gram627 box36653_14_gram628
private theorem box36653_14_gram626_checked : box36653_14_gram626.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram625_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram626_run box36653_14_gram626_left_eq box36653_14_gram626_right_eq box36653_14_gram627_checked box36653_14_gram628_checked

private def box36653_14_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram625_right.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052536031606510541043854083614364315410438561844083438031805360643061205410608340836582815243808210))).map Grid.toRows)
private def box36653_14_gram629_run0 : Option (Grid 11) := box36653_14_gram629_run0Rows.map Grid.ofRows
private theorem box36653_14_gram629_run0_eq : (box36653_14_gram625_right.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052536031606510541043854083614364315410438561844083438031805360643061205410608340836582815243808210)) = box36653_14_gram629_run0 := by decide +kernel

private def box36653_14_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram629_run0.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a3546143506260525431536031606520651061436052316065104385614360525360316065105410438540836143643154104385618440834380318053606430))).map Grid.toRows)
private def box36653_14_gram629_run8 : Option (Grid 11) := box36653_14_gram629_run8Rows.map Grid.ofRows
private theorem box36653_14_gram629_run8_eq : (box36653_14_gram629_run0.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a3546143506260525431536031606520651061436052316065104385614360525360316065105410438540836143643154104385618440834380318053606430)) = box36653_14_gram629_run8 := by decide +kernel

private def box36653_14_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram629_run8.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a35461435062605254315360316065206510614360523160651043856143605253603160651054104385408361436431))).map Grid.toRows)
private def box36653_14_gram629_run16 : Option (Grid 11) := box36653_14_gram629_run16Rows.map Grid.ofRows
private theorem box36653_14_gram629_run16_eq : (box36653_14_gram629_run8.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a35461435062605254315360316065206510614360523160651043856143605253603160651054104385408361436431)) = box36653_14_gram629_run16 := by decide +kernel

private def box36653_14_gram629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram629_run16.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052))).map Grid.toRows)
private def box36653_14_gram629_run24 : Option (Grid 11) := box36653_14_gram629_run24Rows.map Grid.ofRows
private theorem box36653_14_gram629_run24_eq : (box36653_14_gram629_run16.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052)) = box36653_14_gram629_run24 := by decide +kernel

private def box36653_14_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram629_run24.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a3546143506260525431536031606520))).map Grid.toRows)
private def box36653_14_gram629_run32 : Option (Grid 11) := box36653_14_gram629_run32Rows.map Grid.ofRows
private theorem box36653_14_gram629_run32_eq : (box36653_14_gram629_run24.bind (run row36653Orientation.signs 8 0x64313160635061506520438553a4a3546143506260525431536031606520)) = box36653_14_gram629_run32 := by decide +kernel

private def box36653_14_gram629_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram629_run32.bind (run row36653Orientation.signs 7 0x64313160635061506520438553a4))).map Grid.toRows)
private def box36653_14_gram629_run40 : Option (Grid 11) := box36653_14_gram629_run40Rows.map Grid.ofRows
private theorem box36653_14_gram629_run40_eq : (box36653_14_gram629_run32.bind (run row36653Orientation.signs 7 0x64313160635061506520438553a4)) = box36653_14_gram629_run40 := by decide +kernel

private theorem box36653_14_gram629_run : box36653_14_gram625_right.bind (run row36653Orientation.signs 47 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052536031606510541043854083614364315410438561844083438031805360643061205410608340836582815243808210) = box36653_14_gram629_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052536031606510541043854083614364315410438561844083438031805360643061205410608340836582815243808210 box36653_14_gram629_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x64313160635061506520438553a4a3546143506260525431536031606520651061436052316065104385614360525360316065105410438540836143643154104385618440834380318053606430 box36653_14_gram629_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x64313160635061506520438553a4a35461435062605254315360316065206510614360523160651043856143605253603160651054104385408361436431 box36653_14_gram629_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052 box36653_14_gram629_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x64313160635061506520438553a4a3546143506260525431536031606520 box36653_14_gram629_run32_eq (box36653_14_gram629_run40_eq)))))

def box36653_14_gram629 : Tree 11 := .close 47 0x64313160635061506520438553a4a354614350626052543153603160652065106143605231606510438561436052536031606510541043854083614364315410438561844083438031805360643061205410608340836582815243808210
private theorem box36653_14_gram629_checked : box36653_14_gram629.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram625_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram629_run (by decide +kernel)

def box36653_14_gram625 : Tree 11 := .split 5 0x81526120821040512150 0 8 (176009099206376) box36653_14_gram626 box36653_14_gram629
private theorem box36653_14_gram625_checked : box36653_14_gram625.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram617_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram625_run box36653_14_gram625_left_eq box36653_14_gram625_right_eq box36653_14_gram626_checked box36653_14_gram629_checked

def box36653_14_gram617 : Tree 11 := .split 1 0x53a8 0 5 (126695877778564) box36653_14_gram618 box36653_14_gram625
private theorem box36653_14_gram617_checked : box36653_14_gram617.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram603_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram617_run box36653_14_gram617_left_eq box36653_14_gram617_right_eq box36653_14_gram618_checked box36653_14_gram625_checked

def box36653_14_gram603 : Tree 11 := .split 2 0x60834083 5 8 (-52726045636846) box36653_14_gram604 box36653_14_gram617
theorem box36653_14_gram603_checked : box36653_14_gram603.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram561_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram603_run box36653_14_gram603_left_eq box36653_14_gram603_right_eq box36653_14_gram604_checked box36653_14_gram617_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
