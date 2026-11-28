module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26864_4_start : Option (Grid 12) := box26864_4_startRows.map Grid.ofRows
private theorem box26864_4_start_eq : (some (angleStart row26864Pattern row26864Cuts (205265626766245, 205635062673177))) = box26864_4_start := by decide +kernel

private def box26864_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_start.bind (run row26864Orientation.signs 12 0x823032102130321021303210213074a9a184904380438041))).map Grid.toRows)
private def box26864_4_gram0_run0 : Option (Grid 12) := box26864_4_gram0_run0Rows.map Grid.ofRows
private theorem box26864_4_gram0_run0_eq : (box26864_4_start.bind (run row26864Orientation.signs 12 0x823032102130321021303210213074a9a184904380438041)) = box26864_4_gram0_run0 := by decide +kernel

private theorem box26864_4_gram0_run : box26864_4_start.bind (run row26864Orientation.signs 12 0x823032102130321021303210213074a9a184904380438041) = box26864_4_gram0_run0 :=
  box26864_4_gram0_run0_eq

private def box26864_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram0_run0 0 0 1 7 (-37900824492218) false).map Grid.toRows)
private def box26864_4_gram0_left : Option (Grid 12) := box26864_4_gram0_leftRows.map Grid.ofRows
private theorem box26864_4_gram0_left_eq : splitChild? row26864Orientation.signs box26864_4_gram0_run0 0 0 1 7 (-37900824492218) false = box26864_4_gram0_left := by decide +kernel

private def box26864_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram0_run0 0 0 1 7 (-37900824492218) true).map Grid.toRows)
private def box26864_4_gram0_right : Option (Grid 12) := box26864_4_gram0_rightRows.map Grid.ofRows
private theorem box26864_4_gram0_right_eq : splitChild? row26864Orientation.signs box26864_4_gram0_run0 0 0 1 7 (-37900824492218) true = box26864_4_gram0_right := by decide +kernel

private def box26864_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_4_gram1_run0 : Option (Grid 12) := box26864_4_gram1_run0Rows.map Grid.ofRows
private theorem box26864_4_gram1_run0_eq : (box26864_4_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_4_gram1_run0 := by decide +kernel

private theorem box26864_4_gram1_run : box26864_4_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_4_gram1_run0 :=
  box26864_4_gram1_run0_eq

private def box26864_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram1_run0 0 0 1 10 (104443885639363) false).map Grid.toRows)
private def box26864_4_gram1_left : Option (Grid 12) := box26864_4_gram1_leftRows.map Grid.ofRows
private theorem box26864_4_gram1_left_eq : splitChild? row26864Orientation.signs box26864_4_gram1_run0 0 0 1 10 (104443885639363) false = box26864_4_gram1_left := by decide +kernel

private def box26864_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram1_run0 0 0 1 10 (104443885639363) true).map Grid.toRows)
private def box26864_4_gram1_right : Option (Grid 12) := box26864_4_gram1_rightRows.map Grid.ofRows
private theorem box26864_4_gram1_right_eq : splitChild? row26864Orientation.signs box26864_4_gram1_run0 0 0 1 10 (104443885639363) true = box26864_4_gram1_right := by decide +kernel

private def box26864_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341))).map Grid.toRows)
private def box26864_4_gram2_run0 : Option (Grid 12) := box26864_4_gram2_run0Rows.map Grid.ofRows
private theorem box26864_4_gram2_run0_eq : (box26864_4_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341)) = box26864_4_gram2_run0 := by decide +kernel

private theorem box26864_4_gram2_run : box26864_4_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341) = box26864_4_gram2_run0 :=
  box26864_4_gram2_run0_eq

private def box26864_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram2_run0 0 0 1 7 (-105570025474064) false).map Grid.toRows)
private def box26864_4_gram2_left : Option (Grid 12) := box26864_4_gram2_leftRows.map Grid.ofRows
private theorem box26864_4_gram2_left_eq : splitChild? row26864Orientation.signs box26864_4_gram2_run0 0 0 1 7 (-105570025474064) false = box26864_4_gram2_left := by decide +kernel

private def box26864_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram2_run0 0 0 1 7 (-105570025474064) true).map Grid.toRows)
private def box26864_4_gram2_right : Option (Grid 12) := box26864_4_gram2_rightRows.map Grid.ofRows
private theorem box26864_4_gram2_right_eq : splitChild? row26864Orientation.signs box26864_4_gram2_run0 0 0 1 7 (-105570025474064) true = box26864_4_gram2_right := by decide +kernel

private def box26864_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram2_left.bind (run row26864Orientation.signs 3 0x718090727081))).map Grid.toRows)
private def box26864_4_gram3_run0 : Option (Grid 12) := box26864_4_gram3_run0Rows.map Grid.ofRows
private theorem box26864_4_gram3_run0_eq : (box26864_4_gram2_left.bind (run row26864Orientation.signs 3 0x718090727081)) = box26864_4_gram3_run0 := by decide +kernel

private theorem box26864_4_gram3_run : box26864_4_gram2_left.bind (run row26864Orientation.signs 3 0x718090727081) = box26864_4_gram3_run0 :=
  box26864_4_gram3_run0_eq

private def box26864_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram3_run0 0 0 1 10 (61174412783636) false).map Grid.toRows)
private def box26864_4_gram3_left : Option (Grid 12) := box26864_4_gram3_leftRows.map Grid.ofRows
private theorem box26864_4_gram3_left_eq : splitChild? row26864Orientation.signs box26864_4_gram3_run0 0 0 1 10 (61174412783636) false = box26864_4_gram3_left := by decide +kernel

private def box26864_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram3_run0 0 0 1 10 (61174412783636) true).map Grid.toRows)
private def box26864_4_gram3_right : Option (Grid 12) := box26864_4_gram3_rightRows.map Grid.ofRows
private theorem box26864_4_gram3_right_eq : splitChild? row26864Orientation.signs box26864_4_gram3_run0 0 0 1 10 (61174412783636) true = box26864_4_gram3_right := by decide +kernel

private def box26864_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram3_left.bind (run row26864Orientation.signs 15 0x9784987498a087a074a087907490a480a970984090a7a97474a1a081a041))).map Grid.toRows)
private def box26864_4_gram4_run0 : Option (Grid 12) := box26864_4_gram4_run0Rows.map Grid.ofRows
private theorem box26864_4_gram4_run0_eq : (box26864_4_gram3_left.bind (run row26864Orientation.signs 15 0x9784987498a087a074a087907490a480a970984090a7a97474a1a081a041)) = box26864_4_gram4_run0 := by decide +kernel

private theorem box26864_4_gram4_run : box26864_4_gram3_left.bind (run row26864Orientation.signs 15 0x9784987498a087a074a087907490a480a970984090a7a97474a1a081a041) = box26864_4_gram4_run0 :=
  box26864_4_gram4_run0_eq

def box26864_4_gram4 : Tree 12 := .close 15 0x9784987498a087a074a087907490a480a970984090a7a97474a1a081a041
private theorem box26864_4_gram4_checked : box26864_4_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_4_gram4_run (by decide +kernel)

private def box26864_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram3_right.bind (run row26864Orientation.signs 19 0x9084907292312180987091a490a470a4a97487a074a082a0a48074a991a7a97474a1a481a081))).map Grid.toRows)
private def box26864_4_gram5_run0 : Option (Grid 12) := box26864_4_gram5_run0Rows.map Grid.ofRows
private theorem box26864_4_gram5_run0_eq : (box26864_4_gram3_right.bind (run row26864Orientation.signs 19 0x9084907292312180987091a490a470a4a97487a074a082a0a48074a991a7a97474a1a481a081)) = box26864_4_gram5_run0 := by decide +kernel

private theorem box26864_4_gram5_run : box26864_4_gram3_right.bind (run row26864Orientation.signs 19 0x9084907292312180987091a490a470a4a97487a074a082a0a48074a991a7a97474a1a481a081) = box26864_4_gram5_run0 :=
  box26864_4_gram5_run0_eq

def box26864_4_gram5 : Tree 12 := .close 19 0x9084907292312180987091a490a470a4a97487a074a082a0a48074a991a7a97474a1a481a081
private theorem box26864_4_gram5_checked : box26864_4_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_4_gram5_run (by decide +kernel)

def box26864_4_gram3 : Tree 12 := .split 3 0x718090727081 1 10 (61174412783636) box26864_4_gram4 box26864_4_gram5
private theorem box26864_4_gram3_checked : box26864_4_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_4_gram3_run box26864_4_gram3_left_eq box26864_4_gram3_right_eq box26864_4_gram4_checked box26864_4_gram5_checked

private theorem box26864_4_gram6_run : box26864_4_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_4_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_4_gram2_right

private def box26864_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram2_right 0 0 1 10 (61174412783636) false).map Grid.toRows)
private def box26864_4_gram6_left : Option (Grid 12) := box26864_4_gram6_leftRows.map Grid.ofRows
private theorem box26864_4_gram6_left_eq : splitChild? row26864Orientation.signs box26864_4_gram2_right 0 0 1 10 (61174412783636) false = box26864_4_gram6_left := by decide +kernel

private def box26864_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram2_right 0 0 1 10 (61174412783636) true).map Grid.toRows)
private def box26864_4_gram6_right : Option (Grid 12) := box26864_4_gram6_rightRows.map Grid.ofRows
private theorem box26864_4_gram6_right_eq : splitChild? row26864Orientation.signs box26864_4_gram2_right 0 0 1 10 (61174412783636) true = box26864_4_gram6_right := by decide +kernel

private def box26864_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram6_left.bind (run row26864Orientation.signs 25 0x9084907292a09870a28790a4907292a1a9712180a270827091747081a480748074a9a97487a174a182a170a1a481a081a041))).map Grid.toRows)
private def box26864_4_gram7_run0 : Option (Grid 12) := box26864_4_gram7_run0Rows.map Grid.ofRows
private theorem box26864_4_gram7_run0_eq : (box26864_4_gram6_left.bind (run row26864Orientation.signs 25 0x9084907292a09870a28790a4907292a1a9712180a270827091747081a480748074a9a97487a174a182a170a1a481a081a041)) = box26864_4_gram7_run0 := by decide +kernel

private theorem box26864_4_gram7_run : box26864_4_gram6_left.bind (run row26864Orientation.signs 25 0x9084907292a09870a28790a4907292a1a9712180a270827091747081a480748074a9a97487a174a182a170a1a481a081a041) = box26864_4_gram7_run0 :=
  box26864_4_gram7_run0_eq

def box26864_4_gram7 : Tree 12 := .close 25 0x9084907292a09870a28790a4907292a1a9712180a270827091747081a480748074a9a97487a174a182a170a1a481a081a041
private theorem box26864_4_gram7_checked : box26864_4_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_4_gram7_run (by decide +kernel)

private def box26864_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram6_right.bind (run row26864Orientation.signs 13 0xa280218082304210321091a487a187a082a0a480218082a1a081))).map Grid.toRows)
private def box26864_4_gram8_run0 : Option (Grid 12) := box26864_4_gram8_run0Rows.map Grid.ofRows
private theorem box26864_4_gram8_run0_eq : (box26864_4_gram6_right.bind (run row26864Orientation.signs 13 0xa280218082304210321091a487a187a082a0a480218082a1a081)) = box26864_4_gram8_run0 := by decide +kernel

private theorem box26864_4_gram8_run : box26864_4_gram6_right.bind (run row26864Orientation.signs 13 0xa280218082304210321091a487a187a082a0a480218082a1a081) = box26864_4_gram8_run0 :=
  box26864_4_gram8_run0_eq

private def box26864_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram8_run0 0 0 1 7 (-71735424983141) false).map Grid.toRows)
private def box26864_4_gram8_left : Option (Grid 12) := box26864_4_gram8_leftRows.map Grid.ofRows
private theorem box26864_4_gram8_left_eq : splitChild? row26864Orientation.signs box26864_4_gram8_run0 0 0 1 7 (-71735424983141) false = box26864_4_gram8_left := by decide +kernel

private def box26864_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram8_run0 0 0 1 7 (-71735424983141) true).map Grid.toRows)
private def box26864_4_gram8_right : Option (Grid 12) := box26864_4_gram8_rightRows.map Grid.ofRows
private theorem box26864_4_gram8_right_eq : splitChild? row26864Orientation.signs box26864_4_gram8_run0 0 0 1 7 (-71735424983141) true = box26864_4_gram8_right := by decide +kernel

private def box26864_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram8_left.bind (run row26864Orientation.signs 13 0x70949084907274819231987090a4a9749174907287a174a17081))).map Grid.toRows)
private def box26864_4_gram9_run0 : Option (Grid 12) := box26864_4_gram9_run0Rows.map Grid.ofRows
private theorem box26864_4_gram9_run0_eq : (box26864_4_gram8_left.bind (run row26864Orientation.signs 13 0x70949084907274819231987090a4a9749174907287a174a17081)) = box26864_4_gram9_run0 := by decide +kernel

private theorem box26864_4_gram9_run : box26864_4_gram8_left.bind (run row26864Orientation.signs 13 0x70949084907274819231987090a4a9749174907287a174a17081) = box26864_4_gram9_run0 :=
  box26864_4_gram9_run0_eq

def box26864_4_gram9 : Tree 12 := .close 13 0x70949084907274819231987090a4a9749174907287a174a17081
private theorem box26864_4_gram9_checked : box26864_4_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_4_gram9_run (by decide +kernel)

private def box26864_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram8_right.bind (run row26864Orientation.signs 16 0x872121808240429792a17481a971a27142a021808270917487a174817081a271))).map Grid.toRows)
private def box26864_4_gram10_run0 : Option (Grid 12) := box26864_4_gram10_run0Rows.map Grid.ofRows
private theorem box26864_4_gram10_run0_eq : (box26864_4_gram8_right.bind (run row26864Orientation.signs 16 0x872121808240429792a17481a971a27142a021808270917487a174817081a271)) = box26864_4_gram10_run0 := by decide +kernel

private theorem box26864_4_gram10_run : box26864_4_gram8_right.bind (run row26864Orientation.signs 16 0x872121808240429792a17481a971a27142a021808270917487a174817081a271) = box26864_4_gram10_run0 :=
  box26864_4_gram10_run0_eq

def box26864_4_gram10 : Tree 12 := .close 16 0x872121808240429792a17481a971a27142a021808270917487a174817081a271
private theorem box26864_4_gram10_checked : box26864_4_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_4_gram10_run (by decide +kernel)

def box26864_4_gram8 : Tree 12 := .split 13 0xa280218082304210321091a487a187a082a0a480218082a1a081 1 7 (-71735424983141) box26864_4_gram9 box26864_4_gram10
private theorem box26864_4_gram8_checked : box26864_4_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_4_gram8_run box26864_4_gram8_left_eq box26864_4_gram8_right_eq box26864_4_gram9_checked box26864_4_gram10_checked

def box26864_4_gram6 : Tree 12 := .split 0 0x0 1 10 (61174412783636) box26864_4_gram7 box26864_4_gram8
private theorem box26864_4_gram6_checked : box26864_4_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_4_gram6_run box26864_4_gram6_left_eq box26864_4_gram6_right_eq box26864_4_gram7_checked box26864_4_gram8_checked

def box26864_4_gram2 : Tree 12 := .split 2 0xa083a341 1 7 (-105570025474064) box26864_4_gram3 box26864_4_gram6
private theorem box26864_4_gram2_checked : box26864_4_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_4_gram2_run box26864_4_gram2_left_eq box26864_4_gram2_right_eq box26864_4_gram3_checked box26864_4_gram6_checked

private def box26864_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram1_right.bind (run row26864Orientation.signs 32 0xa05150212180825085405240a140542052104210429792b650a4b984a05454a354a1b481a381b281b43182a0218074a9b1a5a184a084a97482a1ba81a451a041))).map Grid.toRows)
private def box26864_4_gram11_run0 : Option (Grid 12) := box26864_4_gram11_run0Rows.map Grid.ofRows
private theorem box26864_4_gram11_run0_eq : (box26864_4_gram1_right.bind (run row26864Orientation.signs 32 0xa05150212180825085405240a140542052104210429792b650a4b984a05454a354a1b481a381b281b43182a0218074a9b1a5a184a084a97482a1ba81a451a041)) = box26864_4_gram11_run0 := by decide +kernel

private theorem box26864_4_gram11_run : box26864_4_gram1_right.bind (run row26864Orientation.signs 32 0xa05150212180825085405240a140542052104210429792b650a4b984a05454a354a1b481a381b281b43182a0218074a9b1a5a184a084a97482a1ba81a451a041) = box26864_4_gram11_run0 :=
  box26864_4_gram11_run0_eq

def box26864_4_gram11 : Tree 12 := .close 32 0xa05150212180825085405240a140542052104210429792b650a4b984a05454a354a1b481a381b281b43182a0218074a9b1a5a184a084a97482a1ba81a451a041
private theorem box26864_4_gram11_checked : box26864_4_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_4_gram11_run (by decide +kernel)

def box26864_4_gram1 : Tree 12 := .split 2 0x87407081 1 10 (104443885639363) box26864_4_gram2 box26864_4_gram11
private theorem box26864_4_gram1_checked : box26864_4_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_4_gram1_run box26864_4_gram1_left_eq box26864_4_gram1_right_eq box26864_4_gram2_checked box26864_4_gram11_checked

private def box26864_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram0_right.bind (run row26864Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box26864_4_gram12_run0 : Option (Grid 12) := box26864_4_gram12_run0Rows.map Grid.ofRows
private theorem box26864_4_gram12_run0_eq : (box26864_4_gram0_right.bind (run row26864Orientation.signs 1 0x71a4)) = box26864_4_gram12_run0 := by decide +kernel

private theorem box26864_4_gram12_run : box26864_4_gram0_right.bind (run row26864Orientation.signs 1 0x71a4) = box26864_4_gram12_run0 :=
  box26864_4_gram12_run0_eq

private def box26864_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram12_run0 0 0 1 7 (29717096228033) false).map Grid.toRows)
private def box26864_4_gram12_left : Option (Grid 12) := box26864_4_gram12_leftRows.map Grid.ofRows
private theorem box26864_4_gram12_left_eq : splitChild? row26864Orientation.signs box26864_4_gram12_run0 0 0 1 7 (29717096228033) false = box26864_4_gram12_left := by decide +kernel

private def box26864_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram12_run0 0 0 1 7 (29717096228033) true).map Grid.toRows)
private def box26864_4_gram12_right : Option (Grid 12) := box26864_4_gram12_rightRows.map Grid.ofRows
private theorem box26864_4_gram12_right_eq : splitChild? row26864Orientation.signs box26864_4_gram12_run0 0 0 1 7 (29717096228033) true = box26864_4_gram12_right := by decide +kernel

private def box26864_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram12_left.bind (run row26864Orientation.signs 10 0xa072708187407081874070818740708187407081))).map Grid.toRows)
private def box26864_4_gram13_run0 : Option (Grid 12) := box26864_4_gram13_run0Rows.map Grid.ofRows
private theorem box26864_4_gram13_run0_eq : (box26864_4_gram12_left.bind (run row26864Orientation.signs 10 0xa072708187407081874070818740708187407081)) = box26864_4_gram13_run0 := by decide +kernel

private theorem box26864_4_gram13_run : box26864_4_gram12_left.bind (run row26864Orientation.signs 10 0xa072708187407081874070818740708187407081) = box26864_4_gram13_run0 :=
  box26864_4_gram13_run0_eq

private def box26864_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram13_run0 0 0 1 10 (78598175826047) false).map Grid.toRows)
private def box26864_4_gram13_left : Option (Grid 12) := box26864_4_gram13_leftRows.map Grid.ofRows
private theorem box26864_4_gram13_left_eq : splitChild? row26864Orientation.signs box26864_4_gram13_run0 0 0 1 10 (78598175826047) false = box26864_4_gram13_left := by decide +kernel

private def box26864_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram13_run0 0 0 1 10 (78598175826047) true).map Grid.toRows)
private def box26864_4_gram13_right : Option (Grid 12) := box26864_4_gram13_rightRows.map Grid.ofRows
private theorem box26864_4_gram13_right_eq : splitChild? row26864Orientation.signs box26864_4_gram13_run0 0 0 1 10 (78598175826047) true = box26864_4_gram13_right := by decide +kernel

private def box26864_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram13_left.bind (run row26864Orientation.signs 9 0xa287428382707081a480607287a182a1a081))).map Grid.toRows)
private def box26864_4_gram14_run0 : Option (Grid 12) := box26864_4_gram14_run0Rows.map Grid.ofRows
private theorem box26864_4_gram14_run0_eq : (box26864_4_gram13_left.bind (run row26864Orientation.signs 9 0xa287428382707081a480607287a182a1a081)) = box26864_4_gram14_run0 := by decide +kernel

private theorem box26864_4_gram14_run : box26864_4_gram13_left.bind (run row26864Orientation.signs 9 0xa287428382707081a480607287a182a1a081) = box26864_4_gram14_run0 :=
  box26864_4_gram14_run0_eq

private def box26864_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram14_run0 0 0 1 7 (-4091864132093) false).map Grid.toRows)
private def box26864_4_gram14_left : Option (Grid 12) := box26864_4_gram14_leftRows.map Grid.ofRows
private theorem box26864_4_gram14_left_eq : splitChild? row26864Orientation.signs box26864_4_gram14_run0 0 0 1 7 (-4091864132093) false = box26864_4_gram14_left := by decide +kernel

private def box26864_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_4_gram14_run0 0 0 1 7 (-4091864132093) true).map Grid.toRows)
private def box26864_4_gram14_right : Option (Grid 12) := box26864_4_gram14_rightRows.map Grid.ofRows
private theorem box26864_4_gram14_right_eq : splitChild? row26864Orientation.signs box26864_4_gram14_run0 0 0 1 7 (-4091864132093) true = box26864_4_gram14_right := by decide +kernel

private def box26864_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram14_left.bind (run row26864Orientation.signs 15 0xa420429792a1a971a2712180827021309174748170813280827087a17081))).map Grid.toRows)
private def box26864_4_gram15_run0 : Option (Grid 12) := box26864_4_gram15_run0Rows.map Grid.ofRows
private theorem box26864_4_gram15_run0_eq : (box26864_4_gram14_left.bind (run row26864Orientation.signs 15 0xa420429792a1a971a2712180827021309174748170813280827087a17081)) = box26864_4_gram15_run0 := by decide +kernel

private theorem box26864_4_gram15_run : box26864_4_gram14_left.bind (run row26864Orientation.signs 15 0xa420429792a1a971a2712180827021309174748170813280827087a17081) = box26864_4_gram15_run0 :=
  box26864_4_gram15_run0_eq

def box26864_4_gram15 : Tree 12 := .close 15 0xa420429792a1a971a2712180827021309174748170813280827087a17081
private theorem box26864_4_gram15_checked : box26864_4_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_4_gram15_run (by decide +kernel)

private def box26864_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram14_right.bind (run row26864Orientation.signs 32 0x982082968692908192718271984186902180984091408296907287a192a19081a971a271984182a0a980a18091802180984082a79174a072907287a192a17481a971a2718271a1802180827082a79174a07287a174817081a271))).map Grid.toRows)
private def box26864_4_gram16_run0 : Option (Grid 12) := box26864_4_gram16_run0Rows.map Grid.ofRows
private theorem box26864_4_gram16_run0_eq : (box26864_4_gram14_right.bind (run row26864Orientation.signs 32 0x982082968692908192718271984186902180984091408296907287a192a19081a971a271984182a0a980a18091802180984082a79174a072907287a192a17481a971a2718271a1802180827082a79174a07287a174817081a271)) = box26864_4_gram16_run0 := by decide +kernel

private def box26864_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram16_run0.bind (run row26864Orientation.signs 13 0x9820829686929081927182719841869021809840914082969072))).map Grid.toRows)
private def box26864_4_gram16_run32 : Option (Grid 12) := box26864_4_gram16_run32Rows.map Grid.ofRows
private theorem box26864_4_gram16_run32_eq : (box26864_4_gram16_run0.bind (run row26864Orientation.signs 13 0x9820829686929081927182719841869021809840914082969072)) = box26864_4_gram16_run32 := by decide +kernel

private theorem box26864_4_gram16_run : box26864_4_gram14_right.bind (run row26864Orientation.signs 45 0x982082968692908192718271984186902180984091408296907287a192a19081a971a271984182a0a980a18091802180984082a79174a072907287a192a17481a971a2718271a1802180827082a79174a07287a174817081a271) = box26864_4_gram16_run32 :=
  run_from_eq row26864Orientation.signs 32 13 0x982082968692908192718271984186902180984091408296907287a192a19081a971a271984182a0a980a18091802180984082a79174a072907287a192a17481a971a2718271a1802180827082a79174a07287a174817081a271 box26864_4_gram16_run0_eq (box26864_4_gram16_run32_eq)

def box26864_4_gram16 : Tree 12 := .close 45 0x982082968692908192718271984186902180984091408296907287a192a19081a971a271984182a0a980a18091802180984082a79174a072907287a192a17481a971a2718271a1802180827082a79174a07287a174817081a271
private theorem box26864_4_gram16_checked : box26864_4_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_4_gram16_run (by decide +kernel)

def box26864_4_gram14 : Tree 12 := .split 9 0xa287428382707081a480607287a182a1a081 1 7 (-4091864132093) box26864_4_gram15 box26864_4_gram16
private theorem box26864_4_gram14_checked : box26864_4_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_4_gram14_run box26864_4_gram14_left_eq box26864_4_gram14_right_eq box26864_4_gram15_checked box26864_4_gram16_checked

private def box26864_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram13_right.bind (run row26864Orientation.signs 32 0x21b8219892b6b29682b1b981b28192818271918021809840874082303210917490727481928170819871827182a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a0817081a1808740))).map Grid.toRows)
private def box26864_4_gram17_run0 : Option (Grid 12) := box26864_4_gram17_run0Rows.map Grid.ofRows
private theorem box26864_4_gram17_run0_eq : (box26864_4_gram13_right.bind (run row26864Orientation.signs 32 0x21b8219892b6b29682b1b981b28192818271918021809840874082303210917490727481928170819871827182a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a0817081a1808740)) = box26864_4_gram17_run0 := by decide +kernel

private def box26864_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram17_run0.bind (run row26864Orientation.signs 9 0x21b8219892b6b29682b1b981b28192818271))).map Grid.toRows)
private def box26864_4_gram17_run32 : Option (Grid 12) := box26864_4_gram17_run32Rows.map Grid.ofRows
private theorem box26864_4_gram17_run32_eq : (box26864_4_gram17_run0.bind (run row26864Orientation.signs 9 0x21b8219892b6b29682b1b981b28192818271)) = box26864_4_gram17_run32 := by decide +kernel

private theorem box26864_4_gram17_run : box26864_4_gram13_right.bind (run row26864Orientation.signs 41 0x21b8219892b6b29682b1b981b28192818271918021809840874082303210917490727481928170819871827182a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a0817081a1808740) = box26864_4_gram17_run32 :=
  run_from_eq row26864Orientation.signs 32 9 0x21b8219892b6b29682b1b981b28192818271918021809840874082303210917490727481928170819871827182a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a0817081a1808740 box26864_4_gram17_run0_eq (box26864_4_gram17_run32_eq)

def box26864_4_gram17 : Tree 12 := .close 41 0x21b8219892b6b29682b1b981b28192818271918021809840874082303210917490727481928170819871827182a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a0817081a1808740
private theorem box26864_4_gram17_checked : box26864_4_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_4_gram17_run (by decide +kernel)

def box26864_4_gram13 : Tree 12 := .split 10 0xa072708187407081874070818740708187407081 1 10 (78598175826047) box26864_4_gram14 box26864_4_gram17
private theorem box26864_4_gram13_checked : box26864_4_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_4_gram13_run box26864_4_gram13_left_eq box26864_4_gram13_right_eq box26864_4_gram14_checked box26864_4_gram17_checked

private def box26864_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_4_gram12_right.bind (run row26864Orientation.signs 22 0x7420421021a7429774817081a2714231a1807180218042308210321082a721a7a287a07287a1708182718741))).map Grid.toRows)
private def box26864_4_gram18_run0 : Option (Grid 12) := box26864_4_gram18_run0Rows.map Grid.ofRows
private theorem box26864_4_gram18_run0_eq : (box26864_4_gram12_right.bind (run row26864Orientation.signs 22 0x7420421021a7429774817081a2714231a1807180218042308210321082a721a7a287a07287a1708182718741)) = box26864_4_gram18_run0 := by decide +kernel

private theorem box26864_4_gram18_run : box26864_4_gram12_right.bind (run row26864Orientation.signs 22 0x7420421021a7429774817081a2714231a1807180218042308210321082a721a7a287a07287a1708182718741) = box26864_4_gram18_run0 :=
  box26864_4_gram18_run0_eq

def box26864_4_gram18 : Tree 12 := .close 22 0x7420421021a7429774817081a2714231a1807180218042308210321082a721a7a287a07287a1708182718741
private theorem box26864_4_gram18_checked : box26864_4_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_4_gram18_run (by decide +kernel)

def box26864_4_gram12 : Tree 12 := .split 1 0x71a4 1 7 (29717096228033) box26864_4_gram13 box26864_4_gram18
private theorem box26864_4_gram12_checked : box26864_4_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_4_gram12_run box26864_4_gram12_left_eq box26864_4_gram12_right_eq box26864_4_gram13_checked box26864_4_gram18_checked

def box26864_4_gram0 : Tree 12 := .split 12 0x823032102130321021303210213074a9a184904380438041 1 7 (-37900824492218) box26864_4_gram1 box26864_4_gram12
private theorem box26864_4_gram0_checked : box26864_4_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_4_start = true :=
  Tree.checkToFrom_split_eq box26864_4_gram0_run box26864_4_gram0_left_eq box26864_4_gram0_right_eq box26864_4_gram1_checked box26864_4_gram12_checked

def box26864_4 : CoherenceTree 12 := .box box26864_4_gram0

theorem box26864_4_checked : box26864_4.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26864_4_gram0)
    box26864_4_start_eq box26864_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
