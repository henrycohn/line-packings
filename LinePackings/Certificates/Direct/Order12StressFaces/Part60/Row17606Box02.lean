module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box17606_2_start : Option (Grid 12) := box17606_2_startRows.map Grid.ofRows
private theorem box17606_2_start_eq : (some (angleStart row17606Pattern row17606Cuts (204526754952379, 204896190859312))) = box17606_2_start := by decide +kernel

private def box17606_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_start.bind (run row17606Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17606_2_gram0_run0 : Option (Grid 12) := box17606_2_gram0_run0Rows.map Grid.ofRows
private theorem box17606_2_gram0_run0_eq : (box17606_2_start.bind (run row17606Orientation.signs 1 0x2130)) = box17606_2_gram0_run0 := by decide +kernel

private theorem box17606_2_gram0_run : box17606_2_start.bind (run row17606Orientation.signs 1 0x2130) = box17606_2_gram0_run0 :=
  box17606_2_gram0_run0_eq

private def box17606_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram0_run0 0 0 0 5 (112690954108126) false).map Grid.toRows)
private def box17606_2_gram0_left : Option (Grid 12) := box17606_2_gram0_leftRows.map Grid.ofRows
private theorem box17606_2_gram0_left_eq : splitChild? row17606Orientation.signs box17606_2_gram0_run0 0 0 0 5 (112690954108126) false = box17606_2_gram0_left := by decide +kernel

private def box17606_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram0_run0 0 0 0 5 (112690954108126) true).map Grid.toRows)
private def box17606_2_gram0_right : Option (Grid 12) := box17606_2_gram0_rightRows.map Grid.ofRows
private theorem box17606_2_gram0_right_eq : splitChild? row17606Orientation.signs box17606_2_gram0_run0 0 0 0 5 (112690954108126) true = box17606_2_gram0_right := by decide +kernel

private theorem box17606_2_gram1_run : box17606_2_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_2_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_2_gram0_left

private def box17606_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram0_left 0 0 1 5 (112690954108126) false).map Grid.toRows)
private def box17606_2_gram1_left : Option (Grid 12) := box17606_2_gram1_leftRows.map Grid.ofRows
private theorem box17606_2_gram1_left_eq : splitChild? row17606Orientation.signs box17606_2_gram0_left 0 0 1 5 (112690954108126) false = box17606_2_gram1_left := by decide +kernel

private def box17606_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram0_left 0 0 1 5 (112690954108126) true).map Grid.toRows)
private def box17606_2_gram1_right : Option (Grid 12) := box17606_2_gram1_rightRows.map Grid.ofRows
private theorem box17606_2_gram1_right_eq : splitChild? row17606Orientation.signs box17606_2_gram0_left 0 0 1 5 (112690954108126) true = box17606_2_gram1_right := by decide +kernel

private theorem box17606_2_gram2_run : box17606_2_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_2_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_2_gram1_left

private def box17606_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram1_left 0 0 0 5 (66588335732533) false).map Grid.toRows)
private def box17606_2_gram2_left : Option (Grid 12) := box17606_2_gram2_leftRows.map Grid.ofRows
private theorem box17606_2_gram2_left_eq : splitChild? row17606Orientation.signs box17606_2_gram1_left 0 0 0 5 (66588335732533) false = box17606_2_gram2_left := by decide +kernel

private def box17606_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram1_left 0 0 0 5 (66588335732533) true).map Grid.toRows)
private def box17606_2_gram2_right : Option (Grid 12) := box17606_2_gram2_rightRows.map Grid.ofRows
private theorem box17606_2_gram2_right_eq : splitChild? row17606Orientation.signs box17606_2_gram1_left 0 0 0 5 (66588335732533) true = box17606_2_gram2_right := by decide +kernel

private def box17606_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram2_left.bind (run row17606Orientation.signs 4 0x509797a570529560))).map Grid.toRows)
private def box17606_2_gram3_run0 : Option (Grid 12) := box17606_2_gram3_run0Rows.map Grid.ofRows
private theorem box17606_2_gram3_run0_eq : (box17606_2_gram2_left.bind (run row17606Orientation.signs 4 0x509797a570529560)) = box17606_2_gram3_run0 := by decide +kernel

private theorem box17606_2_gram3_run : box17606_2_gram2_left.bind (run row17606Orientation.signs 4 0x509797a570529560) = box17606_2_gram3_run0 :=
  box17606_2_gram3_run0_eq

def box17606_2_gram3 : Tree 12 := .close 4 0x509797a570529560
private theorem box17606_2_gram3_checked : box17606_2_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_2_gram3_run (by decide +kernel)

private def box17606_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram2_right.bind (run row17606Orientation.signs 17 0x906595839072605285b18521925021505310509797a5709592659560605282b12150))).map Grid.toRows)
private def box17606_2_gram4_run0 : Option (Grid 12) := box17606_2_gram4_run0Rows.map Grid.ofRows
private theorem box17606_2_gram4_run0_eq : (box17606_2_gram2_right.bind (run row17606Orientation.signs 17 0x906595839072605285b18521925021505310509797a5709592659560605282b12150)) = box17606_2_gram4_run0 := by decide +kernel

private theorem box17606_2_gram4_run : box17606_2_gram2_right.bind (run row17606Orientation.signs 17 0x906595839072605285b18521925021505310509797a5709592659560605282b12150) = box17606_2_gram4_run0 :=
  box17606_2_gram4_run0_eq

def box17606_2_gram4 : Tree 12 := .close 17 0x906595839072605285b18521925021505310509797a5709592659560605282b12150
private theorem box17606_2_gram4_checked : box17606_2_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box17606_2_gram4_run (by decide +kernel)

def box17606_2_gram2 : Tree 12 := .split 0 0x0 0 5 (66588335732533) box17606_2_gram3 box17606_2_gram4
private theorem box17606_2_gram2_checked : box17606_2_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_2_gram2_run box17606_2_gram2_left_eq box17606_2_gram2_right_eq box17606_2_gram3_checked box17606_2_gram4_checked

private def box17606_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram1_right.bind (run row17606Orientation.signs 32 0x907570b2b072b781759095607120509797a570959075b154b083605280b1b3217590956097502150213051203210509797a57095b154b054b083956021509540213051203210803282b14051b32150219460215021305120321040515021213051203210213032102150))).map Grid.toRows)
private def box17606_2_gram5_run0 : Option (Grid 12) := box17606_2_gram5_run0Rows.map Grid.ofRows
private theorem box17606_2_gram5_run0_eq : (box17606_2_gram1_right.bind (run row17606Orientation.signs 32 0x907570b2b072b781759095607120509797a570959075b154b083605280b1b3217590956097502150213051203210509797a57095b154b054b083956021509540213051203210803282b14051b32150219460215021305120321040515021213051203210213032102150)) = box17606_2_gram5_run0 := by decide +kernel

private def box17606_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram5_run0.bind (run row17606Orientation.signs 21 0x907570b2b072b781759095607120509797a570959075b154b083605280b1b32175909560975021502130))).map Grid.toRows)
private def box17606_2_gram5_run32 : Option (Grid 12) := box17606_2_gram5_run32Rows.map Grid.ofRows
private theorem box17606_2_gram5_run32_eq : (box17606_2_gram5_run0.bind (run row17606Orientation.signs 21 0x907570b2b072b781759095607120509797a570959075b154b083605280b1b32175909560975021502130)) = box17606_2_gram5_run32 := by decide +kernel

private theorem box17606_2_gram5_run : box17606_2_gram1_right.bind (run row17606Orientation.signs 53 0x907570b2b072b781759095607120509797a570959075b154b083605280b1b3217590956097502150213051203210509797a57095b154b054b083956021509540213051203210803282b14051b32150219460215021305120321040515021213051203210213032102150) = box17606_2_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 21 0x907570b2b072b781759095607120509797a570959075b154b083605280b1b3217590956097502150213051203210509797a57095b154b054b083956021509540213051203210803282b14051b32150219460215021305120321040515021213051203210213032102150 box17606_2_gram5_run0_eq (box17606_2_gram5_run32_eq)

def box17606_2_gram5 : Tree 12 := .close 53 0x907570b2b072b781759095607120509797a570959075b154b083605280b1b3217590956097502150213051203210509797a57095b154b054b083956021509540213051203210803282b14051b32150219460215021305120321040515021213051203210213032102150
private theorem box17606_2_gram5_checked : box17606_2_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17606_2_gram5_run (by decide +kernel)

def box17606_2_gram1 : Tree 12 := .split 0 0x0 1 5 (112690954108126) box17606_2_gram2 box17606_2_gram5
private theorem box17606_2_gram1_checked : box17606_2_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_2_gram1_run box17606_2_gram1_left_eq box17606_2_gram1_right_eq box17606_2_gram2_checked box17606_2_gram5_checked

private theorem box17606_2_gram6_run : box17606_2_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_2_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_2_gram0_right

private def box17606_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram0_right 0 0 1 5 (112690954108126) false).map Grid.toRows)
private def box17606_2_gram6_left : Option (Grid 12) := box17606_2_gram6_leftRows.map Grid.ofRows
private theorem box17606_2_gram6_left_eq : splitChild? row17606Orientation.signs box17606_2_gram0_right 0 0 1 5 (112690954108126) false = box17606_2_gram6_left := by decide +kernel

private def box17606_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram0_right 0 0 1 5 (112690954108126) true).map Grid.toRows)
private def box17606_2_gram6_right : Option (Grid 12) := box17606_2_gram6_rightRows.map Grid.ofRows
private theorem box17606_2_gram6_right_eq : splitChild? row17606Orientation.signs box17606_2_gram0_right 0 0 1 5 (112690954108126) true = box17606_2_gram6_right := by decide +kernel

private def box17606_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram6_left.bind (run row17606Orientation.signs 5 0x40314310403143104051))).map Grid.toRows)
private def box17606_2_gram7_run0 : Option (Grid 12) := box17606_2_gram7_run0Rows.map Grid.ofRows
private theorem box17606_2_gram7_run0_eq : (box17606_2_gram6_left.bind (run row17606Orientation.signs 5 0x40314310403143104051)) = box17606_2_gram7_run0 := by decide +kernel

private theorem box17606_2_gram7_run : box17606_2_gram6_left.bind (run row17606Orientation.signs 5 0x40314310403143104051) = box17606_2_gram7_run0 :=
  box17606_2_gram7_run0_eq

private def box17606_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram7_run0 0 0 1 5 (66588335732533) false).map Grid.toRows)
private def box17606_2_gram7_left : Option (Grid 12) := box17606_2_gram7_leftRows.map Grid.ofRows
private theorem box17606_2_gram7_left_eq : splitChild? row17606Orientation.signs box17606_2_gram7_run0 0 0 1 5 (66588335732533) false = box17606_2_gram7_left := by decide +kernel

private def box17606_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram7_run0 0 0 1 5 (66588335732533) true).map Grid.toRows)
private def box17606_2_gram7_right : Option (Grid 12) := box17606_2_gram7_rightRows.map Grid.ofRows
private theorem box17606_2_gram7_right_eq : splitChild? row17606Orientation.signs box17606_2_gram7_run0 0 0 1 5 (66588335732533) true = box17606_2_gram7_right := by decide +kernel

private def box17606_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram7_left.bind (run row17606Orientation.signs 4 0x81a5a185a87585b1))).map Grid.toRows)
private def box17606_2_gram8_run0 : Option (Grid 12) := box17606_2_gram8_run0Rows.map Grid.ofRows
private theorem box17606_2_gram8_run0_eq : (box17606_2_gram7_left.bind (run row17606Orientation.signs 4 0x81a5a185a87585b1)) = box17606_2_gram8_run0 := by decide +kernel

private theorem box17606_2_gram8_run : box17606_2_gram7_left.bind (run row17606Orientation.signs 4 0x81a5a185a87585b1) = box17606_2_gram8_run0 :=
  box17606_2_gram8_run0_eq

def box17606_2_gram8 : Tree 12 := .close 4 0x81a5a185a87585b1
private theorem box17606_2_gram8_checked : box17606_2_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box17606_2_gram8_run (by decide +kernel)

private def box17606_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram7_right.bind (run row17606Orientation.signs 13 0x304143a9a385a87585b194605310b15460524051504140314310))).map Grid.toRows)
private def box17606_2_gram9_run0 : Option (Grid 12) := box17606_2_gram9_run0Rows.map Grid.ofRows
private theorem box17606_2_gram9_run0_eq : (box17606_2_gram7_right.bind (run row17606Orientation.signs 13 0x304143a9a385a87585b194605310b15460524051504140314310)) = box17606_2_gram9_run0 := by decide +kernel

private theorem box17606_2_gram9_run : box17606_2_gram7_right.bind (run row17606Orientation.signs 13 0x304143a9a385a87585b194605310b15460524051504140314310) = box17606_2_gram9_run0 :=
  box17606_2_gram9_run0_eq

def box17606_2_gram9 : Tree 12 := .close 13 0x304143a9a385a87585b194605310b15460524051504140314310
private theorem box17606_2_gram9_checked : box17606_2_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box17606_2_gram9_run (by decide +kernel)

def box17606_2_gram7 : Tree 12 := .split 5 0x40314310403143104051 1 5 (66588335732533) box17606_2_gram8 box17606_2_gram9
private theorem box17606_2_gram7_checked : box17606_2_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box17606_2_gram7_run box17606_2_gram7_left_eq box17606_2_gram7_right_eq box17606_2_gram8_checked box17606_2_gram9_checked

private theorem box17606_2_gram10_run : box17606_2_gram6_right.bind (run row17606Orientation.signs 0 0x0) = box17606_2_gram6_right :=
  run_from_zero row17606Orientation.signs 0 box17606_2_gram6_right

private def box17606_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram6_right 0 0 0 5 (158793572483719) false).map Grid.toRows)
private def box17606_2_gram10_left : Option (Grid 12) := box17606_2_gram10_leftRows.map Grid.ofRows
private theorem box17606_2_gram10_left_eq : splitChild? row17606Orientation.signs box17606_2_gram6_right 0 0 0 5 (158793572483719) false = box17606_2_gram10_left := by decide +kernel

private def box17606_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram6_right 0 0 0 5 (158793572483719) true).map Grid.toRows)
private def box17606_2_gram10_right : Option (Grid 12) := box17606_2_gram10_rightRows.map Grid.ofRows
private theorem box17606_2_gram10_right_eq : splitChild? row17606Orientation.signs box17606_2_gram6_right 0 0 0 5 (158793572483719) true = box17606_2_gram10_right := by decide +kernel

private def box17606_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram10_left.bind (run row17606Orientation.signs 16 0x905297a592659560905292659560905292659560905292659560956292606052))).map Grid.toRows)
private def box17606_2_gram11_run0 : Option (Grid 12) := box17606_2_gram11_run0Rows.map Grid.ofRows
private theorem box17606_2_gram11_run0_eq : (box17606_2_gram10_left.bind (run row17606Orientation.signs 16 0x905297a592659560905292659560905292659560905292659560956292606052)) = box17606_2_gram11_run0 := by decide +kernel

private theorem box17606_2_gram11_run : box17606_2_gram10_left.bind (run row17606Orientation.signs 16 0x905297a592659560905292659560905292659560905292659560956292606052) = box17606_2_gram11_run0 :=
  box17606_2_gram11_run0_eq

private def box17606_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram11_run0 0 0 1 5 (158793572483719) false).map Grid.toRows)
private def box17606_2_gram11_left : Option (Grid 12) := box17606_2_gram11_leftRows.map Grid.ofRows
private theorem box17606_2_gram11_left_eq : splitChild? row17606Orientation.signs box17606_2_gram11_run0 0 0 1 5 (158793572483719) false = box17606_2_gram11_left := by decide +kernel

private def box17606_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram11_run0 0 0 1 5 (158793572483719) true).map Grid.toRows)
private def box17606_2_gram11_right : Option (Grid 12) := box17606_2_gram11_rightRows.map Grid.ofRows
private theorem box17606_2_gram11_right_eq : splitChild? row17606Orientation.signs box17606_2_gram11_run0 0 0 1 5 (158793572483719) true = box17606_2_gram11_right := by decide +kernel

private def box17606_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram11_left.bind (run row17606Orientation.signs 23 0x328782733241738082302130732043203287739582958572807282b1321097a57095b15440519560925021505310))).map Grid.toRows)
private def box17606_2_gram12_run0 : Option (Grid 12) := box17606_2_gram12_run0Rows.map Grid.ofRows
private theorem box17606_2_gram12_run0_eq : (box17606_2_gram11_left.bind (run row17606Orientation.signs 23 0x328782733241738082302130732043203287739582958572807282b1321097a57095b15440519560925021505310)) = box17606_2_gram12_run0 := by decide +kernel

private theorem box17606_2_gram12_run : box17606_2_gram11_left.bind (run row17606Orientation.signs 23 0x328782733241738082302130732043203287739582958572807282b1321097a57095b15440519560925021505310) = box17606_2_gram12_run0 :=
  box17606_2_gram12_run0_eq

def box17606_2_gram12 : Tree 12 := .close 23 0x328782733241738082302130732043203287739582958572807282b1321097a57095b15440519560925021505310
private theorem box17606_2_gram12_checked : box17606_2_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_2_gram12_run (by decide +kernel)

private def box17606_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram11_right.bind (run row17606Orientation.signs 31 0x31203287739521b4425382b1213032105396634243212130321097a521b4425343219560213032102154425343214250213043203210b154215440515310))).map Grid.toRows)
private def box17606_2_gram13_run0 : Option (Grid 12) := box17606_2_gram13_run0Rows.map Grid.ofRows
private theorem box17606_2_gram13_run0_eq : (box17606_2_gram11_right.bind (run row17606Orientation.signs 31 0x31203287739521b4425382b1213032105396634243212130321097a521b4425343219560213032102154425343214250213043203210b154215440515310)) = box17606_2_gram13_run0 := by decide +kernel

private theorem box17606_2_gram13_run : box17606_2_gram11_right.bind (run row17606Orientation.signs 31 0x31203287739521b4425382b1213032105396634243212130321097a521b4425343219560213032102154425343214250213043203210b154215440515310) = box17606_2_gram13_run0 :=
  box17606_2_gram13_run0_eq

def box17606_2_gram13 : Tree 12 := .close 31 0x31203287739521b4425382b1213032105396634243212130321097a521b4425343219560213032102154425343214250213043203210b154215440515310
private theorem box17606_2_gram13_checked : box17606_2_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box17606_2_gram13_run (by decide +kernel)

def box17606_2_gram11 : Tree 12 := .split 16 0x905297a592659560905292659560905292659560905292659560956292606052 1 5 (158793572483719) box17606_2_gram12 box17606_2_gram13
private theorem box17606_2_gram11_checked : box17606_2_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box17606_2_gram11_run box17606_2_gram11_left_eq box17606_2_gram11_right_eq box17606_2_gram12_checked box17606_2_gram13_checked

private def box17606_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram10_right.bind (run row17606Orientation.signs 32 0x53964253405240316340324043105396425340526340324043105396425340524031634032404310539642534031634032404310539640316340431040524031425043104052403142504310403143103210605240525310))).map Grid.toRows)
private def box17606_2_gram14_run0 : Option (Grid 12) := box17606_2_gram14_run0Rows.map Grid.ofRows
private theorem box17606_2_gram14_run0_eq : (box17606_2_gram10_right.bind (run row17606Orientation.signs 32 0x53964253405240316340324043105396425340526340324043105396425340524031634032404310539642534031634032404310539640316340431040524031425043104052403142504310403143103210605240525310)) = box17606_2_gram14_run0 := by decide +kernel

private def box17606_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram14_run0.bind (run row17606Orientation.signs 12 0x539642534052403163403240431053964253405263403240))).map Grid.toRows)
private def box17606_2_gram14_run32 : Option (Grid 12) := box17606_2_gram14_run32Rows.map Grid.ofRows
private theorem box17606_2_gram14_run32_eq : (box17606_2_gram14_run0.bind (run row17606Orientation.signs 12 0x539642534052403163403240431053964253405263403240)) = box17606_2_gram14_run32 := by decide +kernel

private theorem box17606_2_gram14_run : box17606_2_gram10_right.bind (run row17606Orientation.signs 44 0x53964253405240316340324043105396425340526340324043105396425340524031634032404310539642534031634032404310539640316340431040524031425043104052403142504310403143103210605240525310) = box17606_2_gram14_run32 :=
  run_from_eq row17606Orientation.signs 32 12 0x53964253405240316340324043105396425340526340324043105396425340524031634032404310539642534031634032404310539640316340431040524031425043104052403142504310403143103210605240525310 box17606_2_gram14_run0_eq (box17606_2_gram14_run32_eq)

private def box17606_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram14_run32 0 0 1 5 (158793572483719) false).map Grid.toRows)
private def box17606_2_gram14_left : Option (Grid 12) := box17606_2_gram14_leftRows.map Grid.ofRows
private theorem box17606_2_gram14_left_eq : splitChild? row17606Orientation.signs box17606_2_gram14_run32 0 0 1 5 (158793572483719) false = box17606_2_gram14_left := by decide +kernel

private def box17606_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram14_run32 0 0 1 5 (158793572483719) true).map Grid.toRows)
private def box17606_2_gram14_right : Option (Grid 12) := box17606_2_gram14_rightRows.map Grid.ofRows
private theorem box17606_2_gram14_right_eq : splitChild? row17606Orientation.signs box17606_2_gram14_run32 0 0 1 5 (158793572483719) true = box17606_2_gram14_right := by decide +kernel

private def box17606_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram14_left.bind (run row17606Orientation.signs 32 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b3214321324081544253405240313240431053b884b585b14031b3213240431081544253405240313240431053b884b54253405285b14031b32132404310b15442534052853282b140312150324053104310))).map Grid.toRows)
private def box17606_2_gram15_run0 : Option (Grid 12) := box17606_2_gram15_run0Rows.map Grid.ofRows
private theorem box17606_2_gram15_run0_eq : (box17606_2_gram14_left.bind (run row17606Orientation.signs 32 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b3214321324081544253405240313240431053b884b585b14031b3213240431081544253405240313240431053b884b54253405285b14031b32132404310b15442534052853282b140312150324053104310)) = box17606_2_gram15_run0 := by decide +kernel

private def box17606_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram15_run0.bind (run row17606Orientation.signs 32 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b32143213240815442534052403132404310))).map Grid.toRows)
private def box17606_2_gram15_run32 : Option (Grid 12) := box17606_2_gram15_run32Rows.map Grid.ofRows
private theorem box17606_2_gram15_run32_eq : (box17606_2_gram15_run0.bind (run row17606Orientation.signs 32 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b32143213240815442534052403132404310)) = box17606_2_gram15_run32 := by decide +kernel

private def box17606_2_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram15_run32.bind (run row17606Orientation.signs 32 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5))).map Grid.toRows)
private def box17606_2_gram15_run64 : Option (Grid 12) := box17606_2_gram15_run64Rows.map Grid.ofRows
private theorem box17606_2_gram15_run64_eq : (box17606_2_gram15_run32.bind (run row17606Orientation.signs 32 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5)) = box17606_2_gram15_run64 := by decide +kernel

private def box17606_2_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram15_run64.bind (run row17606Orientation.signs 8 0x73854253405285b19031403143213240))).map Grid.toRows)
private def box17606_2_gram15_run96 : Option (Grid 12) := box17606_2_gram15_run96Rows.map Grid.ofRows
private theorem box17606_2_gram15_run96_eq : (box17606_2_gram15_run64.bind (run row17606Orientation.signs 8 0x73854253405285b19031403143213240)) = box17606_2_gram15_run96 := by decide +kernel

private theorem box17606_2_gram15_run : box17606_2_gram14_left.bind (run row17606Orientation.signs 104 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b3214321324081544253405240313240431053b884b585b14031b3213240431081544253405240313240431053b884b54253405285b14031b32132404310b15442534052853282b140312150324053104310) = box17606_2_gram15_run96 :=
  run_from_eq row17606Orientation.signs 32 72 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b3214321324081544253405240313240431053b884b585b14031b3213240431081544253405240313240431053b884b54253405285b14031b32132404310b15442534052853282b140312150324053104310 box17606_2_gram15_run0_eq (run_from_eq row17606Orientation.signs 32 40 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b32143213240815442534052403132404310 box17606_2_gram15_run32_eq (run_from_eq row17606Orientation.signs 32 8 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5 box17606_2_gram15_run64_eq (box17606_2_gram15_run96_eq)))

private def box17606_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram15_run96 0 0 0 5 (181844881671515) false).map Grid.toRows)
private def box17606_2_gram15_left : Option (Grid 12) := box17606_2_gram15_leftRows.map Grid.ofRows
private theorem box17606_2_gram15_left_eq : splitChild? row17606Orientation.signs box17606_2_gram15_run96 0 0 0 5 (181844881671515) false = box17606_2_gram15_left := by decide +kernel

private def box17606_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_2_gram15_run96 0 0 0 5 (181844881671515) true).map Grid.toRows)
private def box17606_2_gram15_right : Option (Grid 12) := box17606_2_gram15_rightRows.map Grid.ofRows
private theorem box17606_2_gram15_right_eq : splitChild? row17606Orientation.signs box17606_2_gram15_run96 0 0 0 5 (181844881671515) true = box17606_2_gram15_right := by decide +kernel

private def box17606_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram15_left.bind (run row17606Orientation.signs 4 0x403143a9a3855310))).map Grid.toRows)
private def box17606_2_gram16_run0 : Option (Grid 12) := box17606_2_gram16_run0Rows.map Grid.ofRows
private theorem box17606_2_gram16_run0_eq : (box17606_2_gram15_left.bind (run row17606Orientation.signs 4 0x403143a9a3855310)) = box17606_2_gram16_run0 := by decide +kernel

private theorem box17606_2_gram16_run : box17606_2_gram15_left.bind (run row17606Orientation.signs 4 0x403143a9a3855310) = box17606_2_gram16_run0 :=
  box17606_2_gram16_run0_eq

def box17606_2_gram16 : Tree 12 := .close 4 0x403143a9a3855310
private theorem box17606_2_gram16_checked : box17606_2_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box17606_2_gram16_run (by decide +kernel)

private def box17606_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram15_right.bind (run row17606Orientation.signs 13 0x431043a9a385a875406260527532403143219460215032405310))).map Grid.toRows)
private def box17606_2_gram17_run0 : Option (Grid 12) := box17606_2_gram17_run0Rows.map Grid.ofRows
private theorem box17606_2_gram17_run0_eq : (box17606_2_gram15_right.bind (run row17606Orientation.signs 13 0x431043a9a385a875406260527532403143219460215032405310)) = box17606_2_gram17_run0 := by decide +kernel

private theorem box17606_2_gram17_run : box17606_2_gram15_right.bind (run row17606Orientation.signs 13 0x431043a9a385a875406260527532403143219460215032405310) = box17606_2_gram17_run0 :=
  box17606_2_gram17_run0_eq

def box17606_2_gram17 : Tree 12 := .close 13 0x431043a9a385a875406260527532403143219460215032405310
private theorem box17606_2_gram17_checked : box17606_2_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box17606_2_gram17_run (by decide +kernel)

def box17606_2_gram15 : Tree 12 := .split 104 0x73854253405285b1903140314321324053b891a48154425340524031b32143219460324053b884b54253405285b190314031b3214321324053b891a48154425340524031b32143219460324053b884b5a185a8754253405285b14031b3214321324053b88154425340524031b3214321324053b884b54253405285b14031b3214321324081544253405240313240431053b884b585b14031b3213240431081544253405240313240431053b884b54253405285b14031b32132404310b15442534052853282b140312150324053104310 0 5 (181844881671515) box17606_2_gram16 box17606_2_gram17
private theorem box17606_2_gram15_checked : box17606_2_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box17606_2_gram15_run box17606_2_gram15_left_eq box17606_2_gram15_right_eq box17606_2_gram16_checked box17606_2_gram17_checked

private def box17606_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram14_right.bind (run row17606Orientation.signs 32 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253425391439562b3426342853282b192314321213032105396926521b4425395439143634243219460213032105396b1542154b054425363403240213053104310))).map Grid.toRows)
private def box17606_2_gram18_run0 : Option (Grid 12) := box17606_2_gram18_run0Rows.map Grid.ofRows
private theorem box17606_2_gram18_run0_eq : (box17606_2_gram14_right.bind (run row17606Orientation.signs 32 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253425391439562b3426342853282b192314321213032105396926521b4425395439143634243219460213032105396b1542154b054425363403240213053104310)) = box17606_2_gram18_run0 := by decide +kernel

private def box17606_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram18_run0.bind (run row17606Orientation.signs 32 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253))).map Grid.toRows)
private def box17606_2_gram18_run32 : Option (Grid 12) := box17606_2_gram18_run32Rows.map Grid.ofRows
private theorem box17606_2_gram18_run32_eq : (box17606_2_gram18_run0.bind (run row17606Orientation.signs 32 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253)) = box17606_2_gram18_run32 := by decide +kernel

private def box17606_2_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_2_gram18_run32.bind (run row17606Orientation.signs 9 0x328773a5a3959562753282b192b0b9602130))).map Grid.toRows)
private def box17606_2_gram18_run64 : Option (Grid 12) := box17606_2_gram18_run64Rows.map Grid.ofRows
private theorem box17606_2_gram18_run64_eq : (box17606_2_gram18_run32.bind (run row17606Orientation.signs 9 0x328773a5a3959562753282b192b0b9602130)) = box17606_2_gram18_run64 := by decide +kernel

private theorem box17606_2_gram18_run : box17606_2_gram14_right.bind (run row17606Orientation.signs 73 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253425391439562b3426342853282b192314321213032105396926521b4425395439143634243219460213032105396b1542154b054425363403240213053104310) = box17606_2_gram18_run64 :=
  run_from_eq row17606Orientation.signs 32 41 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253425391439562b3426342853282b192314321213032105396926521b4425395439143634243219460213032105396b1542154b054425363403240213053104310 box17606_2_gram18_run0_eq (run_from_eq row17606Orientation.signs 32 9 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253 box17606_2_gram18_run32_eq (box17606_2_gram18_run64_eq))

def box17606_2_gram18 : Tree 12 := .close 73 0x328773a5a3959562753282b192b0b96021305310321053967385926585b421b4b054b9834253956250624062b942b642b3426342b042604292314031842143212130321073b8539684b5926521b4b3548253425391439562b3426342853282b192314321213032105396926521b4425395439143634243219460213032105396b1542154b054425363403240213053104310
private theorem box17606_2_gram18_checked : box17606_2_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box17606_2_gram18_run (by decide +kernel)

def box17606_2_gram14 : Tree 12 := .split 44 0x53964253405240316340324043105396425340526340324043105396425340524031634032404310539642534031634032404310539640316340431040524031425043104052403142504310403143103210605240525310 1 5 (158793572483719) box17606_2_gram15 box17606_2_gram18
private theorem box17606_2_gram14_checked : box17606_2_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box17606_2_gram14_run box17606_2_gram14_left_eq box17606_2_gram14_right_eq box17606_2_gram15_checked box17606_2_gram18_checked

def box17606_2_gram10 : Tree 12 := .split 0 0x0 0 5 (158793572483719) box17606_2_gram11 box17606_2_gram14
private theorem box17606_2_gram10_checked : box17606_2_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_2_gram10_run box17606_2_gram10_left_eq box17606_2_gram10_right_eq box17606_2_gram11_checked box17606_2_gram14_checked

def box17606_2_gram6 : Tree 12 := .split 0 0x0 1 5 (112690954108126) box17606_2_gram7 box17606_2_gram10
private theorem box17606_2_gram6_checked : box17606_2_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_2_gram6_run box17606_2_gram6_left_eq box17606_2_gram6_right_eq box17606_2_gram7_checked box17606_2_gram10_checked

def box17606_2_gram0 : Tree 12 := .split 1 0x2130 0 5 (112690954108126) box17606_2_gram1 box17606_2_gram6
private theorem box17606_2_gram0_checked : box17606_2_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_2_start = true :=
  Tree.checkToFrom_split_eq box17606_2_gram0_run box17606_2_gram0_left_eq box17606_2_gram0_right_eq box17606_2_gram1_checked box17606_2_gram6_checked

def box17606_2 : CoherenceTree 12 := .box box17606_2_gram0

theorem box17606_2_checked : box17606_2.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box17606_2_gram0)
    box17606_2_start_eq box17606_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
