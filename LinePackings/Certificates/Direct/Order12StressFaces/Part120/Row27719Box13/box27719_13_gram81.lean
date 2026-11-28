module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

/-! # Gram checks for row 27719 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram80_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_13_gram81_run0 : Option (Grid 12) := box27719_13_gram81_run0Rows.map Grid.ofRows
private theorem box27719_13_gram81_run0_eq : (box27719_13_gram80_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_13_gram81_run0 := by decide +kernel

private theorem box27719_13_gram81_run : box27719_13_gram80_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_13_gram81_run0 :=
  box27719_13_gram81_run0_eq

private def box27719_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram81_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27719_13_gram81_left : Option (Grid 12) := box27719_13_gram81_leftRows.map Grid.ofRows
private theorem box27719_13_gram81_left_eq : splitChild? row27719Orientation.signs box27719_13_gram81_run0 0 0 0 6 (186300274118917) false = box27719_13_gram81_left := by decide +kernel

private def box27719_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram81_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27719_13_gram81_right : Option (Grid 12) := box27719_13_gram81_rightRows.map Grid.ofRows
private theorem box27719_13_gram81_right_eq : splitChild? row27719Orientation.signs box27719_13_gram81_run0 0 0 0 6 (186300274118917) true = box27719_13_gram81_right := by decide +kernel

private def box27719_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram81_left.bind (run row27719Orientation.signs 2 0xb0652160))).map Grid.toRows)
private def box27719_13_gram82_run0 : Option (Grid 12) := box27719_13_gram82_run0Rows.map Grid.ofRows
private theorem box27719_13_gram82_run0_eq : (box27719_13_gram81_left.bind (run row27719Orientation.signs 2 0xb0652160)) = box27719_13_gram82_run0 := by decide +kernel

private theorem box27719_13_gram82_run : box27719_13_gram81_left.bind (run row27719Orientation.signs 2 0xb0652160) = box27719_13_gram82_run0 :=
  box27719_13_gram82_run0_eq

private def box27719_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram82_run0 0 0 1 6 (142481401950508) false).map Grid.toRows)
private def box27719_13_gram82_left : Option (Grid 12) := box27719_13_gram82_leftRows.map Grid.ofRows
private theorem box27719_13_gram82_left_eq : splitChild? row27719Orientation.signs box27719_13_gram82_run0 0 0 1 6 (142481401950508) false = box27719_13_gram82_left := by decide +kernel

private def box27719_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram82_run0 0 0 1 6 (142481401950508) true).map Grid.toRows)
private def box27719_13_gram82_right : Option (Grid 12) := box27719_13_gram82_rightRows.map Grid.ofRows
private theorem box27719_13_gram82_right_eq : splitChild? row27719Orientation.signs box27719_13_gram82_run0 0 0 1 6 (142481401950508) true = box27719_13_gram82_right := by decide +kernel

private def box27719_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram82_left.bind (run row27719Orientation.signs 27 0x42a7a48684b164b1b490406242a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b1655261b06150616310))).map Grid.toRows)
private def box27719_13_gram83_run0 : Option (Grid 12) := box27719_13_gram83_run0Rows.map Grid.ofRows
private theorem box27719_13_gram83_run0_eq : (box27719_13_gram82_left.bind (run row27719Orientation.signs 27 0x42a7a48684b164b1b490406242a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b1655261b06150616310)) = box27719_13_gram83_run0 := by decide +kernel

private theorem box27719_13_gram83_run : box27719_13_gram82_left.bind (run row27719Orientation.signs 27 0x42a7a48684b164b1b490406242a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b1655261b06150616310) = box27719_13_gram83_run0 :=
  box27719_13_gram83_run0_eq

private def box27719_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram83_run0 0 0 0 6 (174970418260589) false).map Grid.toRows)
private def box27719_13_gram83_left : Option (Grid 12) := box27719_13_gram83_leftRows.map Grid.ofRows
private theorem box27719_13_gram83_left_eq : splitChild? row27719Orientation.signs box27719_13_gram83_run0 0 0 0 6 (174970418260589) false = box27719_13_gram83_left := by decide +kernel

private def box27719_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram83_run0 0 0 0 6 (174970418260589) true).map Grid.toRows)
private def box27719_13_gram83_right : Option (Grid 12) := box27719_13_gram83_rightRows.map Grid.ofRows
private theorem box27719_13_gram83_right_eq : splitChild? row27719Orientation.signs box27719_13_gram83_run0 0 0 0 6 (174970418260589) true = box27719_13_gram83_right := by decide +kernel

private def box27719_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram83_left.bind (run row27719Orientation.signs 13 0x604264b1b421b49042a7a486a263a653406242b1b06121606310))).map Grid.toRows)
private def box27719_13_gram84_run0 : Option (Grid 12) := box27719_13_gram84_run0Rows.map Grid.ofRows
private theorem box27719_13_gram84_run0_eq : (box27719_13_gram83_left.bind (run row27719Orientation.signs 13 0x604264b1b421b49042a7a486a263a653406242b1b06121606310)) = box27719_13_gram84_run0 := by decide +kernel

private theorem box27719_13_gram84_run : box27719_13_gram83_left.bind (run row27719Orientation.signs 13 0x604264b1b421b49042a7a486a263a653406242b1b06121606310) = box27719_13_gram84_run0 :=
  box27719_13_gram84_run0_eq

def box27719_13_gram84 : Tree 12 := .close 13 0x604264b1b421b49042a7a486a263a653406242b1b06121606310
private theorem box27719_13_gram84_checked : box27719_13_gram84.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram84_run (by decide +kernel)

private def box27719_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram83_right.bind (run row27719Orientation.signs 12 0x642042a7a486a263406284b164b142b1b241b42121606310))).map Grid.toRows)
private def box27719_13_gram85_run0 : Option (Grid 12) := box27719_13_gram85_run0Rows.map Grid.ofRows
private theorem box27719_13_gram85_run0_eq : (box27719_13_gram83_right.bind (run row27719Orientation.signs 12 0x642042a7a486a263406284b164b142b1b241b42121606310)) = box27719_13_gram85_run0 := by decide +kernel

private theorem box27719_13_gram85_run : box27719_13_gram83_right.bind (run row27719Orientation.signs 12 0x642042a7a486a263406284b164b142b1b241b42121606310) = box27719_13_gram85_run0 :=
  box27719_13_gram85_run0_eq

def box27719_13_gram85 : Tree 12 := .close 12 0x642042a7a486a263406284b164b142b1b241b42121606310
private theorem box27719_13_gram85_checked : box27719_13_gram85.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram85_run (by decide +kernel)

def box27719_13_gram83 : Tree 12 := .split 27 0x42a7a48684b164b1b490406242a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b1655261b06150616310 0 6 (174970418260589) box27719_13_gram84 box27719_13_gram85
private theorem box27719_13_gram83_checked : box27719_13_gram83.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram83_run box27719_13_gram83_left_eq box27719_13_gram83_right_eq box27719_13_gram84_checked box27719_13_gram85_checked

private def box27719_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram82_right.bind (run row27719Orientation.signs 32 0x42a7a486406284b164b14231b4904310406242a7a486a26384b164b14231b490435084b9a38686b154b1b0616451b49054903250b410b165b065526150616310))).map Grid.toRows)
private def box27719_13_gram86_run0 : Option (Grid 12) := box27719_13_gram86_run0Rows.map Grid.ofRows
private theorem box27719_13_gram86_run0_eq : (box27719_13_gram82_right.bind (run row27719Orientation.signs 32 0x42a7a486406284b164b14231b4904310406242a7a486a26384b164b14231b490435084b9a38686b154b1b0616451b49054903250b410b165b065526150616310)) = box27719_13_gram86_run0 := by decide +kernel

private theorem box27719_13_gram86_run : box27719_13_gram82_right.bind (run row27719Orientation.signs 32 0x42a7a486406284b164b14231b4904310406242a7a486a26384b164b14231b490435084b9a38686b154b1b0616451b49054903250b410b165b065526150616310) = box27719_13_gram86_run0 :=
  box27719_13_gram86_run0_eq

private def box27719_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram86_run0 0 0 0 6 (174970418260589) false).map Grid.toRows)
private def box27719_13_gram86_left : Option (Grid 12) := box27719_13_gram86_leftRows.map Grid.ofRows
private theorem box27719_13_gram86_left_eq : splitChild? row27719Orientation.signs box27719_13_gram86_run0 0 0 0 6 (174970418260589) false = box27719_13_gram86_left := by decide +kernel

private def box27719_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram86_run0 0 0 0 6 (174970418260589) true).map Grid.toRows)
private def box27719_13_gram86_right : Option (Grid 12) := box27719_13_gram86_rightRows.map Grid.ofRows
private theorem box27719_13_gram86_right_eq : splitChild? row27719Orientation.signs box27719_13_gram86_run0 0 0 0 6 (174970418260589) true = box27719_13_gram86_right := by decide +kernel

private def box27719_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram86_left.bind (run row27719Orientation.signs 8 0x42a7a4868463a263a472426064206310))).map Grid.toRows)
private def box27719_13_gram87_run0 : Option (Grid 12) := box27719_13_gram87_run0Rows.map Grid.ofRows
private theorem box27719_13_gram87_run0_eq : (box27719_13_gram86_left.bind (run row27719Orientation.signs 8 0x42a7a4868463a263a472426064206310)) = box27719_13_gram87_run0 := by decide +kernel

private theorem box27719_13_gram87_run : box27719_13_gram86_left.bind (run row27719Orientation.signs 8 0x42a7a4868463a263a472426064206310) = box27719_13_gram87_run0 :=
  box27719_13_gram87_run0_eq

def box27719_13_gram87 : Tree 12 := .close 8 0x42a7a4868463a263a472426064206310
private theorem box27719_13_gram87_checked : box27719_13_gram87.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram87_run (by decide +kernel)

private def box27719_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram86_right.bind (run row27719Orientation.signs 14 0x54215460642042a7a4868463a2635263406250614231432121606310))).map Grid.toRows)
private def box27719_13_gram88_run0 : Option (Grid 12) := box27719_13_gram88_run0Rows.map Grid.ofRows
private theorem box27719_13_gram88_run0_eq : (box27719_13_gram86_right.bind (run row27719Orientation.signs 14 0x54215460642042a7a4868463a2635263406250614231432121606310)) = box27719_13_gram88_run0 := by decide +kernel

private theorem box27719_13_gram88_run : box27719_13_gram86_right.bind (run row27719Orientation.signs 14 0x54215460642042a7a4868463a2635263406250614231432121606310) = box27719_13_gram88_run0 :=
  box27719_13_gram88_run0_eq

def box27719_13_gram88 : Tree 12 := .close 14 0x54215460642042a7a4868463a2635263406250614231432121606310
private theorem box27719_13_gram88_checked : box27719_13_gram88.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram88_run (by decide +kernel)

def box27719_13_gram86 : Tree 12 := .split 32 0x42a7a486406284b164b14231b4904310406242a7a486a26384b164b14231b490435084b9a38686b154b1b0616451b49054903250b410b165b065526150616310 0 6 (174970418260589) box27719_13_gram87 box27719_13_gram88
private theorem box27719_13_gram86_checked : box27719_13_gram86.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram86_run box27719_13_gram86_left_eq box27719_13_gram86_right_eq box27719_13_gram87_checked box27719_13_gram88_checked

def box27719_13_gram82 : Tree 12 := .split 2 0xb0652160 1 6 (142481401950508) box27719_13_gram83 box27719_13_gram86
private theorem box27719_13_gram82_checked : box27719_13_gram82.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram82_run box27719_13_gram82_left_eq box27719_13_gram82_right_eq box27719_13_gram83_checked box27719_13_gram86_checked

private def box27719_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram81_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_13_gram89_run0 : Option (Grid 12) := box27719_13_gram89_run0Rows.map Grid.ofRows
private theorem box27719_13_gram89_run0_eq : (box27719_13_gram81_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_13_gram89_run0 := by decide +kernel

private theorem box27719_13_gram89_run : box27719_13_gram81_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_13_gram89_run0 :=
  box27719_13_gram89_run0_eq

private def box27719_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram89_run0 0 0 1 6 (142481401950508) false).map Grid.toRows)
private def box27719_13_gram89_left : Option (Grid 12) := box27719_13_gram89_leftRows.map Grid.ofRows
private theorem box27719_13_gram89_left_eq : splitChild? row27719Orientation.signs box27719_13_gram89_run0 0 0 1 6 (142481401950508) false = box27719_13_gram89_left := by decide +kernel

private def box27719_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram89_run0 0 0 1 6 (142481401950508) true).map Grid.toRows)
private def box27719_13_gram89_right : Option (Grid 12) := box27719_13_gram89_rightRows.map Grid.ofRows
private theorem box27719_13_gram89_right_eq : splitChild? row27719Orientation.signs box27719_13_gram89_run0 0 0 1 6 (142481401950508) true = box27719_13_gram89_right := by decide +kernel

private def box27719_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram89_left.bind (run row27719Orientation.signs 9 0x648184b96451b490b41086b184b1b061b165))).map Grid.toRows)
private def box27719_13_gram90_run0 : Option (Grid 12) := box27719_13_gram90_run0Rows.map Grid.ofRows
private theorem box27719_13_gram90_run0_eq : (box27719_13_gram89_left.bind (run row27719Orientation.signs 9 0x648184b96451b490b41086b184b1b061b165)) = box27719_13_gram90_run0 := by decide +kernel

private theorem box27719_13_gram90_run : box27719_13_gram89_left.bind (run row27719Orientation.signs 9 0x648184b96451b490b41086b184b1b061b165) = box27719_13_gram90_run0 :=
  box27719_13_gram90_run0_eq

private def box27719_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram90_run0 0 0 0 6 (197630129977245) false).map Grid.toRows)
private def box27719_13_gram90_left : Option (Grid 12) := box27719_13_gram90_leftRows.map Grid.ofRows
private theorem box27719_13_gram90_left_eq : splitChild? row27719Orientation.signs box27719_13_gram90_run0 0 0 0 6 (197630129977245) false = box27719_13_gram90_left := by decide +kernel

private def box27719_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram90_run0 0 0 0 6 (197630129977245) true).map Grid.toRows)
private def box27719_13_gram90_right : Option (Grid 12) := box27719_13_gram90_rightRows.map Grid.ofRows
private theorem box27719_13_gram90_right_eq : splitChild? row27719Orientation.signs box27719_13_gram90_run0 0 0 0 6 (197630129977245) true = box27719_13_gram90_right := by decide +kernel

private def box27719_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram90_left.bind (run row27719Orientation.signs 30 0x43214310321043b942a743a6a48621b4a472406284b164b1b241b42142a7a486a26384b164b142b1b4903250a386b365b2615261b061506121606310))).map Grid.toRows)
private def box27719_13_gram91_run0 : Option (Grid 12) := box27719_13_gram91_run0Rows.map Grid.ofRows
private theorem box27719_13_gram91_run0_eq : (box27719_13_gram90_left.bind (run row27719Orientation.signs 30 0x43214310321043b942a743a6a48621b4a472406284b164b1b241b42142a7a486a26384b164b142b1b4903250a386b365b2615261b061506121606310)) = box27719_13_gram91_run0 := by decide +kernel

private theorem box27719_13_gram91_run : box27719_13_gram90_left.bind (run row27719Orientation.signs 30 0x43214310321043b942a743a6a48621b4a472406284b164b1b241b42142a7a486a26384b164b142b1b4903250a386b365b2615261b061506121606310) = box27719_13_gram91_run0 :=
  box27719_13_gram91_run0_eq

def box27719_13_gram91 : Tree 12 := .close 30 0x43214310321043b942a743a6a48621b4a472406284b164b1b241b42142a7a486a26384b164b142b1b4903250a386b365b2615261b061506121606310
private theorem box27719_13_gram91_checked : box27719_13_gram91.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram91_run (by decide +kernel)

private def box27719_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram90_right.bind (run row27719Orientation.signs 15 0x42a7a486a386a983a26386b184b164b1b4903210a3868163b06121606310))).map Grid.toRows)
private def box27719_13_gram92_run0 : Option (Grid 12) := box27719_13_gram92_run0Rows.map Grid.ofRows
private theorem box27719_13_gram92_run0_eq : (box27719_13_gram90_right.bind (run row27719Orientation.signs 15 0x42a7a486a386a983a26386b184b164b1b4903210a3868163b06121606310)) = box27719_13_gram92_run0 := by decide +kernel

private theorem box27719_13_gram92_run : box27719_13_gram90_right.bind (run row27719Orientation.signs 15 0x42a7a486a386a983a26386b184b164b1b4903210a3868163b06121606310) = box27719_13_gram92_run0 :=
  box27719_13_gram92_run0_eq

private def box27719_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram92_run0 0 0 1 6 (131401637969664) false).map Grid.toRows)
private def box27719_13_gram92_left : Option (Grid 12) := box27719_13_gram92_leftRows.map Grid.ofRows
private theorem box27719_13_gram92_left_eq : splitChild? row27719Orientation.signs box27719_13_gram92_run0 0 0 1 6 (131401637969664) false = box27719_13_gram92_left := by decide +kernel

private def box27719_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram92_run0 0 0 1 6 (131401637969664) true).map Grid.toRows)
private def box27719_13_gram92_right : Option (Grid 12) := box27719_13_gram92_rightRows.map Grid.ofRows
private theorem box27719_13_gram92_right_eq : splitChild? row27719Orientation.signs box27719_13_gram92_run0 0 0 1 6 (131401637969664) true = box27719_13_gram92_right := by decide +kernel

private def box27719_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram92_left.bind (run row27719Orientation.signs 32 0xa094a074a054a95354b270b240b2a472b742b04242b140b1b261b061a051b241b421b490531042a7a486a386b165a274b764a263a653a472764286b164b142b15361b26152613261b061506121606310))).map Grid.toRows)
private def box27719_13_gram93_run0 : Option (Grid 12) := box27719_13_gram93_run0Rows.map Grid.ofRows
private theorem box27719_13_gram93_run0_eq : (box27719_13_gram92_left.bind (run row27719Orientation.signs 32 0xa094a074a054a95354b270b240b2a472b742b04242b140b1b261b061a051b241b421b490531042a7a486a386b165a274b764a263a653a472764286b164b142b15361b26152613261b061506121606310)) = box27719_13_gram93_run0 := by decide +kernel

private def box27719_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram93_run0.bind (run row27719Orientation.signs 8 0xa094a074a054a95354b270b240b2a472))).map Grid.toRows)
private def box27719_13_gram93_run32 : Option (Grid 12) := box27719_13_gram93_run32Rows.map Grid.ofRows
private theorem box27719_13_gram93_run32_eq : (box27719_13_gram93_run0.bind (run row27719Orientation.signs 8 0xa094a074a054a95354b270b240b2a472)) = box27719_13_gram93_run32 := by decide +kernel

private theorem box27719_13_gram93_run : box27719_13_gram92_left.bind (run row27719Orientation.signs 40 0xa094a074a054a95354b270b240b2a472b742b04242b140b1b261b061a051b241b421b490531042a7a486a386b165a274b764a263a653a472764286b164b142b15361b26152613261b061506121606310) = box27719_13_gram93_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0xa094a074a054a95354b270b240b2a472b742b04242b140b1b261b061a051b241b421b490531042a7a486a386b165a274b764a263a653a472764286b164b142b15361b26152613261b061506121606310 box27719_13_gram93_run0_eq (box27719_13_gram93_run32_eq)

def box27719_13_gram93 : Tree 12 := .close 40 0xa094a074a054a95354b270b240b2a472b742b04242b140b1b261b061a051b241b421b490531042a7a486a386b165a274b764a263a653a472764286b164b142b15361b26152613261b061506121606310
private theorem box27719_13_gram93_checked : box27719_13_gram93.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram93_run (by decide +kernel)

private def box27719_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram92_right.bind (run row27719Orientation.signs 12 0xb241b49042a7a486b165a263a65364815361b261b0616310))).map Grid.toRows)
private def box27719_13_gram94_run0 : Option (Grid 12) := box27719_13_gram94_run0Rows.map Grid.ofRows
private theorem box27719_13_gram94_run0_eq : (box27719_13_gram92_right.bind (run row27719Orientation.signs 12 0xb241b49042a7a486b165a263a65364815361b261b0616310)) = box27719_13_gram94_run0 := by decide +kernel

private theorem box27719_13_gram94_run : box27719_13_gram92_right.bind (run row27719Orientation.signs 12 0xb241b49042a7a486b165a263a65364815361b261b0616310) = box27719_13_gram94_run0 :=
  box27719_13_gram94_run0_eq

def box27719_13_gram94 : Tree 12 := .close 12 0xb241b49042a7a486b165a263a65364815361b261b0616310
private theorem box27719_13_gram94_checked : box27719_13_gram94.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram94_run (by decide +kernel)

def box27719_13_gram92 : Tree 12 := .split 15 0x42a7a486a386a983a26386b184b164b1b4903210a3868163b06121606310 1 6 (131401637969664) box27719_13_gram93 box27719_13_gram94
private theorem box27719_13_gram92_checked : box27719_13_gram92.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram92_run box27719_13_gram92_left_eq box27719_13_gram92_right_eq box27719_13_gram93_checked box27719_13_gram94_checked

def box27719_13_gram90 : Tree 12 := .split 9 0x648184b96451b490b41086b184b1b061b165 0 6 (197630129977245) box27719_13_gram91 box27719_13_gram92
private theorem box27719_13_gram90_checked : box27719_13_gram90.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram90_run box27719_13_gram90_left_eq box27719_13_gram90_right_eq box27719_13_gram91_checked box27719_13_gram92_checked

private def box27719_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram89_right.bind (run row27719Orientation.signs 11 0x84b96451b49086b154b1b0615490b410b165b0615061))).map Grid.toRows)
private def box27719_13_gram95_run0 : Option (Grid 12) := box27719_13_gram95_run0Rows.map Grid.ofRows
private theorem box27719_13_gram95_run0_eq : (box27719_13_gram89_right.bind (run row27719Orientation.signs 11 0x84b96451b49086b154b1b0615490b410b165b0615061)) = box27719_13_gram95_run0 := by decide +kernel

private theorem box27719_13_gram95_run : box27719_13_gram89_right.bind (run row27719Orientation.signs 11 0x84b96451b49086b154b1b0615490b410b165b0615061) = box27719_13_gram95_run0 :=
  box27719_13_gram95_run0_eq

private def box27719_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram95_run0 0 0 0 6 (197630129977245) false).map Grid.toRows)
private def box27719_13_gram95_left : Option (Grid 12) := box27719_13_gram95_leftRows.map Grid.ofRows
private theorem box27719_13_gram95_left_eq : splitChild? row27719Orientation.signs box27719_13_gram95_run0 0 0 0 6 (197630129977245) false = box27719_13_gram95_left := by decide +kernel

private def box27719_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram95_run0 0 0 0 6 (197630129977245) true).map Grid.toRows)
private def box27719_13_gram95_right : Option (Grid 12) := box27719_13_gram95_rightRows.map Grid.ofRows
private theorem box27719_13_gram95_right_eq : splitChild? row27719Orientation.signs box27719_13_gram95_run0 0 0 0 6 (197630129977245) true = box27719_13_gram95_right := by decide +kernel

private def box27719_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram95_left.bind (run row27719Orientation.signs 21 0xb0944062b042b241b421b24042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310))).map Grid.toRows)
private def box27719_13_gram96_run0 : Option (Grid 12) := box27719_13_gram96_run0Rows.map Grid.ofRows
private theorem box27719_13_gram96_run0_eq : (box27719_13_gram95_left.bind (run row27719Orientation.signs 21 0xb0944062b042b241b421b24042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310)) = box27719_13_gram96_run0 := by decide +kernel

private theorem box27719_13_gram96_run : box27719_13_gram95_left.bind (run row27719Orientation.signs 21 0xb0944062b042b241b421b24042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310) = box27719_13_gram96_run0 :=
  box27719_13_gram96_run0_eq

def box27719_13_gram96 : Tree 12 := .close 21 0xb0944062b042b241b421b24042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310
private theorem box27719_13_gram96_checked : box27719_13_gram96.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram96_run (by decide +kernel)

private def box27719_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram95_right.bind (run row27719Orientation.signs 9 0x84b1b4903250a3865261b061506121606310))).map Grid.toRows)
private def box27719_13_gram97_run0 : Option (Grid 12) := box27719_13_gram97_run0Rows.map Grid.ofRows
private theorem box27719_13_gram97_run0_eq : (box27719_13_gram95_right.bind (run row27719Orientation.signs 9 0x84b1b4903250a3865261b061506121606310)) = box27719_13_gram97_run0 := by decide +kernel

private theorem box27719_13_gram97_run : box27719_13_gram95_right.bind (run row27719Orientation.signs 9 0x84b1b4903250a3865261b061506121606310) = box27719_13_gram97_run0 :=
  box27719_13_gram97_run0_eq

private def box27719_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram97_run0 0 0 1 6 (153561165931352) false).map Grid.toRows)
private def box27719_13_gram97_left : Option (Grid 12) := box27719_13_gram97_leftRows.map Grid.ofRows
private theorem box27719_13_gram97_left_eq : splitChild? row27719Orientation.signs box27719_13_gram97_run0 0 0 1 6 (153561165931352) false = box27719_13_gram97_left := by decide +kernel

private def box27719_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram97_run0 0 0 1 6 (153561165931352) true).map Grid.toRows)
private def box27719_13_gram97_right : Option (Grid 12) := box27719_13_gram97_rightRows.map Grid.ofRows
private theorem box27719_13_gram97_right_eq : splitChild? row27719Orientation.signs box27719_13_gram97_run0 0 0 1 6 (153561165931352) true = box27719_13_gram97_right := by decide +kernel

private def box27719_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram97_left.bind (run row27719Orientation.signs 25 0x106550b2b04242b140b1b261b061b241b421b49042a7a486b165a263a653905386b164b142b15361b261b061506121606310))).map Grid.toRows)
private def box27719_13_gram98_run0 : Option (Grid 12) := box27719_13_gram98_run0Rows.map Grid.ofRows
private theorem box27719_13_gram98_run0_eq : (box27719_13_gram97_left.bind (run row27719Orientation.signs 25 0x106550b2b04242b140b1b261b061b241b421b49042a7a486b165a263a653905386b164b142b15361b261b061506121606310)) = box27719_13_gram98_run0 := by decide +kernel

private theorem box27719_13_gram98_run : box27719_13_gram97_left.bind (run row27719Orientation.signs 25 0x106550b2b04242b140b1b261b061b241b421b49042a7a486b165a263a653905386b164b142b15361b261b061506121606310) = box27719_13_gram98_run0 :=
  box27719_13_gram98_run0_eq

def box27719_13_gram98 : Tree 12 := .close 25 0x106550b2b04242b140b1b261b061b241b421b49042a7a486b165a263a653905386b164b142b15361b261b061506121606310
private theorem box27719_13_gram98_checked : box27719_13_gram98.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram98_run (by decide +kernel)

private def box27719_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram97_right.bind (run row27719Orientation.signs 17 0x42a7a486a263a65386b184b164b142b1b2615321b4903250b1655261b06150616310))).map Grid.toRows)
private def box27719_13_gram99_run0 : Option (Grid 12) := box27719_13_gram99_run0Rows.map Grid.ofRows
private theorem box27719_13_gram99_run0_eq : (box27719_13_gram97_right.bind (run row27719Orientation.signs 17 0x42a7a486a263a65386b184b164b142b1b2615321b4903250b1655261b06150616310)) = box27719_13_gram99_run0 := by decide +kernel

private theorem box27719_13_gram99_run : box27719_13_gram97_right.bind (run row27719Orientation.signs 17 0x42a7a486a263a65386b184b164b142b1b2615321b4903250b1655261b06150616310) = box27719_13_gram99_run0 :=
  box27719_13_gram99_run0_eq

def box27719_13_gram99 : Tree 12 := .close 17 0x42a7a486a263a65386b184b164b142b1b2615321b4903250b1655261b06150616310
private theorem box27719_13_gram99_checked : box27719_13_gram99.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram99_run (by decide +kernel)

def box27719_13_gram97 : Tree 12 := .split 9 0x84b1b4903250a3865261b061506121606310 1 6 (153561165931352) box27719_13_gram98 box27719_13_gram99
private theorem box27719_13_gram97_checked : box27719_13_gram97.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram97_run box27719_13_gram97_left_eq box27719_13_gram97_right_eq box27719_13_gram98_checked box27719_13_gram99_checked

def box27719_13_gram95 : Tree 12 := .split 11 0x84b96451b49086b154b1b0615490b410b165b0615061 0 6 (197630129977245) box27719_13_gram96 box27719_13_gram97
private theorem box27719_13_gram95_checked : box27719_13_gram95.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram95_run box27719_13_gram95_left_eq box27719_13_gram95_right_eq box27719_13_gram96_checked box27719_13_gram97_checked

def box27719_13_gram89 : Tree 12 := .split 2 0xb0655061 1 6 (142481401950508) box27719_13_gram90 box27719_13_gram95
private theorem box27719_13_gram89_checked : box27719_13_gram89.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram89_run box27719_13_gram89_left_eq box27719_13_gram89_right_eq box27719_13_gram90_checked box27719_13_gram95_checked

def box27719_13_gram81 : Tree 12 := .split 1 0xb165 0 6 (186300274118917) box27719_13_gram82 box27719_13_gram89
theorem box27719_13_gram81_checked : box27719_13_gram81.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram81_run box27719_13_gram81_left_eq box27719_13_gram81_right_eq box27719_13_gram82_checked box27719_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
