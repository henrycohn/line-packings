module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

/-! # Gram checks for row 27719 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram102_left.bind (run row27719Orientation.signs 2 0x84b1b165))).map Grid.toRows)
private def box27719_15_gram103_run0 : Option (Grid 12) := box27719_15_gram103_run0Rows.map Grid.ofRows
private theorem box27719_15_gram103_run0_eq : (box27719_15_gram102_left.bind (run row27719Orientation.signs 2 0x84b1b165)) = box27719_15_gram103_run0 := by decide +kernel

private theorem box27719_15_gram103_run : box27719_15_gram102_left.bind (run row27719Orientation.signs 2 0x84b1b165) = box27719_15_gram103_run0 :=
  box27719_15_gram103_run0_eq

private def box27719_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram103_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27719_15_gram103_left : Option (Grid 12) := box27719_15_gram103_leftRows.map Grid.ofRows
private theorem box27719_15_gram103_left_eq : splitChild? row27719Orientation.signs box27719_15_gram103_run0 0 0 0 6 (187221046937459) false = box27719_15_gram103_left := by decide +kernel

private def box27719_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram103_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27719_15_gram103_right : Option (Grid 12) := box27719_15_gram103_rightRows.map Grid.ofRows
private theorem box27719_15_gram103_right_eq : splitChild? row27719Orientation.signs box27719_15_gram103_run0 0 0 0 6 (187221046937459) true = box27719_15_gram103_right := by decide +kernel

private def box27719_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram103_left.bind (run row27719Orientation.signs 11 0x64b9965396a38493a98343b1a386b365b06521606310))).map Grid.toRows)
private def box27719_15_gram104_run0 : Option (Grid 12) := box27719_15_gram104_run0Rows.map Grid.ofRows
private theorem box27719_15_gram104_run0_eq : (box27719_15_gram103_left.bind (run row27719Orientation.signs 11 0x64b9965396a38493a98343b1a386b365b06521606310)) = box27719_15_gram104_run0 := by decide +kernel

private theorem box27719_15_gram104_run : box27719_15_gram103_left.bind (run row27719Orientation.signs 11 0x64b9965396a38493a98343b1a386b365b06521606310) = box27719_15_gram104_run0 :=
  box27719_15_gram104_run0_eq

private def box27719_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram104_run0 0 0 1 6 (143719492372233) false).map Grid.toRows)
private def box27719_15_gram104_left : Option (Grid 12) := box27719_15_gram104_leftRows.map Grid.ofRows
private theorem box27719_15_gram104_left_eq : splitChild? row27719Orientation.signs box27719_15_gram104_run0 0 0 1 6 (143719492372233) false = box27719_15_gram104_left := by decide +kernel

private def box27719_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram104_run0 0 0 1 6 (143719492372233) true).map Grid.toRows)
private def box27719_15_gram104_right : Option (Grid 12) := box27719_15_gram104_rightRows.map Grid.ofRows
private theorem box27719_15_gram104_right_eq : splitChild? row27719Orientation.signs box27719_15_gram104_run0 0 0 1 6 (143719492372233) true = box27719_15_gram104_right := by decide +kernel

private def box27719_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram104_left.bind (run row27719Orientation.signs 6 0x84b986b1b490b1656481b061))).map Grid.toRows)
private def box27719_15_gram105_run0 : Option (Grid 12) := box27719_15_gram105_run0Rows.map Grid.ofRows
private theorem box27719_15_gram105_run0_eq : (box27719_15_gram104_left.bind (run row27719Orientation.signs 6 0x84b986b1b490b1656481b061)) = box27719_15_gram105_run0 := by decide +kernel

private theorem box27719_15_gram105_run : box27719_15_gram104_left.bind (run row27719Orientation.signs 6 0x84b986b1b490b1656481b061) = box27719_15_gram105_run0 :=
  box27719_15_gram105_run0_eq

private def box27719_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram105_run0 0 0 0 6 (175982141581469) false).map Grid.toRows)
private def box27719_15_gram105_left : Option (Grid 12) := box27719_15_gram105_leftRows.map Grid.ofRows
private theorem box27719_15_gram105_left_eq : splitChild? row27719Orientation.signs box27719_15_gram105_run0 0 0 0 6 (175982141581469) false = box27719_15_gram105_left := by decide +kernel

private def box27719_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram105_run0 0 0 0 6 (175982141581469) true).map Grid.toRows)
private def box27719_15_gram105_right : Option (Grid 12) := box27719_15_gram105_rightRows.map Grid.ofRows
private theorem box27719_15_gram105_right_eq : splitChild? row27719Orientation.signs box27719_15_gram105_run0 0 0 0 6 (175982141581469) true = box27719_15_gram105_right := by decide +kernel

private def box27719_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram105_left.bind (run row27719Orientation.signs 29 0x431043b9b365406264b142b1b241b4215321325042a7a486a2635263a65384b164b142b15321b49052603250a386b2615261b061506121606310))).map Grid.toRows)
private def box27719_15_gram106_run0 : Option (Grid 12) := box27719_15_gram106_run0Rows.map Grid.ofRows
private theorem box27719_15_gram106_run0_eq : (box27719_15_gram105_left.bind (run row27719Orientation.signs 29 0x431043b9b365406264b142b1b241b4215321325042a7a486a2635263a65384b164b142b15321b49052603250a386b2615261b061506121606310)) = box27719_15_gram106_run0 := by decide +kernel

private theorem box27719_15_gram106_run : box27719_15_gram105_left.bind (run row27719Orientation.signs 29 0x431043b9b365406264b142b1b241b4215321325042a7a486a2635263a65384b164b142b15321b49052603250a386b2615261b061506121606310) = box27719_15_gram106_run0 :=
  box27719_15_gram106_run0_eq

def box27719_15_gram106 : Tree 12 := .close 29 0x431043b9b365406264b142b1b241b4215321325042a7a486a2635263a65384b164b142b15321b49052603250a386b2615261b061506121606310
private theorem box27719_15_gram106_checked : box27719_15_gram106.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram106_run (by decide +kernel)

private def box27719_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram105_right.bind (run row27719Orientation.signs 32 0x42a7a48684b164b1b49084a6a472406242a7a486a27484a6a472a274a47242a7a486a26384b164b143b142b1b4903250a386b365b2615261b061506121606310))).map Grid.toRows)
private def box27719_15_gram107_run0 : Option (Grid 12) := box27719_15_gram107_run0Rows.map Grid.ofRows
private theorem box27719_15_gram107_run0_eq : (box27719_15_gram105_right.bind (run row27719Orientation.signs 32 0x42a7a48684b164b1b49084a6a472406242a7a486a27484a6a472a274a47242a7a486a26384b164b143b142b1b4903250a386b365b2615261b061506121606310)) = box27719_15_gram107_run0 := by decide +kernel

private theorem box27719_15_gram107_run : box27719_15_gram105_right.bind (run row27719Orientation.signs 32 0x42a7a48684b164b1b49084a6a472406242a7a486a27484a6a472a274a47242a7a486a26384b164b143b142b1b4903250a386b365b2615261b061506121606310) = box27719_15_gram107_run0 :=
  box27719_15_gram107_run0_eq

private def box27719_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram107_run0 0 0 1 6 (132722931492699) false).map Grid.toRows)
private def box27719_15_gram107_left : Option (Grid 12) := box27719_15_gram107_leftRows.map Grid.ofRows
private theorem box27719_15_gram107_left_eq : splitChild? row27719Orientation.signs box27719_15_gram107_run0 0 0 1 6 (132722931492699) false = box27719_15_gram107_left := by decide +kernel

private def box27719_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram107_run0 0 0 1 6 (132722931492699) true).map Grid.toRows)
private def box27719_15_gram107_right : Option (Grid 12) := box27719_15_gram107_rightRows.map Grid.ofRows
private theorem box27719_15_gram107_right_eq : splitChild? row27719Orientation.signs box27719_15_gram107_run0 0 0 1 6 (132722931492699) true = box27719_15_gram107_right := by decide +kernel

private def box27719_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram107_left.bind (run row27719Orientation.signs 11 0x431043b9b365406264b142b15361b261b42121606310))).map Grid.toRows)
private def box27719_15_gram108_run0 : Option (Grid 12) := box27719_15_gram108_run0Rows.map Grid.ofRows
private theorem box27719_15_gram108_run0_eq : (box27719_15_gram107_left.bind (run row27719Orientation.signs 11 0x431043b9b365406264b142b15361b261b42121606310)) = box27719_15_gram108_run0 := by decide +kernel

private theorem box27719_15_gram108_run : box27719_15_gram107_left.bind (run row27719Orientation.signs 11 0x431043b9b365406264b142b15361b261b42121606310) = box27719_15_gram108_run0 :=
  box27719_15_gram108_run0_eq

def box27719_15_gram108 : Tree 12 := .close 11 0x431043b9b365406264b142b15361b261b42121606310
private theorem box27719_15_gram108_checked : box27719_15_gram108.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram108_run (by decide +kernel)

private def box27719_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram107_right.bind (run row27719Orientation.signs 12 0x642042a7a486a263a653406286b164b15361326121606310))).map Grid.toRows)
private def box27719_15_gram109_run0 : Option (Grid 12) := box27719_15_gram109_run0Rows.map Grid.ofRows
private theorem box27719_15_gram109_run0_eq : (box27719_15_gram107_right.bind (run row27719Orientation.signs 12 0x642042a7a486a263a653406286b164b15361326121606310)) = box27719_15_gram109_run0 := by decide +kernel

private theorem box27719_15_gram109_run : box27719_15_gram107_right.bind (run row27719Orientation.signs 12 0x642042a7a486a263a653406286b164b15361326121606310) = box27719_15_gram109_run0 :=
  box27719_15_gram109_run0_eq

def box27719_15_gram109 : Tree 12 := .close 12 0x642042a7a486a263a653406286b164b15361326121606310
private theorem box27719_15_gram109_checked : box27719_15_gram109.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram109_run (by decide +kernel)

def box27719_15_gram107 : Tree 12 := .split 32 0x42a7a48684b164b1b49084a6a472406242a7a486a27484a6a472a274a47242a7a486a26384b164b143b142b1b4903250a386b365b2615261b061506121606310 1 6 (132722931492699) box27719_15_gram108 box27719_15_gram109
private theorem box27719_15_gram107_checked : box27719_15_gram107.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram107_run box27719_15_gram107_left_eq box27719_15_gram107_right_eq box27719_15_gram108_checked box27719_15_gram109_checked

def box27719_15_gram105 : Tree 12 := .split 6 0x84b986b1b490b1656481b061 0 6 (175982141581469) box27719_15_gram106 box27719_15_gram107
private theorem box27719_15_gram105_checked : box27719_15_gram105.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram105_run box27719_15_gram105_left_eq box27719_15_gram105_right_eq box27719_15_gram106_checked box27719_15_gram107_checked

private def box27719_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram104_right.bind (run row27719Orientation.signs 11 0x526386b154b1645154903250b165b065526150616310))).map Grid.toRows)
private def box27719_15_gram110_run0 : Option (Grid 12) := box27719_15_gram110_run0Rows.map Grid.ofRows
private theorem box27719_15_gram110_run0_eq : (box27719_15_gram104_right.bind (run row27719Orientation.signs 11 0x526386b154b1645154903250b165b065526150616310)) = box27719_15_gram110_run0 := by decide +kernel

private theorem box27719_15_gram110_run : box27719_15_gram104_right.bind (run row27719Orientation.signs 11 0x526386b154b1645154903250b165b065526150616310) = box27719_15_gram110_run0 :=
  box27719_15_gram110_run0_eq

private def box27719_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram110_run0 0 0 0 6 (175982141581469) false).map Grid.toRows)
private def box27719_15_gram110_left : Option (Grid 12) := box27719_15_gram110_leftRows.map Grid.ofRows
private theorem box27719_15_gram110_left_eq : splitChild? row27719Orientation.signs box27719_15_gram110_run0 0 0 0 6 (175982141581469) false = box27719_15_gram110_left := by decide +kernel

private def box27719_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram110_run0 0 0 0 6 (175982141581469) true).map Grid.toRows)
private def box27719_15_gram110_right : Option (Grid 12) := box27719_15_gram110_rightRows.map Grid.ofRows
private theorem box27719_15_gram110_right_eq : splitChild? row27719Orientation.signs box27719_15_gram110_run0 0 0 0 6 (175982141581469) true = box27719_15_gram110_right := by decide +kernel

private def box27719_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram110_left.bind (run row27719Orientation.signs 22 0x654154215460642042a7a463a263526364b14031b4904350321043b9a386b36540b1b0615061532121606310))).map Grid.toRows)
private def box27719_15_gram111_run0 : Option (Grid 12) := box27719_15_gram111_run0Rows.map Grid.ofRows
private theorem box27719_15_gram111_run0_eq : (box27719_15_gram110_left.bind (run row27719Orientation.signs 22 0x654154215460642042a7a463a263526364b14031b4904350321043b9a386b36540b1b0615061532121606310)) = box27719_15_gram111_run0 := by decide +kernel

private theorem box27719_15_gram111_run : box27719_15_gram110_left.bind (run row27719Orientation.signs 22 0x654154215460642042a7a463a263526364b14031b4904350321043b9a386b36540b1b0615061532121606310) = box27719_15_gram111_run0 :=
  box27719_15_gram111_run0_eq

def box27719_15_gram111 : Tree 12 := .close 22 0x654154215460642042a7a463a263526364b14031b4904350321043b9a386b36540b1b0615061532121606310
private theorem box27719_15_gram111_checked : box27719_15_gram111.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram110_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram111_run (by decide +kernel)

private def box27719_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram110_right.bind (run row27719Orientation.signs 32 0x645154215460642042a7a463406264b142314031b49043b942a7b365a463a263905364b143b1532143b9b36552635321b4903250a3865263b0615061532121606310))).map Grid.toRows)
private def box27719_15_gram112_run0 : Option (Grid 12) := box27719_15_gram112_run0Rows.map Grid.ofRows
private theorem box27719_15_gram112_run0_eq : (box27719_15_gram110_right.bind (run row27719Orientation.signs 32 0x645154215460642042a7a463406264b142314031b49043b942a7b365a463a263905364b143b1532143b9b36552635321b4903250a3865263b0615061532121606310)) = box27719_15_gram112_run0 := by decide +kernel

private def box27719_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram112_run0.bind (run row27719Orientation.signs 1 0x6451))).map Grid.toRows)
private def box27719_15_gram112_run32 : Option (Grid 12) := box27719_15_gram112_run32Rows.map Grid.ofRows
private theorem box27719_15_gram112_run32_eq : (box27719_15_gram112_run0.bind (run row27719Orientation.signs 1 0x6451)) = box27719_15_gram112_run32 := by decide +kernel

private theorem box27719_15_gram112_run : box27719_15_gram110_right.bind (run row27719Orientation.signs 33 0x645154215460642042a7a463406264b142314031b49043b942a7b365a463a263905364b143b1532143b9b36552635321b4903250a3865263b0615061532121606310) = box27719_15_gram112_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x645154215460642042a7a463406264b142314031b49043b942a7b365a463a263905364b143b1532143b9b36552635321b4903250a3865263b0615061532121606310 box27719_15_gram112_run0_eq (box27719_15_gram112_run32_eq)

def box27719_15_gram112 : Tree 12 := .close 33 0x645154215460642042a7a463406264b142314031b49043b942a7b365a463a263905364b143b1532143b9b36552635321b4903250a3865263b0615061532121606310
private theorem box27719_15_gram112_checked : box27719_15_gram112.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram110_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram112_run (by decide +kernel)

def box27719_15_gram110 : Tree 12 := .split 11 0x526386b154b1645154903250b165b065526150616310 0 6 (175982141581469) box27719_15_gram111 box27719_15_gram112
private theorem box27719_15_gram110_checked : box27719_15_gram110.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram104_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram110_run box27719_15_gram110_left_eq box27719_15_gram110_right_eq box27719_15_gram111_checked box27719_15_gram112_checked

def box27719_15_gram104 : Tree 12 := .split 11 0x64b9965396a38493a98343b1a386b365b06521606310 1 6 (143719492372233) box27719_15_gram105 box27719_15_gram110
private theorem box27719_15_gram104_checked : box27719_15_gram104.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram104_run box27719_15_gram104_left_eq box27719_15_gram104_right_eq box27719_15_gram105_checked box27719_15_gram110_checked

private def box27719_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram103_right.bind (run row27719Orientation.signs 5 0x64b9b065965350616310))).map Grid.toRows)
private def box27719_15_gram113_run0 : Option (Grid 12) := box27719_15_gram113_run0Rows.map Grid.ofRows
private theorem box27719_15_gram113_run0_eq : (box27719_15_gram103_right.bind (run row27719Orientation.signs 5 0x64b9b065965350616310)) = box27719_15_gram113_run0 := by decide +kernel

private theorem box27719_15_gram113_run : box27719_15_gram103_right.bind (run row27719Orientation.signs 5 0x64b9b065965350616310) = box27719_15_gram113_run0 :=
  box27719_15_gram113_run0_eq

private def box27719_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram113_run0 0 0 1 6 (143719492372233) false).map Grid.toRows)
private def box27719_15_gram113_left : Option (Grid 12) := box27719_15_gram113_leftRows.map Grid.ofRows
private theorem box27719_15_gram113_left_eq : splitChild? row27719Orientation.signs box27719_15_gram113_run0 0 0 1 6 (143719492372233) false = box27719_15_gram113_left := by decide +kernel

private def box27719_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram113_run0 0 0 1 6 (143719492372233) true).map Grid.toRows)
private def box27719_15_gram113_right : Option (Grid 12) := box27719_15_gram113_rightRows.map Grid.ofRows
private theorem box27719_15_gram113_right_eq : splitChild? row27719Orientation.signs box27719_15_gram113_run0 0 0 1 6 (143719492372233) true = box27719_15_gram113_right := by decide +kernel

private def box27719_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram113_left.bind (run row27719Orientation.signs 6 0x84b9b490b41086b1b061b165))).map Grid.toRows)
private def box27719_15_gram114_run0 : Option (Grid 12) := box27719_15_gram114_run0Rows.map Grid.ofRows
private theorem box27719_15_gram114_run0_eq : (box27719_15_gram113_left.bind (run row27719Orientation.signs 6 0x84b9b490b41086b1b061b165)) = box27719_15_gram114_run0 := by decide +kernel

private theorem box27719_15_gram114_run : box27719_15_gram113_left.bind (run row27719Orientation.signs 6 0x84b9b490b41086b1b061b165) = box27719_15_gram114_run0 :=
  box27719_15_gram114_run0_eq

private def box27719_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram114_run0 0 0 0 6 (198459952293449) false).map Grid.toRows)
private def box27719_15_gram114_left : Option (Grid 12) := box27719_15_gram114_leftRows.map Grid.ofRows
private theorem box27719_15_gram114_left_eq : splitChild? row27719Orientation.signs box27719_15_gram114_run0 0 0 0 6 (198459952293449) false = box27719_15_gram114_left := by decide +kernel

private def box27719_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram114_run0 0 0 0 6 (198459952293449) true).map Grid.toRows)
private def box27719_15_gram114_right : Option (Grid 12) := box27719_15_gram114_rightRows.map Grid.ofRows
private theorem box27719_15_gram114_right_eq : splitChild? row27719Orientation.signs box27719_15_gram114_run0 0 0 0 6 (198459952293449) true = box27719_15_gram114_right := by decide +kernel

private def box27719_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram114_left.bind (run row27719Orientation.signs 7 0x84b143b1b490a386b365b0616310))).map Grid.toRows)
private def box27719_15_gram115_run0 : Option (Grid 12) := box27719_15_gram115_run0Rows.map Grid.ofRows
private theorem box27719_15_gram115_run0_eq : (box27719_15_gram114_left.bind (run row27719Orientation.signs 7 0x84b143b1b490a386b365b0616310)) = box27719_15_gram115_run0 := by decide +kernel

private theorem box27719_15_gram115_run : box27719_15_gram114_left.bind (run row27719Orientation.signs 7 0x84b143b1b490a386b365b0616310) = box27719_15_gram115_run0 :=
  box27719_15_gram115_run0_eq

private def box27719_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram115_run0 0 0 1 6 (132722931492699) false).map Grid.toRows)
private def box27719_15_gram115_left : Option (Grid 12) := box27719_15_gram115_leftRows.map Grid.ofRows
private theorem box27719_15_gram115_left_eq : splitChild? row27719Orientation.signs box27719_15_gram115_run0 0 0 1 6 (132722931492699) false = box27719_15_gram115_left := by decide +kernel

private def box27719_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram115_run0 0 0 1 6 (132722931492699) true).map Grid.toRows)
private def box27719_15_gram115_right : Option (Grid 12) := box27719_15_gram115_rightRows.map Grid.ofRows
private theorem box27719_15_gram115_right_eq : splitChild? row27719Orientation.signs box27719_15_gram115_run0 0 0 1 6 (132722931492699) true = box27719_15_gram115_right := by decide +kernel

private def box27719_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram115_left.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b2616431b4905310b16581633261b061506121606310))).map Grid.toRows)
private def box27719_15_gram116_run0 : Option (Grid 12) := box27719_15_gram116_run0Rows.map Grid.ofRows
private theorem box27719_15_gram116_run0_eq : (box27719_15_gram115_left.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b2616431b4905310b16581633261b061506121606310)) = box27719_15_gram116_run0 := by decide +kernel

private theorem box27719_15_gram116_run : box27719_15_gram115_left.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b2616431b4905310b16581633261b061506121606310) = box27719_15_gram116_run0 :=
  box27719_15_gram116_run0_eq

def box27719_15_gram116 : Tree 12 := .close 19 0x42a7a486a263a65386b184b164b142b1b2616431b4905310b16581633261b061506121606310
private theorem box27719_15_gram116_checked : box27719_15_gram116.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram116_run (by decide +kernel)

private def box27719_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram115_right.bind (run row27719Orientation.signs 32 0x32a5a274a4635263a653a47264b142b1b261b241b421b490325043b942a7a486a386b365b165a263a653905386b164b142b15361b26152613261b0615061643121606310))).map Grid.toRows)
private def box27719_15_gram117_run0 : Option (Grid 12) := box27719_15_gram117_run0Rows.map Grid.ofRows
private theorem box27719_15_gram117_run0_eq : (box27719_15_gram115_right.bind (run row27719Orientation.signs 32 0x32a5a274a4635263a653a47264b142b1b261b241b421b490325043b942a7a486a386b365b165a263a653905386b164b142b15361b26152613261b0615061643121606310)) = box27719_15_gram117_run0 := by decide +kernel

private def box27719_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram117_run0.bind (run row27719Orientation.signs 2 0x32a5a274))).map Grid.toRows)
private def box27719_15_gram117_run32 : Option (Grid 12) := box27719_15_gram117_run32Rows.map Grid.ofRows
private theorem box27719_15_gram117_run32_eq : (box27719_15_gram117_run0.bind (run row27719Orientation.signs 2 0x32a5a274)) = box27719_15_gram117_run32 := by decide +kernel

private theorem box27719_15_gram117_run : box27719_15_gram115_right.bind (run row27719Orientation.signs 34 0x32a5a274a4635263a653a47264b142b1b261b241b421b490325043b942a7a486a386b365b165a263a653905386b164b142b15361b26152613261b0615061643121606310) = box27719_15_gram117_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x32a5a274a4635263a653a47264b142b1b261b241b421b490325043b942a7a486a386b365b165a263a653905386b164b142b15361b26152613261b0615061643121606310 box27719_15_gram117_run0_eq (box27719_15_gram117_run32_eq)

def box27719_15_gram117 : Tree 12 := .close 34 0x32a5a274a4635263a653a47264b142b1b261b241b421b490325043b942a7a486a386b365b165a263a653905386b164b142b15361b26152613261b0615061643121606310
private theorem box27719_15_gram117_checked : box27719_15_gram117.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram117_run (by decide +kernel)

def box27719_15_gram115 : Tree 12 := .split 7 0x84b143b1b490a386b365b0616310 1 6 (132722931492699) box27719_15_gram116 box27719_15_gram117
private theorem box27719_15_gram115_checked : box27719_15_gram115.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram115_run box27719_15_gram115_left_eq box27719_15_gram115_right_eq box27719_15_gram116_checked box27719_15_gram117_checked

private def box27719_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram114_right.bind (run row27719Orientation.signs 5 0xa386816386b181636310))).map Grid.toRows)
private def box27719_15_gram118_run0 : Option (Grid 12) := box27719_15_gram118_run0Rows.map Grid.ofRows
private theorem box27719_15_gram118_run0_eq : (box27719_15_gram114_right.bind (run row27719Orientation.signs 5 0xa386816386b181636310)) = box27719_15_gram118_run0 := by decide +kernel

private theorem box27719_15_gram118_run : box27719_15_gram114_right.bind (run row27719Orientation.signs 5 0xa386816386b181636310) = box27719_15_gram118_run0 :=
  box27719_15_gram118_run0_eq

private def box27719_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram118_run0 0 0 1 6 (132722931492699) false).map Grid.toRows)
private def box27719_15_gram118_left : Option (Grid 12) := box27719_15_gram118_leftRows.map Grid.ofRows
private theorem box27719_15_gram118_left_eq : splitChild? row27719Orientation.signs box27719_15_gram118_run0 0 0 1 6 (132722931492699) false = box27719_15_gram118_left := by decide +kernel

private def box27719_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram118_run0 0 0 1 6 (132722931492699) true).map Grid.toRows)
private def box27719_15_gram118_right : Option (Grid 12) := box27719_15_gram118_rightRows.map Grid.ofRows
private theorem box27719_15_gram118_right_eq : splitChild? row27719Orientation.signs box27719_15_gram118_run0 0 0 1 6 (132722931492699) true = box27719_15_gram118_right := by decide +kernel

private def box27719_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram118_left.bind (run row27719Orientation.signs 24 0xb42042a7a486a263a65384b164b140b1b261b0616431b49053103210a386b165816386b143b1b361b061506121606310))).map Grid.toRows)
private def box27719_15_gram119_run0 : Option (Grid 12) := box27719_15_gram119_run0Rows.map Grid.ofRows
private theorem box27719_15_gram119_run0_eq : (box27719_15_gram118_left.bind (run row27719Orientation.signs 24 0xb42042a7a486a263a65384b164b140b1b261b0616431b49053103210a386b165816386b143b1b361b061506121606310)) = box27719_15_gram119_run0 := by decide +kernel

private theorem box27719_15_gram119_run : box27719_15_gram118_left.bind (run row27719Orientation.signs 24 0xb42042a7a486a263a65384b164b140b1b261b0616431b49053103210a386b165816386b143b1b361b061506121606310) = box27719_15_gram119_run0 :=
  box27719_15_gram119_run0_eq

def box27719_15_gram119 : Tree 12 := .close 24 0xb42042a7a486a263a65384b164b140b1b261b0616431b49053103210a386b165816386b143b1b361b061506121606310
private theorem box27719_15_gram119_checked : box27719_15_gram119.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram119_run (by decide +kernel)

private def box27719_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram118_right.bind (run row27719Orientation.signs 28 0x642042a7a486a263a65386b184b164b142b140b1b261b0616431b4903250a386b1658163a65386b143b1b36153615261b061506121606310))).map Grid.toRows)
private def box27719_15_gram120_run0 : Option (Grid 12) := box27719_15_gram120_run0Rows.map Grid.ofRows
private theorem box27719_15_gram120_run0_eq : (box27719_15_gram118_right.bind (run row27719Orientation.signs 28 0x642042a7a486a263a65386b184b164b142b140b1b261b0616431b4903250a386b1658163a65386b143b1b36153615261b061506121606310)) = box27719_15_gram120_run0 := by decide +kernel

private theorem box27719_15_gram120_run : box27719_15_gram118_right.bind (run row27719Orientation.signs 28 0x642042a7a486a263a65386b184b164b142b140b1b261b0616431b4903250a386b1658163a65386b143b1b36153615261b061506121606310) = box27719_15_gram120_run0 :=
  box27719_15_gram120_run0_eq

def box27719_15_gram120 : Tree 12 := .close 28 0x642042a7a486a263a65386b184b164b142b140b1b261b0616431b4903250a386b1658163a65386b143b1b36153615261b061506121606310
private theorem box27719_15_gram120_checked : box27719_15_gram120.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram120_run (by decide +kernel)

def box27719_15_gram118 : Tree 12 := .split 5 0xa386816386b181636310 1 6 (132722931492699) box27719_15_gram119 box27719_15_gram120
private theorem box27719_15_gram118_checked : box27719_15_gram118.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram118_run box27719_15_gram118_left_eq box27719_15_gram118_right_eq box27719_15_gram119_checked box27719_15_gram120_checked

def box27719_15_gram114 : Tree 12 := .split 6 0x84b9b490b41086b1b061b165 0 6 (198459952293449) box27719_15_gram115 box27719_15_gram118
private theorem box27719_15_gram114_checked : box27719_15_gram114.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram113_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram114_run box27719_15_gram114_left_eq box27719_15_gram114_right_eq box27719_15_gram115_checked box27719_15_gram118_checked

private def box27719_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram113_right.bind (run row27719Orientation.signs 6 0x84b954b1b490b410b165b061))).map Grid.toRows)
private def box27719_15_gram121_run0 : Option (Grid 12) := box27719_15_gram121_run0Rows.map Grid.ofRows
private theorem box27719_15_gram121_run0_eq : (box27719_15_gram113_right.bind (run row27719Orientation.signs 6 0x84b954b1b490b410b165b061)) = box27719_15_gram121_run0 := by decide +kernel

private theorem box27719_15_gram121_run : box27719_15_gram113_right.bind (run row27719Orientation.signs 6 0x84b954b1b490b410b165b061) = box27719_15_gram121_run0 :=
  box27719_15_gram121_run0_eq

private def box27719_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram121_run0 0 0 0 6 (198459952293449) false).map Grid.toRows)
private def box27719_15_gram121_left : Option (Grid 12) := box27719_15_gram121_leftRows.map Grid.ofRows
private theorem box27719_15_gram121_left_eq : splitChild? row27719Orientation.signs box27719_15_gram121_run0 0 0 0 6 (198459952293449) false = box27719_15_gram121_left := by decide +kernel

private def box27719_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram121_run0 0 0 0 6 (198459952293449) true).map Grid.toRows)
private def box27719_15_gram121_right : Option (Grid 12) := box27719_15_gram121_rightRows.map Grid.ofRows
private theorem box27719_15_gram121_right_eq : splitChild? row27719Orientation.signs box27719_15_gram121_run0 0 0 0 6 (198459952293449) true = box27719_15_gram121_right := by decide +kernel

private def box27719_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram121_left.bind (run row27719Orientation.signs 5 0x43503250526150612160))).map Grid.toRows)
private def box27719_15_gram122_run0 : Option (Grid 12) := box27719_15_gram122_run0Rows.map Grid.ofRows
private theorem box27719_15_gram122_run0_eq : (box27719_15_gram121_left.bind (run row27719Orientation.signs 5 0x43503250526150612160)) = box27719_15_gram122_run0 := by decide +kernel

private theorem box27719_15_gram122_run : box27719_15_gram121_left.bind (run row27719Orientation.signs 5 0x43503250526150612160) = box27719_15_gram122_run0 :=
  box27719_15_gram122_run0_eq

private def box27719_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram122_run0 0 0 1 6 (154716053251767) false).map Grid.toRows)
private def box27719_15_gram122_left : Option (Grid 12) := box27719_15_gram122_leftRows.map Grid.ofRows
private theorem box27719_15_gram122_left_eq : splitChild? row27719Orientation.signs box27719_15_gram122_run0 0 0 1 6 (154716053251767) false = box27719_15_gram122_left := by decide +kernel

private def box27719_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram122_run0 0 0 1 6 (154716053251767) true).map Grid.toRows)
private def box27719_15_gram122_right : Option (Grid 12) := box27719_15_gram122_rightRows.map Grid.ofRows
private theorem box27719_15_gram122_right_eq : splitChild? row27719Orientation.signs box27719_15_gram122_run0 0 0 1 6 (154716053251767) true = box27719_15_gram122_right := by decide +kernel

private def box27719_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram122_left.bind (run row27719Orientation.signs 21 0x42a7a486a263a65386b184b164b142b1b26164315321b4903250a386b16552635361b061506121606310))).map Grid.toRows)
private def box27719_15_gram123_run0 : Option (Grid 12) := box27719_15_gram123_run0Rows.map Grid.ofRows
private theorem box27719_15_gram123_run0_eq : (box27719_15_gram122_left.bind (run row27719Orientation.signs 21 0x42a7a486a263a65386b184b164b142b1b26164315321b4903250a386b16552635361b061506121606310)) = box27719_15_gram123_run0 := by decide +kernel

private theorem box27719_15_gram123_run : box27719_15_gram122_left.bind (run row27719Orientation.signs 21 0x42a7a486a263a65386b184b164b142b1b26164315321b4903250a386b16552635361b061506121606310) = box27719_15_gram123_run0 :=
  box27719_15_gram123_run0_eq

def box27719_15_gram123 : Tree 12 := .close 21 0x42a7a486a263a65386b184b164b142b1b26164315321b4903250a386b16552635361b061506121606310
private theorem box27719_15_gram123_checked : box27719_15_gram123.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram122_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram123_run (by decide +kernel)

private def box27719_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram122_right.bind (run row27719Orientation.signs 24 0x42a7a486a263a65386b184b164b142315321b4904350325043b9a386b365b165526390535361b0615061643121606310))).map Grid.toRows)
private def box27719_15_gram124_run0 : Option (Grid 12) := box27719_15_gram124_run0Rows.map Grid.ofRows
private theorem box27719_15_gram124_run0_eq : (box27719_15_gram122_right.bind (run row27719Orientation.signs 24 0x42a7a486a263a65386b184b164b142315321b4904350325043b9a386b365b165526390535361b0615061643121606310)) = box27719_15_gram124_run0 := by decide +kernel

private theorem box27719_15_gram124_run : box27719_15_gram122_right.bind (run row27719Orientation.signs 24 0x42a7a486a263a65386b184b164b142315321b4904350325043b9a386b365b165526390535361b0615061643121606310) = box27719_15_gram124_run0 :=
  box27719_15_gram124_run0_eq

def box27719_15_gram124 : Tree 12 := .close 24 0x42a7a486a263a65386b184b164b142315321b4904350325043b9a386b365b165526390535361b0615061643121606310
private theorem box27719_15_gram124_checked : box27719_15_gram124.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram124_run (by decide +kernel)

def box27719_15_gram122 : Tree 12 := .split 5 0x43503250526150612160 1 6 (154716053251767) box27719_15_gram123 box27719_15_gram124
private theorem box27719_15_gram122_checked : box27719_15_gram122.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram122_run box27719_15_gram122_left_eq box27719_15_gram122_right_eq box27719_15_gram123_checked box27719_15_gram124_checked

private def box27719_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram121_right.bind (run row27719Orientation.signs 1 0x2160))).map Grid.toRows)
private def box27719_15_gram125_run0 : Option (Grid 12) := box27719_15_gram125_run0Rows.map Grid.ofRows
private theorem box27719_15_gram125_run0_eq : (box27719_15_gram121_right.bind (run row27719Orientation.signs 1 0x2160)) = box27719_15_gram125_run0 := by decide +kernel

private theorem box27719_15_gram125_run : box27719_15_gram121_right.bind (run row27719Orientation.signs 1 0x2160) = box27719_15_gram125_run0 :=
  box27719_15_gram125_run0_eq

private def box27719_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram125_run0 0 0 1 6 (154716053251767) false).map Grid.toRows)
private def box27719_15_gram125_left : Option (Grid 12) := box27719_15_gram125_leftRows.map Grid.ofRows
private theorem box27719_15_gram125_left_eq : splitChild? row27719Orientation.signs box27719_15_gram125_run0 0 0 1 6 (154716053251767) false = box27719_15_gram125_left := by decide +kernel

private def box27719_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram125_run0 0 0 1 6 (154716053251767) true).map Grid.toRows)
private def box27719_15_gram125_right : Option (Grid 12) := box27719_15_gram125_rightRows.map Grid.ofRows
private theorem box27719_15_gram125_right_eq : splitChild? row27719Orientation.signs box27719_15_gram125_run0 0 0 1 6 (154716053251767) true = box27719_15_gram125_right := by decide +kernel

private def box27719_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram125_left.bind (run row27719Orientation.signs 22 0x642042a7a486a263a65384b164b142b1b4903250a386b1658163905386b164815361b2615261b06150616310))).map Grid.toRows)
private def box27719_15_gram126_run0 : Option (Grid 12) := box27719_15_gram126_run0Rows.map Grid.ofRows
private theorem box27719_15_gram126_run0_eq : (box27719_15_gram125_left.bind (run row27719Orientation.signs 22 0x642042a7a486a263a65384b164b142b1b4903250a386b1658163905386b164815361b2615261b06150616310)) = box27719_15_gram126_run0 := by decide +kernel

private theorem box27719_15_gram126_run : box27719_15_gram125_left.bind (run row27719Orientation.signs 22 0x642042a7a486a263a65384b164b142b1b4903250a386b1658163905386b164815361b2615261b06150616310) = box27719_15_gram126_run0 :=
  box27719_15_gram126_run0_eq

def box27719_15_gram126 : Tree 12 := .close 22 0x642042a7a486a263a65384b164b142b1b4903250a386b1658163905386b164815361b2615261b06150616310
private theorem box27719_15_gram126_checked : box27719_15_gram126.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram126_run (by decide +kernel)

private def box27719_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram125_right.bind (run row27719Orientation.signs 24 0xb241b490b24042a7a486a26386b184b164b142b1b261b0616431b49043503250a386b165905353615261b06150616310))).map Grid.toRows)
private def box27719_15_gram127_run0 : Option (Grid 12) := box27719_15_gram127_run0Rows.map Grid.ofRows
private theorem box27719_15_gram127_run0_eq : (box27719_15_gram125_right.bind (run row27719Orientation.signs 24 0xb241b490b24042a7a486a26386b184b164b142b1b261b0616431b49043503250a386b165905353615261b06150616310)) = box27719_15_gram127_run0 := by decide +kernel

private theorem box27719_15_gram127_run : box27719_15_gram125_right.bind (run row27719Orientation.signs 24 0xb241b490b24042a7a486a26386b184b164b142b1b261b0616431b49043503250a386b165905353615261b06150616310) = box27719_15_gram127_run0 :=
  box27719_15_gram127_run0_eq

def box27719_15_gram127 : Tree 12 := .close 24 0xb241b490b24042a7a486a26386b184b164b142b1b261b0616431b49043503250a386b165905353615261b06150616310
private theorem box27719_15_gram127_checked : box27719_15_gram127.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram127_run (by decide +kernel)

def box27719_15_gram125 : Tree 12 := .split 1 0x2160 1 6 (154716053251767) box27719_15_gram126 box27719_15_gram127
private theorem box27719_15_gram125_checked : box27719_15_gram125.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram125_run box27719_15_gram125_left_eq box27719_15_gram125_right_eq box27719_15_gram126_checked box27719_15_gram127_checked

def box27719_15_gram121 : Tree 12 := .split 6 0x84b954b1b490b410b165b061 0 6 (198459952293449) box27719_15_gram122 box27719_15_gram125
private theorem box27719_15_gram121_checked : box27719_15_gram121.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram113_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram121_run box27719_15_gram121_left_eq box27719_15_gram121_right_eq box27719_15_gram122_checked box27719_15_gram125_checked

def box27719_15_gram113 : Tree 12 := .split 5 0x64b9b065965350616310 1 6 (143719492372233) box27719_15_gram114 box27719_15_gram121
private theorem box27719_15_gram113_checked : box27719_15_gram113.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram113_run box27719_15_gram113_left_eq box27719_15_gram113_right_eq box27719_15_gram114_checked box27719_15_gram121_checked

def box27719_15_gram103 : Tree 12 := .split 2 0x84b1b165 0 6 (187221046937459) box27719_15_gram104 box27719_15_gram113
theorem box27719_15_gram103_checked : box27719_15_gram103.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram103_run box27719_15_gram103_left_eq box27719_15_gram103_right_eq box27719_15_gram104_checked box27719_15_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
