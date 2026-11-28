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
private theorem box27719_15_gram81_run : box27719_15_gram80_left.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram80_left :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram80_left

private def box27719_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram80_left 0 0 1 6 (165712614131302) false).map Grid.toRows)
private def box27719_15_gram81_left : Option (Grid 12) := box27719_15_gram81_leftRows.map Grid.ofRows
private theorem box27719_15_gram81_left_eq : splitChild? row27719Orientation.signs box27719_15_gram80_left 0 0 1 6 (165712614131302) false = box27719_15_gram81_left := by decide +kernel

private def box27719_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram80_left 0 0 1 6 (165712614131302) true).map Grid.toRows)
private def box27719_15_gram81_right : Option (Grid 12) := box27719_15_gram81_rightRows.map Grid.ofRows
private theorem box27719_15_gram81_right_eq : splitChild? row27719Orientation.signs box27719_15_gram80_left 0 0 1 6 (165712614131302) true = box27719_15_gram81_right := by decide +kernel

private def box27719_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram81_left.bind (run row27719Orientation.signs 8 0x84b984b154b1b490b410b165b0655061))).map Grid.toRows)
private def box27719_15_gram82_run0 : Option (Grid 12) := box27719_15_gram82_run0Rows.map Grid.ofRows
private theorem box27719_15_gram82_run0_eq : (box27719_15_gram81_left.bind (run row27719Orientation.signs 8 0x84b984b154b1b490b410b165b0655061)) = box27719_15_gram82_run0 := by decide +kernel

private theorem box27719_15_gram82_run : box27719_15_gram81_left.bind (run row27719Orientation.signs 8 0x84b984b154b1b490b410b165b0655061) = box27719_15_gram82_run0 :=
  box27719_15_gram82_run0_eq

private def box27719_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram82_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27719_15_gram82_left : Option (Grid 12) := box27719_15_gram82_leftRows.map Grid.ofRows
private theorem box27719_15_gram82_left_eq : splitChild? row27719Orientation.signs box27719_15_gram82_run0 0 0 0 6 (142265425513499) false = box27719_15_gram82_left := by decide +kernel

private def box27719_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram82_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27719_15_gram82_right : Option (Grid 12) := box27719_15_gram82_rightRows.map Grid.ofRows
private theorem box27719_15_gram82_right_eq : splitChild? row27719Orientation.signs box27719_15_gram82_run0 0 0 0 6 (142265425513499) true = box27719_15_gram82_right := by decide +kernel

private def box27719_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram82_left.bind (run row27719Orientation.signs 7 0x435021303210a386506121606310))).map Grid.toRows)
private def box27719_15_gram83_run0 : Option (Grid 12) := box27719_15_gram83_run0Rows.map Grid.ofRows
private theorem box27719_15_gram83_run0_eq : (box27719_15_gram82_left.bind (run row27719Orientation.signs 7 0x435021303210a386506121606310)) = box27719_15_gram83_run0 := by decide +kernel

private theorem box27719_15_gram83_run : box27719_15_gram82_left.bind (run row27719Orientation.signs 7 0x435021303210a386506121606310) = box27719_15_gram83_run0 :=
  box27719_15_gram83_run0_eq

private def box27719_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram83_run0 0 0 1 6 (143719492372233) false).map Grid.toRows)
private def box27719_15_gram83_left : Option (Grid 12) := box27719_15_gram83_leftRows.map Grid.ofRows
private theorem box27719_15_gram83_left_eq : splitChild? row27719Orientation.signs box27719_15_gram83_run0 0 0 1 6 (143719492372233) false = box27719_15_gram83_left := by decide +kernel

private def box27719_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram83_run0 0 0 1 6 (143719492372233) true).map Grid.toRows)
private def box27719_15_gram83_right : Option (Grid 12) := box27719_15_gram83_rightRows.map Grid.ofRows
private theorem box27719_15_gram83_right_eq : splitChild? row27719Orientation.signs box27719_15_gram83_run0 0 0 1 6 (143719492372233) true = box27719_15_gram83_right := by decide +kernel

private def box27719_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram83_left.bind (run row27719Orientation.signs 32 0xb461642042a7a463a2633250642063b943b9a3b842a7a463a26364b150414031b490b31063b943b9a3b896a3b083b310a983b083b32132504310a3b8b3a8ba6554b140b1ba61b261b0618061b3215321b165a1655263a6536481b26152615061645121606310))).map Grid.toRows)
private def box27719_15_gram84_run0 : Option (Grid 12) := box27719_15_gram84_run0Rows.map Grid.ofRows
private theorem box27719_15_gram84_run0_eq : (box27719_15_gram83_left.bind (run row27719Orientation.signs 32 0xb461642042a7a463a2633250642063b943b9a3b842a7a463a26364b150414031b490b31063b943b9a3b896a3b083b310a983b083b32132504310a3b8b3a8ba6554b140b1ba61b261b0618061b3215321b165a1655263a6536481b26152615061645121606310)) = box27719_15_gram84_run0 := by decide +kernel

private def box27719_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram84_run0.bind (run row27719Orientation.signs 19 0xb461642042a7a463a2633250642063b943b9a3b842a7a463a26364b150414031b490b31063b9))).map Grid.toRows)
private def box27719_15_gram84_run32 : Option (Grid 12) := box27719_15_gram84_run32Rows.map Grid.ofRows
private theorem box27719_15_gram84_run32_eq : (box27719_15_gram84_run0.bind (run row27719Orientation.signs 19 0xb461642042a7a463a2633250642063b943b9a3b842a7a463a26364b150414031b490b31063b9)) = box27719_15_gram84_run32 := by decide +kernel

private theorem box27719_15_gram84_run : box27719_15_gram83_left.bind (run row27719Orientation.signs 51 0xb461642042a7a463a2633250642063b943b9a3b842a7a463a26364b150414031b490b31063b943b9a3b896a3b083b310a983b083b32132504310a3b8b3a8ba6554b140b1ba61b261b0618061b3215321b165a1655263a6536481b26152615061645121606310) = box27719_15_gram84_run32 :=
  run_from_eq row27719Orientation.signs 32 19 0xb461642042a7a463a2633250642063b943b9a3b842a7a463a26364b150414031b490b31063b943b9a3b896a3b083b310a983b083b32132504310a3b8b3a8ba6554b140b1ba61b261b0618061b3215321b165a1655263a6536481b26152615061645121606310 box27719_15_gram84_run0_eq (box27719_15_gram84_run32_eq)

def box27719_15_gram84 : Tree 12 := .close 51 0xb461642042a7a463a2633250642063b943b9a3b842a7a463a26364b150414031b490b31063b943b9a3b896a3b083b310a983b083b32132504310a3b8b3a8ba6554b140b1ba61b261b0618061b3215321b165a1655263a6536481b26152615061645121606310
private theorem box27719_15_gram84_checked : box27719_15_gram84.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram84_run (by decide +kernel)

private def box27719_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram83_right.bind (run row27719Orientation.signs 32 0x604264514251403154605240642043b942a7b365a463a263a4724062645153414231546032506420a3b8b3a842a7a463a26352635341504164205410b3104310321042a7a386ba65a463a263a65386b164b154b140b1b061ba51b041b490213064103210a386b165a165a163a65340b1b0615061645121606310))).map Grid.toRows)
private def box27719_15_gram85_run0 : Option (Grid 12) := box27719_15_gram85_run0Rows.map Grid.ofRows
private theorem box27719_15_gram85_run0_eq : (box27719_15_gram83_right.bind (run row27719Orientation.signs 32 0x604264514251403154605240642043b942a7b365a463a263a4724062645153414231546032506420a3b8b3a842a7a463a26352635341504164205410b3104310321042a7a386ba65a463a263a65386b164b154b140b1b061ba51b041b490213064103210a386b165a165a163a65340b1b0615061645121606310)) = box27719_15_gram85_run0 := by decide +kernel

private def box27719_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram85_run0.bind (run row27719Orientation.signs 29 0x604264514251403154605240642043b942a7b365a463a263a4724062645153414231546032506420a3b8b3a842a7a463a2635263534150416420))).map Grid.toRows)
private def box27719_15_gram85_run32 : Option (Grid 12) := box27719_15_gram85_run32Rows.map Grid.ofRows
private theorem box27719_15_gram85_run32_eq : (box27719_15_gram85_run0.bind (run row27719Orientation.signs 29 0x604264514251403154605240642043b942a7b365a463a263a4724062645153414231546032506420a3b8b3a842a7a463a2635263534150416420)) = box27719_15_gram85_run32 := by decide +kernel

private theorem box27719_15_gram85_run : box27719_15_gram83_right.bind (run row27719Orientation.signs 61 0x604264514251403154605240642043b942a7b365a463a263a4724062645153414231546032506420a3b8b3a842a7a463a26352635341504164205410b3104310321042a7a386ba65a463a263a65386b164b154b140b1b061ba51b041b490213064103210a386b165a165a163a65340b1b0615061645121606310) = box27719_15_gram85_run32 :=
  run_from_eq row27719Orientation.signs 32 29 0x604264514251403154605240642043b942a7b365a463a263a4724062645153414231546032506420a3b8b3a842a7a463a26352635341504164205410b3104310321042a7a386ba65a463a263a65386b164b154b140b1b061ba51b041b490213064103210a386b165a165a163a65340b1b0615061645121606310 box27719_15_gram85_run0_eq (box27719_15_gram85_run32_eq)

def box27719_15_gram85 : Tree 12 := .close 61 0x604264514251403154605240642043b942a7b365a463a263a4724062645153414231546032506420a3b8b3a842a7a463a26352635341504164205410b3104310321042a7a386ba65a463a263a65386b164b154b140b1b061ba51b041b490213064103210a386b165a165a163a65340b1b0615061645121606310
private theorem box27719_15_gram85_checked : box27719_15_gram85.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram85_run (by decide +kernel)

def box27719_15_gram83 : Tree 12 := .split 7 0x435021303210a386506121606310 1 6 (143719492372233) box27719_15_gram84 box27719_15_gram85
private theorem box27719_15_gram83_checked : box27719_15_gram83.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram83_run box27719_15_gram83_left_eq box27719_15_gram83_right_eq box27719_15_gram84_checked box27719_15_gram85_checked

private theorem box27719_15_gram86_run : box27719_15_gram82_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram82_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram82_right

private def box27719_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram82_right 0 0 1 6 (143719492372233) false).map Grid.toRows)
private def box27719_15_gram86_left : Option (Grid 12) := box27719_15_gram86_leftRows.map Grid.ofRows
private theorem box27719_15_gram86_left_eq : splitChild? row27719Orientation.signs box27719_15_gram82_right 0 0 1 6 (143719492372233) false = box27719_15_gram86_left := by decide +kernel

private def box27719_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram82_right 0 0 1 6 (143719492372233) true).map Grid.toRows)
private def box27719_15_gram86_right : Option (Grid 12) := box27719_15_gram86_rightRows.map Grid.ofRows
private theorem box27719_15_gram86_right_eq : splitChild? row27719Orientation.signs box27719_15_gram82_right 0 0 1 6 (143719492372233) true = box27719_15_gram86_right := by decide +kernel

private def box27719_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram86_left.bind (run row27719Orientation.signs 25 0x406242a7a486a26384b164b1b49043503250a3865263a65386b154b1b0613250b16540b164815261b0615061645121606310))).map Grid.toRows)
private def box27719_15_gram87_run0 : Option (Grid 12) := box27719_15_gram87_run0Rows.map Grid.ofRows
private theorem box27719_15_gram87_run0_eq : (box27719_15_gram86_left.bind (run row27719Orientation.signs 25 0x406242a7a486a26384b164b1b49043503250a3865263a65386b154b1b0613250b16540b164815261b0615061645121606310)) = box27719_15_gram87_run0 := by decide +kernel

private theorem box27719_15_gram87_run : box27719_15_gram86_left.bind (run row27719Orientation.signs 25 0x406242a7a486a26384b164b1b49043503250a3865263a65386b154b1b0613250b16540b164815261b0615061645121606310) = box27719_15_gram87_run0 :=
  box27719_15_gram87_run0_eq

private def box27719_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram87_run0 0 0 0 6 (153504330869489) false).map Grid.toRows)
private def box27719_15_gram87_left : Option (Grid 12) := box27719_15_gram87_leftRows.map Grid.ofRows
private theorem box27719_15_gram87_left_eq : splitChild? row27719Orientation.signs box27719_15_gram87_run0 0 0 0 6 (153504330869489) false = box27719_15_gram87_left := by decide +kernel

private def box27719_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram87_run0 0 0 0 6 (153504330869489) true).map Grid.toRows)
private def box27719_15_gram87_right : Option (Grid 12) := box27719_15_gram87_rightRows.map Grid.ofRows
private theorem box27719_15_gram87_right_eq : splitChild? row27719Orientation.signs box27719_15_gram87_run0 0 0 0 6 (153504330869489) true = box27719_15_gram87_right := by decide +kernel

private def box27719_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram87_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b14231b4904310321043b9a386b365b0615321526021606310))).map Grid.toRows)
private def box27719_15_gram88_run0 : Option (Grid 12) := box27719_15_gram88_run0Rows.map Grid.ofRows
private theorem box27719_15_gram88_run0_eq : (box27719_15_gram87_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b14231b4904310321043b9a386b365b0615321526021606310)) = box27719_15_gram88_run0 := by decide +kernel

private theorem box27719_15_gram88_run : box27719_15_gram87_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b14231b4904310321043b9a386b365b0615321526021606310) = box27719_15_gram88_run0 :=
  box27719_15_gram88_run0_eq

def box27719_15_gram88 : Tree 12 := .close 16 0x42a7a463a26364b14231b4904310321043b9a386b365b0615321526021606310
private theorem box27719_15_gram88_checked : box27719_15_gram88.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram88_run (by decide +kernel)

private def box27719_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram87_right.bind (run row27719Orientation.signs 23 0x604264b1b461423140316420321043b942a7a486b365a263a653406284b164b142315321b4905260216063104310))).map Grid.toRows)
private def box27719_15_gram89_run0 : Option (Grid 12) := box27719_15_gram89_run0Rows.map Grid.ofRows
private theorem box27719_15_gram89_run0_eq : (box27719_15_gram87_right.bind (run row27719Orientation.signs 23 0x604264b1b461423140316420321043b942a7a486b365a263a653406284b164b142315321b4905260216063104310)) = box27719_15_gram89_run0 := by decide +kernel

private theorem box27719_15_gram89_run : box27719_15_gram87_right.bind (run row27719Orientation.signs 23 0x604264b1b461423140316420321043b942a7a486b365a263a653406284b164b142315321b4905260216063104310) = box27719_15_gram89_run0 :=
  box27719_15_gram89_run0_eq

def box27719_15_gram89 : Tree 12 := .close 23 0x604264b1b461423140316420321043b942a7a486b365a263a653406284b164b142315321b4905260216063104310
private theorem box27719_15_gram89_checked : box27719_15_gram89.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram89_run (by decide +kernel)

def box27719_15_gram87 : Tree 12 := .split 25 0x406242a7a486a26384b164b1b49043503250a3865263a65386b154b1b0613250b16540b164815261b0615061645121606310 0 6 (153504330869489) box27719_15_gram88 box27719_15_gram89
private theorem box27719_15_gram87_checked : box27719_15_gram87.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram87_run box27719_15_gram87_left_eq box27719_15_gram87_right_eq box27719_15_gram88_checked box27719_15_gram89_checked

private def box27719_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram86_right.bind (run row27719Orientation.signs 30 0x42a7a263526332505263a48684b164b1504142315321b4903250a386526386b154b140b1b0616451b0415321435032505410b1655261506121606310))).map Grid.toRows)
private def box27719_15_gram90_run0 : Option (Grid 12) := box27719_15_gram90_run0Rows.map Grid.ofRows
private theorem box27719_15_gram90_run0_eq : (box27719_15_gram86_right.bind (run row27719Orientation.signs 30 0x42a7a263526332505263a48684b164b1504142315321b4903250a386526386b154b140b1b0616451b0415321435032505410b1655261506121606310)) = box27719_15_gram90_run0 := by decide +kernel

private theorem box27719_15_gram90_run : box27719_15_gram86_right.bind (run row27719Orientation.signs 30 0x42a7a263526332505263a48684b164b1504142315321b4903250a386526386b154b140b1b0616451b0415321435032505410b1655261506121606310) = box27719_15_gram90_run0 :=
  box27719_15_gram90_run0_eq

private def box27719_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram90_run0 0 0 0 6 (153504330869489) false).map Grid.toRows)
private def box27719_15_gram90_left : Option (Grid 12) := box27719_15_gram90_leftRows.map Grid.ofRows
private theorem box27719_15_gram90_left_eq : splitChild? row27719Orientation.signs box27719_15_gram90_run0 0 0 0 6 (153504330869489) false = box27719_15_gram90_left := by decide +kernel

private def box27719_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram90_run0 0 0 0 6 (153504330869489) true).map Grid.toRows)
private def box27719_15_gram90_right : Option (Grid 12) := box27719_15_gram90_rightRows.map Grid.ofRows
private theorem box27719_15_gram90_right_eq : splitChild? row27719Orientation.signs box27719_15_gram90_run0 0 0 0 6 (153504330869489) true = box27719_15_gram90_right := by decide +kernel

private def box27719_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram90_left.bind (run row27719Orientation.signs 26 0x21a6a165a674a274a463a4727642423164204310321043b942a7a386b365a463a263a163a65340b1b06153212160325064206310))).map Grid.toRows)
private def box27719_15_gram91_run0 : Option (Grid 12) := box27719_15_gram91_run0Rows.map Grid.ofRows
private theorem box27719_15_gram91_run0_eq : (box27719_15_gram90_left.bind (run row27719Orientation.signs 26 0x21a6a165a674a274a463a4727642423164204310321043b942a7a386b365a463a263a163a65340b1b06153212160325064206310)) = box27719_15_gram91_run0 := by decide +kernel

private theorem box27719_15_gram91_run : box27719_15_gram90_left.bind (run row27719Orientation.signs 26 0x21a6a165a674a274a463a4727642423164204310321043b942a7a386b365a463a263a163a65340b1b06153212160325064206310) = box27719_15_gram91_run0 :=
  box27719_15_gram91_run0_eq

def box27719_15_gram91 : Tree 12 := .close 26 0x21a6a165a674a274a463a4727642423164204310321043b942a7a386b365a463a263a163a65340b1b06153212160325064206310
private theorem box27719_15_gram91_checked : box27719_15_gram91.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram91_run (by decide +kernel)

private def box27719_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram90_right.bind (run row27719Orientation.signs 22 0xa76464a3a463a4727642423164204310321043b942a7a486a386b365a263a653406253215260216032506310))).map Grid.toRows)
private def box27719_15_gram92_run0 : Option (Grid 12) := box27719_15_gram92_run0Rows.map Grid.ofRows
private theorem box27719_15_gram92_run0_eq : (box27719_15_gram90_right.bind (run row27719Orientation.signs 22 0xa76464a3a463a4727642423164204310321043b942a7a486a386b365a263a653406253215260216032506310)) = box27719_15_gram92_run0 := by decide +kernel

private theorem box27719_15_gram92_run : box27719_15_gram90_right.bind (run row27719Orientation.signs 22 0xa76464a3a463a4727642423164204310321043b942a7a486a386b365a263a653406253215260216032506310) = box27719_15_gram92_run0 :=
  box27719_15_gram92_run0_eq

def box27719_15_gram92 : Tree 12 := .close 22 0xa76464a3a463a4727642423164204310321043b942a7a486a386b365a263a653406253215260216032506310
private theorem box27719_15_gram92_checked : box27719_15_gram92.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram92_run (by decide +kernel)

def box27719_15_gram90 : Tree 12 := .split 30 0x42a7a263526332505263a48684b164b1504142315321b4903250a386526386b154b140b1b0616451b0415321435032505410b1655261506121606310 0 6 (153504330869489) box27719_15_gram91 box27719_15_gram92
private theorem box27719_15_gram90_checked : box27719_15_gram90.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram90_run box27719_15_gram90_left_eq box27719_15_gram90_right_eq box27719_15_gram91_checked box27719_15_gram92_checked

def box27719_15_gram86 : Tree 12 := .split 0 0x0 1 6 (143719492372233) box27719_15_gram87 box27719_15_gram90
private theorem box27719_15_gram86_checked : box27719_15_gram86.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram86_run box27719_15_gram86_left_eq box27719_15_gram86_right_eq box27719_15_gram87_checked box27719_15_gram90_checked

def box27719_15_gram82 : Tree 12 := .split 8 0x84b984b154b1b490b410b165b0655061 0 6 (142265425513499) box27719_15_gram83 box27719_15_gram86
private theorem box27719_15_gram82_checked : box27719_15_gram82.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram82_run box27719_15_gram82_left_eq box27719_15_gram82_right_eq box27719_15_gram83_checked box27719_15_gram86_checked

private def box27719_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram81_right.bind (run row27719Orientation.signs 6 0x21303210213054b132102160))).map Grid.toRows)
private def box27719_15_gram93_run0 : Option (Grid 12) := box27719_15_gram93_run0Rows.map Grid.ofRows
private theorem box27719_15_gram93_run0_eq : (box27719_15_gram81_right.bind (run row27719Orientation.signs 6 0x21303210213054b132102160)) = box27719_15_gram93_run0 := by decide +kernel

private theorem box27719_15_gram93_run : box27719_15_gram81_right.bind (run row27719Orientation.signs 6 0x21303210213054b132102160) = box27719_15_gram93_run0 :=
  box27719_15_gram93_run0_eq

private def box27719_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram93_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27719_15_gram93_left : Option (Grid 12) := box27719_15_gram93_leftRows.map Grid.ofRows
private theorem box27719_15_gram93_left_eq : splitChild? row27719Orientation.signs box27719_15_gram93_run0 0 0 0 6 (142265425513499) false = box27719_15_gram93_left := by decide +kernel

private def box27719_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram93_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27719_15_gram93_right : Option (Grid 12) := box27719_15_gram93_rightRows.map Grid.ofRows
private theorem box27719_15_gram93_right_eq : splitChild? row27719Orientation.signs box27719_15_gram93_run0 0 0 0 6 (142265425513499) true = box27719_15_gram93_right := by decide +kernel

private def box27719_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram93_left.bind (run row27719Orientation.signs 32 0x40212140213042a7a463a263a47264b140b142314031642063206120321043b942a7a386b365b165b065a463a26350615321b49021306320612064104310321064b9a386965340b1532196504350213063203210b165b0655263506121606310))).map Grid.toRows)
private def box27719_15_gram94_run0 : Option (Grid 12) := box27719_15_gram94_run0Rows.map Grid.ofRows
private theorem box27719_15_gram94_run0_eq : (box27719_15_gram93_left.bind (run row27719Orientation.signs 32 0x40212140213042a7a463a263a47264b140b142314031642063206120321043b942a7a386b365b165b065a463a26350615321b49021306320612064104310321064b9a386965340b1532196504350213063203210b165b0655263506121606310)) = box27719_15_gram94_run0 := by decide +kernel

private def box27719_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram94_run0.bind (run row27719Orientation.signs 16 0x40212140213042a7a463a263a47264b140b142314031642063206120321043b9))).map Grid.toRows)
private def box27719_15_gram94_run32 : Option (Grid 12) := box27719_15_gram94_run32Rows.map Grid.ofRows
private theorem box27719_15_gram94_run32_eq : (box27719_15_gram94_run0.bind (run row27719Orientation.signs 16 0x40212140213042a7a463a263a47264b140b142314031642063206120321043b9)) = box27719_15_gram94_run32 := by decide +kernel

private theorem box27719_15_gram94_run : box27719_15_gram93_left.bind (run row27719Orientation.signs 48 0x40212140213042a7a463a263a47264b140b142314031642063206120321043b942a7a386b365b165b065a463a26350615321b49021306320612064104310321064b9a386965340b1532196504350213063203210b165b0655263506121606310) = box27719_15_gram94_run32 :=
  run_from_eq row27719Orientation.signs 32 16 0x40212140213042a7a463a263a47264b140b142314031642063206120321043b942a7a386b365b165b065a463a26350615321b49021306320612064104310321064b9a386965340b1532196504350213063203210b165b0655263506121606310 box27719_15_gram94_run0_eq (box27719_15_gram94_run32_eq)

def box27719_15_gram94 : Tree 12 := .close 48 0x40212140213042a7a463a263a47264b140b142314031642063206120321043b942a7a386b365b165b065a463a26350615321b49021306320612064104310321064b9a386965340b1532196504350213063203210b165b0655263506121606310
private theorem box27719_15_gram94_checked : box27719_15_gram94.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram94_run (by decide +kernel)

private theorem box27719_15_gram95_run : box27719_15_gram93_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram93_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram93_right

private def box27719_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram93_right 0 0 1 6 (187705735890370) false).map Grid.toRows)
private def box27719_15_gram95_left : Option (Grid 12) := box27719_15_gram95_leftRows.map Grid.ofRows
private theorem box27719_15_gram95_left_eq : splitChild? row27719Orientation.signs box27719_15_gram93_right 0 0 1 6 (187705735890370) false = box27719_15_gram95_left := by decide +kernel

private def box27719_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram93_right 0 0 1 6 (187705735890370) true).map Grid.toRows)
private def box27719_15_gram95_right : Option (Grid 12) := box27719_15_gram95_rightRows.map Grid.ofRows
private theorem box27719_15_gram95_right_eq : splitChild? row27719Orientation.signs box27719_15_gram93_right 0 0 1 6 (187705735890370) true = box27719_15_gram95_right := by decide +kernel

private def box27719_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram95_left.bind (run row27719Orientation.signs 24 0x52633250526364b153415041b490325054104310526354b140b1b0616451435032505410a386b165b065526350616310))).map Grid.toRows)
private def box27719_15_gram96_run0 : Option (Grid 12) := box27719_15_gram96_run0Rows.map Grid.ofRows
private theorem box27719_15_gram96_run0_eq : (box27719_15_gram95_left.bind (run row27719Orientation.signs 24 0x52633250526364b153415041b490325054104310526354b140b1b0616451435032505410a386b165b065526350616310)) = box27719_15_gram96_run0 := by decide +kernel

private theorem box27719_15_gram96_run : box27719_15_gram95_left.bind (run row27719Orientation.signs 24 0x52633250526364b153415041b490325054104310526354b140b1b0616451435032505410a386b165b065526350616310) = box27719_15_gram96_run0 :=
  box27719_15_gram96_run0_eq

private def box27719_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram96_run0 0 0 0 6 (153504330869489) false).map Grid.toRows)
private def box27719_15_gram96_left : Option (Grid 12) := box27719_15_gram96_leftRows.map Grid.ofRows
private theorem box27719_15_gram96_left_eq : splitChild? row27719Orientation.signs box27719_15_gram96_run0 0 0 0 6 (153504330869489) false = box27719_15_gram96_left := by decide +kernel

private def box27719_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram96_run0 0 0 0 6 (153504330869489) true).map Grid.toRows)
private def box27719_15_gram96_right : Option (Grid 12) := box27719_15_gram96_rightRows.map Grid.ofRows
private theorem box27719_15_gram96_right_eq : splitChild? row27719Orientation.signs box27719_15_gram96_run0 0 0 0 6 (153504330869489) true = box27719_15_gram96_right := by decide +kernel

private def box27719_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram96_left.bind (run row27719Orientation.signs 21 0x642042a7a463a263a47240626451546042603250642042a7a386a463a26340b1b0615061325064106310))).map Grid.toRows)
private def box27719_15_gram97_run0 : Option (Grid 12) := box27719_15_gram97_run0Rows.map Grid.ofRows
private theorem box27719_15_gram97_run0_eq : (box27719_15_gram96_left.bind (run row27719Orientation.signs 21 0x642042a7a463a263a47240626451546042603250642042a7a386a463a26340b1b0615061325064106310)) = box27719_15_gram97_run0 := by decide +kernel

private theorem box27719_15_gram97_run : box27719_15_gram96_left.bind (run row27719Orientation.signs 21 0x642042a7a463a263a47240626451546042603250642042a7a386a463a26340b1b0615061325064106310) = box27719_15_gram97_run0 :=
  box27719_15_gram97_run0_eq

def box27719_15_gram97 : Tree 12 := .close 21 0x642042a7a463a263a47240626451546042603250642042a7a386a463a26340b1b0615061325064106310
private theorem box27719_15_gram97_checked : box27719_15_gram97.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram97_run (by decide +kernel)

private def box27719_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram96_right.bind (run row27719Orientation.signs 20 0x6042645154604260642042a7a463a2633250642042a7a386a463a263526353212160325064106310))).map Grid.toRows)
private def box27719_15_gram98_run0 : Option (Grid 12) := box27719_15_gram98_run0Rows.map Grid.ofRows
private theorem box27719_15_gram98_run0_eq : (box27719_15_gram96_right.bind (run row27719Orientation.signs 20 0x6042645154604260642042a7a463a2633250642042a7a386a463a263526353212160325064106310)) = box27719_15_gram98_run0 := by decide +kernel

private theorem box27719_15_gram98_run : box27719_15_gram96_right.bind (run row27719Orientation.signs 20 0x6042645154604260642042a7a463a2633250642042a7a386a463a263526353212160325064106310) = box27719_15_gram98_run0 :=
  box27719_15_gram98_run0_eq

def box27719_15_gram98 : Tree 12 := .close 20 0x6042645154604260642042a7a463a2633250642042a7a386a463a263526353212160325064106310
private theorem box27719_15_gram98_checked : box27719_15_gram98.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram98_run (by decide +kernel)

def box27719_15_gram96 : Tree 12 := .split 24 0x52633250526364b153415041b490325054104310526354b140b1b0616451435032505410a386b165b065526350616310 0 6 (153504330869489) box27719_15_gram97 box27719_15_gram98
private theorem box27719_15_gram96_checked : box27719_15_gram96.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram96_run box27719_15_gram96_left_eq box27719_15_gram96_right_eq box27719_15_gram97_checked box27719_15_gram98_checked

private def box27719_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram95_right.bind (run row27719Orientation.signs 32 0x84a6a38654b140b1b490325021306320b0655263325064515341526354b15041b49032504310526354b140b1b04153214350213054103210b165b0655263506121606310))).map Grid.toRows)
private def box27719_15_gram99_run0 : Option (Grid 12) := box27719_15_gram99_run0Rows.map Grid.ofRows
private theorem box27719_15_gram99_run0_eq : (box27719_15_gram95_right.bind (run row27719Orientation.signs 32 0x84a6a38654b140b1b490325021306320b0655263325064515341526354b15041b49032504310526354b140b1b04153214350213054103210b165b0655263506121606310)) = box27719_15_gram99_run0 := by decide +kernel

private def box27719_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram99_run0.bind (run row27719Orientation.signs 2 0x84a6a386))).map Grid.toRows)
private def box27719_15_gram99_run32 : Option (Grid 12) := box27719_15_gram99_run32Rows.map Grid.ofRows
private theorem box27719_15_gram99_run32_eq : (box27719_15_gram99_run0.bind (run row27719Orientation.signs 2 0x84a6a386)) = box27719_15_gram99_run32 := by decide +kernel

private theorem box27719_15_gram99_run : box27719_15_gram95_right.bind (run row27719Orientation.signs 34 0x84a6a38654b140b1b490325021306320b0655263325064515341526354b15041b49032504310526354b140b1b04153214350213054103210b165b0655263506121606310) = box27719_15_gram99_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x84a6a38654b140b1b490325021306320b0655263325064515341526354b15041b49032504310526354b140b1b04153214350213054103210b165b0655263506121606310 box27719_15_gram99_run0_eq (box27719_15_gram99_run32_eq)

private def box27719_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram99_run32 0 0 0 6 (153504330869489) false).map Grid.toRows)
private def box27719_15_gram99_left : Option (Grid 12) := box27719_15_gram99_leftRows.map Grid.ofRows
private theorem box27719_15_gram99_left_eq : splitChild? row27719Orientation.signs box27719_15_gram99_run32 0 0 0 6 (153504330869489) false = box27719_15_gram99_left := by decide +kernel

private def box27719_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram99_run32 0 0 0 6 (153504330869489) true).map Grid.toRows)
private def box27719_15_gram99_right : Option (Grid 12) := box27719_15_gram99_rightRows.map Grid.ofRows
private theorem box27719_15_gram99_right_eq : splitChild? row27719Orientation.signs box27719_15_gram99_run32 0 0 0 6 (153504330869489) true = box27719_15_gram99_right := by decide +kernel

private def box27719_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram99_left.bind (run row27719Orientation.signs 20 0x402121402130321042a7a4868463a26340b1b0616451423154602160213063206120641063104310))).map Grid.toRows)
private def box27719_15_gram100_run0 : Option (Grid 12) := box27719_15_gram100_run0Rows.map Grid.ofRows
private theorem box27719_15_gram100_run0_eq : (box27719_15_gram99_left.bind (run row27719Orientation.signs 20 0x402121402130321042a7a4868463a26340b1b0616451423154602160213063206120641063104310)) = box27719_15_gram100_run0 := by decide +kernel

private theorem box27719_15_gram100_run : box27719_15_gram99_left.bind (run row27719Orientation.signs 20 0x402121402130321042a7a4868463a26340b1b0616451423154602160213063206120641063104310) = box27719_15_gram100_run0 :=
  box27719_15_gram100_run0_eq

def box27719_15_gram100 : Tree 12 := .close 20 0x402121402130321042a7a4868463a26340b1b0616451423154602160213063206120641063104310
private theorem box27719_15_gram100_checked : box27719_15_gram100.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram100_run (by decide +kernel)

private def box27719_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram99_right.bind (run row27719Orientation.signs 32 0x50425041403154212130321043b942a7b365a463a263526343525432645153412130642063206120321043b942a7a386b365a463a2635432532121306320321043b942a7a386b365a463a263526364515341423121606320641063104310))).map Grid.toRows)
private def box27719_15_gram101_run0 : Option (Grid 12) := box27719_15_gram101_run0Rows.map Grid.ofRows
private theorem box27719_15_gram101_run0_eq : (box27719_15_gram99_right.bind (run row27719Orientation.signs 32 0x50425041403154212130321043b942a7b365a463a263526343525432645153412130642063206120321043b942a7a386b365a463a2635432532121306320321043b942a7a386b365a463a263526364515341423121606320641063104310)) = box27719_15_gram101_run0 := by decide +kernel

private def box27719_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram101_run0.bind (run row27719Orientation.signs 15 0x50425041403154212130321043b942a7b365a463a2635263435254326451))).map Grid.toRows)
private def box27719_15_gram101_run32 : Option (Grid 12) := box27719_15_gram101_run32Rows.map Grid.ofRows
private theorem box27719_15_gram101_run32_eq : (box27719_15_gram101_run0.bind (run row27719Orientation.signs 15 0x50425041403154212130321043b942a7b365a463a2635263435254326451)) = box27719_15_gram101_run32 := by decide +kernel

private theorem box27719_15_gram101_run : box27719_15_gram99_right.bind (run row27719Orientation.signs 47 0x50425041403154212130321043b942a7b365a463a263526343525432645153412130642063206120321043b942a7a386b365a463a2635432532121306320321043b942a7a386b365a463a263526364515341423121606320641063104310) = box27719_15_gram101_run32 :=
  run_from_eq row27719Orientation.signs 32 15 0x50425041403154212130321043b942a7b365a463a263526343525432645153412130642063206120321043b942a7a386b365a463a2635432532121306320321043b942a7a386b365a463a263526364515341423121606320641063104310 box27719_15_gram101_run0_eq (box27719_15_gram101_run32_eq)

def box27719_15_gram101 : Tree 12 := .close 47 0x50425041403154212130321043b942a7b365a463a263526343525432645153412130642063206120321043b942a7a386b365a463a2635432532121306320321043b942a7a386b365a463a263526364515341423121606320641063104310
private theorem box27719_15_gram101_checked : box27719_15_gram101.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram101_run (by decide +kernel)

def box27719_15_gram99 : Tree 12 := .split 34 0x84a6a38654b140b1b490325021306320b0655263325064515341526354b15041b49032504310526354b140b1b04153214350213054103210b165b0655263506121606310 0 6 (153504330869489) box27719_15_gram100 box27719_15_gram101
private theorem box27719_15_gram99_checked : box27719_15_gram99.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram99_run box27719_15_gram99_left_eq box27719_15_gram99_right_eq box27719_15_gram100_checked box27719_15_gram101_checked

def box27719_15_gram95 : Tree 12 := .split 0 0x0 1 6 (187705735890370) box27719_15_gram96 box27719_15_gram99
private theorem box27719_15_gram95_checked : box27719_15_gram95.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram95_run box27719_15_gram95_left_eq box27719_15_gram95_right_eq box27719_15_gram96_checked box27719_15_gram99_checked

def box27719_15_gram93 : Tree 12 := .split 6 0x21303210213054b132102160 0 6 (142265425513499) box27719_15_gram94 box27719_15_gram95
private theorem box27719_15_gram93_checked : box27719_15_gram93.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram93_run box27719_15_gram93_left_eq box27719_15_gram93_right_eq box27719_15_gram94_checked box27719_15_gram95_checked

def box27719_15_gram81 : Tree 12 := .split 0 0x0 1 6 (165712614131302) box27719_15_gram82 box27719_15_gram93
theorem box27719_15_gram81_checked : box27719_15_gram81.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram81_run box27719_15_gram81_left_eq box27719_15_gram81_right_eq box27719_15_gram82_checked box27719_15_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
