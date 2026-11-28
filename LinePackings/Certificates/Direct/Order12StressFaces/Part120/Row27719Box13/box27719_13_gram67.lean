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
private theorem box27719_13_gram67_run : box27719_13_gram66_left.bind (run row27719Orientation.signs 0 0x0) = box27719_13_gram66_left :=
  run_from_zero row27719Orientation.signs 0 box27719_13_gram66_left

private def box27719_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram66_left 0 0 1 6 (164640929912196) false).map Grid.toRows)
private def box27719_13_gram67_left : Option (Grid 12) := box27719_13_gram67_leftRows.map Grid.ofRows
private theorem box27719_13_gram67_left_eq : splitChild? row27719Orientation.signs box27719_13_gram66_left 0 0 1 6 (164640929912196) false = box27719_13_gram67_left := by decide +kernel

private def box27719_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram66_left 0 0 1 6 (164640929912196) true).map Grid.toRows)
private def box27719_13_gram67_right : Option (Grid 12) := box27719_13_gram67_rightRows.map Grid.ofRows
private theorem box27719_13_gram67_right_eq : splitChild? row27719Orientation.signs box27719_13_gram66_left 0 0 1 6 (164640929912196) true = box27719_13_gram67_right := by decide +kernel

private def box27719_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram67_left.bind (run row27719Orientation.signs 8 0x84b954b1b4905490b410b165b0655061))).map Grid.toRows)
private def box27719_13_gram68_run0 : Option (Grid 12) := box27719_13_gram68_run0Rows.map Grid.ofRows
private theorem box27719_13_gram68_run0_eq : (box27719_13_gram67_left.bind (run row27719Orientation.signs 8 0x84b954b1b4905490b410b165b0655061)) = box27719_13_gram68_run0 := by decide +kernel

private theorem box27719_13_gram68_run : box27719_13_gram67_left.bind (run row27719Orientation.signs 8 0x84b954b1b4905490b410b165b0655061) = box27719_13_gram68_run0 :=
  box27719_13_gram68_run0_eq

private def box27719_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram68_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27719_13_gram68_left : Option (Grid 12) := box27719_13_gram68_leftRows.map Grid.ofRows
private theorem box27719_13_gram68_left_eq : splitChild? row27719Orientation.signs box27719_13_gram68_run0 0 0 0 6 (140980850685605) false = box27719_13_gram68_left := by decide +kernel

private def box27719_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram68_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27719_13_gram68_right : Option (Grid 12) := box27719_13_gram68_rightRows.map Grid.ofRows
private theorem box27719_13_gram68_right_eq : splitChild? row27719Orientation.signs box27719_13_gram68_run0 0 0 0 6 (140980850685605) true = box27719_13_gram68_right := by decide +kernel

private def box27719_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram68_left.bind (run row27719Orientation.signs 21 0x3210213032102130321021303210a386a65364b16451b490549021303210a38640b1b061506121606310))).map Grid.toRows)
private def box27719_13_gram69_run0 : Option (Grid 12) := box27719_13_gram69_run0Rows.map Grid.ofRows
private theorem box27719_13_gram69_run0_eq : (box27719_13_gram68_left.bind (run row27719Orientation.signs 21 0x3210213032102130321021303210a386a65364b16451b490549021303210a38640b1b061506121606310)) = box27719_13_gram69_run0 := by decide +kernel

private theorem box27719_13_gram69_run : box27719_13_gram68_left.bind (run row27719Orientation.signs 21 0x3210213032102130321021303210a386a65364b16451b490549021303210a38640b1b061506121606310) = box27719_13_gram69_run0 :=
  box27719_13_gram69_run0_eq

private def box27719_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram69_run0 0 0 1 6 (142481401950508) false).map Grid.toRows)
private def box27719_13_gram69_left : Option (Grid 12) := box27719_13_gram69_leftRows.map Grid.ofRows
private theorem box27719_13_gram69_left_eq : splitChild? row27719Orientation.signs box27719_13_gram69_run0 0 0 1 6 (142481401950508) false = box27719_13_gram69_left := by decide +kernel

private def box27719_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram69_run0 0 0 1 6 (142481401950508) true).map Grid.toRows)
private def box27719_13_gram69_right : Option (Grid 12) := box27719_13_gram69_rightRows.map Grid.ofRows
private theorem box27719_13_gram69_right_eq : splitChild? row27719Orientation.signs box27719_13_gram69_run0 0 0 1 6 (142481401950508) true = box27719_13_gram69_right := by decide +kernel

private def box27719_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram69_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263a472406264b142b1b490642063b943b9a3b842a7b083a463a26364b18061b321b490325063b943b9a3b8b3a8ba6596a3a98342b140b1ba61b261b3215321b165a1655263a653b2615261b061506121606310))).map Grid.toRows)
private def box27719_13_gram70_run0 : Option (Grid 12) := box27719_13_gram70_run0Rows.map Grid.ofRows
private theorem box27719_13_gram70_run0_eq : (box27719_13_gram69_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263a472406264b142b1b490642063b943b9a3b842a7b083a463a26364b18061b321b490325063b943b9a3b8b3a8ba6596a3a98342b140b1ba61b261b3215321b165a1655263a653b2615261b061506121606310)) = box27719_13_gram70_run0 := by decide +kernel

private def box27719_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram70_run0.bind (run row27719Orientation.signs 13 0x642042a7a463a263a472406264b142b1b490642063b943b9a3b8))).map Grid.toRows)
private def box27719_13_gram70_run32 : Option (Grid 12) := box27719_13_gram70_run32Rows.map Grid.ofRows
private theorem box27719_13_gram70_run32_eq : (box27719_13_gram70_run0.bind (run row27719Orientation.signs 13 0x642042a7a463a263a472406264b142b1b490642063b943b9a3b8)) = box27719_13_gram70_run32 := by decide +kernel

private theorem box27719_13_gram70_run : box27719_13_gram69_left.bind (run row27719Orientation.signs 45 0x642042a7a463a263a472406264b142b1b490642063b943b9a3b842a7b083a463a26364b18061b321b490325063b943b9a3b8b3a8ba6596a3a98342b140b1ba61b261b3215321b165a1655263a653b2615261b061506121606310) = box27719_13_gram70_run32 :=
  run_from_eq row27719Orientation.signs 32 13 0x642042a7a463a263a472406264b142b1b490642063b943b9a3b842a7b083a463a26364b18061b321b490325063b943b9a3b8b3a8ba6596a3a98342b140b1ba61b261b3215321b165a1655263a653b2615261b061506121606310 box27719_13_gram70_run0_eq (box27719_13_gram70_run32_eq)

def box27719_13_gram70 : Tree 12 := .close 45 0x642042a7a463a263a472406264b142b1b490642063b943b9a3b842a7b083a463a26364b18061b321b490325063b943b9a3b8b3a8ba6596a3a98342b140b1ba61b261b3215321b165a1655263a653b2615261b061506121606310
private theorem box27719_13_gram70_checked : box27719_13_gram70.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram70_run (by decide +kernel)

private def box27719_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram69_right.bind (run row27719Orientation.signs 32 0x421040b842a784a6a486a47621b4b264b0648064a263a47240627642604284b1b461645142315460b240213064204310321042a7a386a463a26386b154b140b1b061b0415041b490426021306420321042a7a386b165a463a263a65340b14361b061216064106310))).map Grid.toRows)
private def box27719_13_gram71_run0 : Option (Grid 12) := box27719_13_gram71_run0Rows.map Grid.ofRows
private theorem box27719_13_gram71_run0_eq : (box27719_13_gram69_right.bind (run row27719Orientation.signs 32 0x421040b842a784a6a486a47621b4b264b0648064a263a47240627642604284b1b461645142315460b240213064204310321042a7a386a463a26386b154b140b1b061b0415041b490426021306420321042a7a386b165a463a263a65340b14361b061216064106310)) = box27719_13_gram71_run0 := by decide +kernel

private def box27719_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram71_run0.bind (run row27719Orientation.signs 20 0x421040b842a784a6a486a47621b4b264b0648064a263a47240627642604284b1b461645142315460))).map Grid.toRows)
private def box27719_13_gram71_run32 : Option (Grid 12) := box27719_13_gram71_run32Rows.map Grid.ofRows
private theorem box27719_13_gram71_run32_eq : (box27719_13_gram71_run0.bind (run row27719Orientation.signs 20 0x421040b842a784a6a486a47621b4b264b0648064a263a47240627642604284b1b461645142315460)) = box27719_13_gram71_run32 := by decide +kernel

private theorem box27719_13_gram71_run : box27719_13_gram69_right.bind (run row27719Orientation.signs 52 0x421040b842a784a6a486a47621b4b264b0648064a263a47240627642604284b1b461645142315460b240213064204310321042a7a386a463a26386b154b140b1b061b0415041b490426021306420321042a7a386b165a463a263a65340b14361b061216064106310) = box27719_13_gram71_run32 :=
  run_from_eq row27719Orientation.signs 32 20 0x421040b842a784a6a486a47621b4b264b0648064a263a47240627642604284b1b461645142315460b240213064204310321042a7a386a463a26386b154b140b1b061b0415041b490426021306420321042a7a386b165a463a263a65340b14361b061216064106310 box27719_13_gram71_run0_eq (box27719_13_gram71_run32_eq)

def box27719_13_gram71 : Tree 12 := .close 52 0x421040b842a784a6a486a47621b4b264b0648064a263a47240627642604284b1b461645142315460b240213064204310321042a7a386a463a26386b154b140b1b061b0415041b490426021306420321042a7a386b165a463a263a65340b14361b061216064106310
private theorem box27719_13_gram71_checked : box27719_13_gram71.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram71_run (by decide +kernel)

def box27719_13_gram69 : Tree 12 := .split 21 0x3210213032102130321021303210a386a65364b16451b490549021303210a38640b1b061506121606310 1 6 (142481401950508) box27719_13_gram70 box27719_13_gram71
private theorem box27719_13_gram69_checked : box27719_13_gram69.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram69_run box27719_13_gram69_left_eq box27719_13_gram69_right_eq box27719_13_gram70_checked box27719_13_gram71_checked

private theorem box27719_13_gram72_run : box27719_13_gram68_right.bind (run row27719Orientation.signs 0 0x0) = box27719_13_gram68_right :=
  run_from_zero row27719Orientation.signs 0 box27719_13_gram68_right

private def box27719_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram68_right 0 0 1 6 (142481401950508) false).map Grid.toRows)
private def box27719_13_gram72_left : Option (Grid 12) := box27719_13_gram72_leftRows.map Grid.ofRows
private theorem box27719_13_gram72_left_eq : splitChild? row27719Orientation.signs box27719_13_gram68_right 0 0 1 6 (142481401950508) false = box27719_13_gram72_left := by decide +kernel

private def box27719_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram68_right 0 0 1 6 (142481401950508) true).map Grid.toRows)
private def box27719_13_gram72_right : Option (Grid 12) := box27719_13_gram72_rightRows.map Grid.ofRows
private theorem box27719_13_gram72_right_eq : splitChild? row27719Orientation.signs box27719_13_gram68_right 0 0 1 6 (142481401950508) true = box27719_13_gram72_right := by decide +kernel

private def box27719_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram72_left.bind (run row27719Orientation.signs 32 0x6420641042a7a486a2634062604284b164b142b1b490325042a7a486a263526386b184b164b140b1b261b061b4903250a386b16552635261b0615061645121606310))).map Grid.toRows)
private def box27719_13_gram73_run0 : Option (Grid 12) := box27719_13_gram73_run0Rows.map Grid.ofRows
private theorem box27719_13_gram73_run0_eq : (box27719_13_gram72_left.bind (run row27719Orientation.signs 32 0x6420641042a7a486a2634062604284b164b142b1b490325042a7a486a263526386b184b164b140b1b261b061b4903250a386b16552635261b0615061645121606310)) = box27719_13_gram73_run0 := by decide +kernel

private def box27719_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram73_run0.bind (run row27719Orientation.signs 1 0x6420))).map Grid.toRows)
private def box27719_13_gram73_run32 : Option (Grid 12) := box27719_13_gram73_run32Rows.map Grid.ofRows
private theorem box27719_13_gram73_run32_eq : (box27719_13_gram73_run0.bind (run row27719Orientation.signs 1 0x6420)) = box27719_13_gram73_run32 := by decide +kernel

private theorem box27719_13_gram73_run : box27719_13_gram72_left.bind (run row27719Orientation.signs 33 0x6420641042a7a486a2634062604284b164b142b1b490325042a7a486a263526386b184b164b140b1b261b061b4903250a386b16552635261b0615061645121606310) = box27719_13_gram73_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x6420641042a7a486a2634062604284b164b142b1b490325042a7a486a263526386b184b164b140b1b261b061b4903250a386b16552635261b0615061645121606310 box27719_13_gram73_run0_eq (box27719_13_gram73_run32_eq)

def box27719_13_gram73 : Tree 12 := .close 33 0x6420641042a7a486a2634062604284b164b142b1b490325042a7a486a263526386b184b164b140b1b261b061b4903250a386b16552635261b0615061645121606310
private theorem box27719_13_gram73_checked : box27719_13_gram73.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram73_run (by decide +kernel)

private def box27719_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram72_right.bind (run row27719Orientation.signs 27 0x642042a7a463a263a472406242603250642042a7a486a26384b164b140b15321b4903250a386b16540b15261b0615061645121606310))).map Grid.toRows)
private def box27719_13_gram74_run0 : Option (Grid 12) := box27719_13_gram74_run0Rows.map Grid.ofRows
private theorem box27719_13_gram74_run0_eq : (box27719_13_gram72_right.bind (run row27719Orientation.signs 27 0x642042a7a463a263a472406242603250642042a7a486a26384b164b140b15321b4903250a386b16540b15261b0615061645121606310)) = box27719_13_gram74_run0 := by decide +kernel

private theorem box27719_13_gram74_run : box27719_13_gram72_right.bind (run row27719Orientation.signs 27 0x642042a7a463a263a472406242603250642042a7a486a26384b164b140b15321b4903250a386b16540b15261b0615061645121606310) = box27719_13_gram74_run0 :=
  box27719_13_gram74_run0_eq

def box27719_13_gram74 : Tree 12 := .close 27 0x642042a7a463a263a472406242603250642042a7a486a26384b164b140b15321b4903250a386b16540b15261b0615061645121606310
private theorem box27719_13_gram74_checked : box27719_13_gram74.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram74_run (by decide +kernel)

def box27719_13_gram72 : Tree 12 := .split 0 0x0 1 6 (142481401950508) box27719_13_gram73 box27719_13_gram74
private theorem box27719_13_gram72_checked : box27719_13_gram72.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram72_run box27719_13_gram72_left_eq box27719_13_gram72_right_eq box27719_13_gram73_checked box27719_13_gram74_checked

def box27719_13_gram68 : Tree 12 := .split 8 0x84b954b1b4905490b410b165b0655061 0 6 (140980850685605) box27719_13_gram69 box27719_13_gram72
private theorem box27719_13_gram68_checked : box27719_13_gram68.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram68_run box27719_13_gram68_left_eq box27719_13_gram68_right_eq box27719_13_gram69_checked box27719_13_gram72_checked

private def box27719_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram67_right.bind (run row27719Orientation.signs 8 0x2130321054b1b04121303210b1652160))).map Grid.toRows)
private def box27719_13_gram75_run0 : Option (Grid 12) := box27719_13_gram75_run0Rows.map Grid.ofRows
private theorem box27719_13_gram75_run0_eq : (box27719_13_gram67_right.bind (run row27719Orientation.signs 8 0x2130321054b1b04121303210b1652160)) = box27719_13_gram75_run0 := by decide +kernel

private theorem box27719_13_gram75_run : box27719_13_gram67_right.bind (run row27719Orientation.signs 8 0x2130321054b1b04121303210b1652160) = box27719_13_gram75_run0 :=
  box27719_13_gram75_run0_eq

private def box27719_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram75_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27719_13_gram75_left : Option (Grid 12) := box27719_13_gram75_leftRows.map Grid.ofRows
private theorem box27719_13_gram75_left_eq : splitChild? row27719Orientation.signs box27719_13_gram75_run0 0 0 0 6 (140980850685605) false = box27719_13_gram75_left := by decide +kernel

private def box27719_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram75_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27719_13_gram75_right : Option (Grid 12) := box27719_13_gram75_rightRows.map Grid.ofRows
private theorem box27719_13_gram75_right_eq : splitChild? row27719Orientation.signs box27719_13_gram75_run0 0 0 0 6 (140980850685605) true = box27719_13_gram75_right := by decide +kernel

private def box27719_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram75_left.bind (run row27719Orientation.signs 25 0x4321213042a7a463a263632064104310321064b943b9a386b365965340b153214350213063203210b0655263506121606310))).map Grid.toRows)
private def box27719_13_gram76_run0 : Option (Grid 12) := box27719_13_gram76_run0Rows.map Grid.ofRows
private theorem box27719_13_gram76_run0_eq : (box27719_13_gram75_left.bind (run row27719Orientation.signs 25 0x4321213042a7a463a263632064104310321064b943b9a386b365965340b153214350213063203210b0655263506121606310)) = box27719_13_gram76_run0 := by decide +kernel

private theorem box27719_13_gram76_run : box27719_13_gram75_left.bind (run row27719Orientation.signs 25 0x4321213042a7a463a263632064104310321064b943b9a386b365965340b153214350213063203210b0655263506121606310) = box27719_13_gram76_run0 :=
  box27719_13_gram76_run0_eq

def box27719_13_gram76 : Tree 12 := .close 25 0x4321213042a7a463a263632064104310321064b943b9a386b365965340b153214350213063203210b0655263506121606310
private theorem box27719_13_gram76_checked : box27719_13_gram76.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram76_run (by decide +kernel)

private def box27719_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram75_right.bind (run row27719Orientation.signs 5 0x21303210213032102160))).map Grid.toRows)
private def box27719_13_gram77_run0 : Option (Grid 12) := box27719_13_gram77_run0Rows.map Grid.ofRows
private theorem box27719_13_gram77_run0_eq : (box27719_13_gram75_right.bind (run row27719Orientation.signs 5 0x21303210213032102160)) = box27719_13_gram77_run0 := by decide +kernel

private theorem box27719_13_gram77_run : box27719_13_gram75_right.bind (run row27719Orientation.signs 5 0x21303210213032102160) = box27719_13_gram77_run0 :=
  box27719_13_gram77_run0_eq

private def box27719_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram77_run0 0 0 1 6 (186800457873884) false).map Grid.toRows)
private def box27719_13_gram77_left : Option (Grid 12) := box27719_13_gram77_leftRows.map Grid.ofRows
private theorem box27719_13_gram77_left_eq : splitChild? row27719Orientation.signs box27719_13_gram77_run0 0 0 1 6 (186800457873884) false = box27719_13_gram77_left := by decide +kernel

private def box27719_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram77_run0 0 0 1 6 (186800457873884) true).map Grid.toRows)
private def box27719_13_gram77_right : Option (Grid 12) := box27719_13_gram77_rightRows.map Grid.ofRows
private theorem box27719_13_gram77_right_eq : splitChild? row27719Orientation.signs box27719_13_gram77_run0 0 0 1 6 (186800457873884) true = box27719_13_gram77_right := by decide +kernel

private def box27719_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram77_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263a47240626451423154603250642042a7a46350416420431042a7a463a263526364b154b140b1b0616451b490435032505410a386b165b065526350616310))).map Grid.toRows)
private def box27719_13_gram78_run0 : Option (Grid 12) := box27719_13_gram78_run0Rows.map Grid.ofRows
private theorem box27719_13_gram78_run0_eq : (box27719_13_gram77_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263a47240626451423154603250642042a7a46350416420431042a7a463a263526364b154b140b1b0616451b490435032505410a386b165b065526350616310)) = box27719_13_gram78_run0 := by decide +kernel

private def box27719_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram78_run0.bind (run row27719Orientation.signs 3 0x642042a7a463))).map Grid.toRows)
private def box27719_13_gram78_run32 : Option (Grid 12) := box27719_13_gram78_run32Rows.map Grid.ofRows
private theorem box27719_13_gram78_run32_eq : (box27719_13_gram78_run0.bind (run row27719Orientation.signs 3 0x642042a7a463)) = box27719_13_gram78_run32 := by decide +kernel

private theorem box27719_13_gram78_run : box27719_13_gram77_left.bind (run row27719Orientation.signs 35 0x642042a7a463a263a47240626451423154603250642042a7a46350416420431042a7a463a263526364b154b140b1b0616451b490435032505410a386b165b065526350616310) = box27719_13_gram78_run32 :=
  run_from_eq row27719Orientation.signs 32 3 0x642042a7a463a263a47240626451423154603250642042a7a46350416420431042a7a463a263526364b154b140b1b0616451b490435032505410a386b165b065526350616310 box27719_13_gram78_run0_eq (box27719_13_gram78_run32_eq)

def box27719_13_gram78 : Tree 12 := .close 35 0x642042a7a463a263a47240626451423154603250642042a7a46350416420431042a7a463a263526364b154b140b1b0616451b490435032505410a386b165b065526350616310
private theorem box27719_13_gram78_checked : box27719_13_gram78.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram78_run (by decide +kernel)

private def box27719_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram77_right.bind (run row27719Orientation.signs 32 0x54212130542042a7a4635263a25343525042645153414031325064205420632043b942a7a386b365a463a26352636451534132506420632043b942a7a386b365a463a263526354b164515341b49032506320641043103210a386526354b140b1b0415321b49043502130632054103210b165b0655263506121606310))).map Grid.toRows)
private def box27719_13_gram79_run0 : Option (Grid 12) := box27719_13_gram79_run0Rows.map Grid.ofRows
private theorem box27719_13_gram79_run0_eq : (box27719_13_gram77_right.bind (run row27719Orientation.signs 32 0x54212130542042a7a4635263a25343525042645153414031325064205420632043b942a7a386b365a463a26352636451534132506420632043b942a7a386b365a463a263526354b164515341b49032506320641043103210a386526354b140b1b0415321b49043502130632054103210b165b0655263506121606310)) = box27719_13_gram79_run0 := by decide +kernel

private def box27719_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram79_run0.bind (run row27719Orientation.signs 30 0x54212130542042a7a4635263a25343525042645153414031325064205420632043b942a7a386b365a463a26352636451534132506420632043b942a7))).map Grid.toRows)
private def box27719_13_gram79_run32 : Option (Grid 12) := box27719_13_gram79_run32Rows.map Grid.ofRows
private theorem box27719_13_gram79_run32_eq : (box27719_13_gram79_run0.bind (run row27719Orientation.signs 30 0x54212130542042a7a4635263a25343525042645153414031325064205420632043b942a7a386b365a463a26352636451534132506420632043b942a7)) = box27719_13_gram79_run32 := by decide +kernel

private theorem box27719_13_gram79_run : box27719_13_gram77_right.bind (run row27719Orientation.signs 62 0x54212130542042a7a4635263a25343525042645153414031325064205420632043b942a7a386b365a463a26352636451534132506420632043b942a7a386b365a463a263526354b164515341b49032506320641043103210a386526354b140b1b0415321b49043502130632054103210b165b0655263506121606310) = box27719_13_gram79_run32 :=
  run_from_eq row27719Orientation.signs 32 30 0x54212130542042a7a4635263a25343525042645153414031325064205420632043b942a7a386b365a463a26352636451534132506420632043b942a7a386b365a463a263526354b164515341b49032506320641043103210a386526354b140b1b0415321b49043502130632054103210b165b0655263506121606310 box27719_13_gram79_run0_eq (box27719_13_gram79_run32_eq)

def box27719_13_gram79 : Tree 12 := .close 62 0x54212130542042a7a4635263a25343525042645153414031325064205420632043b942a7a386b365a463a26352636451534132506420632043b942a7a386b365a463a263526354b164515341b49032506320641043103210a386526354b140b1b0415321b49043502130632054103210b165b0655263506121606310
private theorem box27719_13_gram79_checked : box27719_13_gram79.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram79_run (by decide +kernel)

def box27719_13_gram77 : Tree 12 := .split 5 0x21303210213032102160 1 6 (186800457873884) box27719_13_gram78 box27719_13_gram79
private theorem box27719_13_gram77_checked : box27719_13_gram77.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram77_run box27719_13_gram77_left_eq box27719_13_gram77_right_eq box27719_13_gram78_checked box27719_13_gram79_checked

def box27719_13_gram75 : Tree 12 := .split 8 0x2130321054b1b04121303210b1652160 0 6 (140980850685605) box27719_13_gram76 box27719_13_gram77
private theorem box27719_13_gram75_checked : box27719_13_gram75.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram75_run box27719_13_gram75_left_eq box27719_13_gram75_right_eq box27719_13_gram76_checked box27719_13_gram77_checked

def box27719_13_gram67 : Tree 12 := .split 0 0x0 1 6 (164640929912196) box27719_13_gram68 box27719_13_gram75
theorem box27719_13_gram67_checked : box27719_13_gram67.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram67_run box27719_13_gram67_left_eq box27719_13_gram67_right_eq box27719_13_gram68_checked box27719_13_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
