module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

/-! # Gram checks for row 27719 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_14_gram75_run : box27719_14_gram74_left.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram74_left :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram74_left

private def box27719_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram74_left 0 0 1 6 (165176446014548) false).map Grid.toRows)
private def box27719_14_gram75_left : Option (Grid 12) := box27719_14_gram75_leftRows.map Grid.ofRows
private theorem box27719_14_gram75_left_eq : splitChild? row27719Orientation.signs box27719_14_gram74_left 0 0 1 6 (165176446014548) false = box27719_14_gram75_left := by decide +kernel

private def box27719_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram74_left 0 0 1 6 (165176446014548) true).map Grid.toRows)
private def box27719_14_gram75_right : Option (Grid 12) := box27719_14_gram75_rightRows.map Grid.ofRows
private theorem box27719_14_gram75_right_eq : splitChild? row27719Orientation.signs box27719_14_gram74_left 0 0 1 6 (165176446014548) true = box27719_14_gram75_right := by decide +kernel

private def box27719_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram75_left.bind (run row27719Orientation.signs 7 0x84b954b1b490b410b165b0655061))).map Grid.toRows)
private def box27719_14_gram76_run0 : Option (Grid 12) := box27719_14_gram76_run0Rows.map Grid.ofRows
private theorem box27719_14_gram76_run0_eq : (box27719_14_gram75_left.bind (run row27719Orientation.signs 7 0x84b954b1b490b410b165b0655061)) = box27719_14_gram76_run0 := by decide +kernel

private theorem box27719_14_gram76_run : box27719_14_gram75_left.bind (run row27719Orientation.signs 7 0x84b954b1b490b410b165b0655061) = box27719_14_gram76_run0 :=
  box27719_14_gram76_run0_eq

private def box27719_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram76_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27719_14_gram76_left : Option (Grid 12) := box27719_14_gram76_leftRows.map Grid.ofRows
private theorem box27719_14_gram76_left_eq : splitChild? row27719Orientation.signs box27719_14_gram76_run0 0 0 0 6 (141622774436082) false = box27719_14_gram76_left := by decide +kernel

private def box27719_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram76_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27719_14_gram76_right : Option (Grid 12) := box27719_14_gram76_rightRows.map Grid.ofRows
private theorem box27719_14_gram76_right_eq : splitChild? row27719Orientation.signs box27719_14_gram76_run0 0 0 0 6 (141622774436082) true = box27719_14_gram76_right := by decide +kernel

private def box27719_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram76_left.bind (run row27719Orientation.signs 7 0x6451435021305410321050612160))).map Grid.toRows)
private def box27719_14_gram77_run0 : Option (Grid 12) := box27719_14_gram77_run0Rows.map Grid.ofRows
private theorem box27719_14_gram77_run0_eq : (box27719_14_gram76_left.bind (run row27719Orientation.signs 7 0x6451435021305410321050612160)) = box27719_14_gram77_run0 := by decide +kernel

private theorem box27719_14_gram77_run : box27719_14_gram76_left.bind (run row27719Orientation.signs 7 0x6451435021305410321050612160) = box27719_14_gram77_run0 :=
  box27719_14_gram77_run0_eq

private def box27719_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram77_run0 0 0 1 6 (143099958150569) false).map Grid.toRows)
private def box27719_14_gram77_left : Option (Grid 12) := box27719_14_gram77_leftRows.map Grid.ofRows
private theorem box27719_14_gram77_left_eq : splitChild? row27719Orientation.signs box27719_14_gram77_run0 0 0 1 6 (143099958150569) false = box27719_14_gram77_left := by decide +kernel

private def box27719_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram77_run0 0 0 1 6 (143099958150569) true).map Grid.toRows)
private def box27719_14_gram77_right : Option (Grid 12) := box27719_14_gram77_rightRows.map Grid.ofRows
private theorem box27719_14_gram77_right_eq : splitChild? row27719Orientation.signs box27719_14_gram77_run0 0 0 1 6 (143099958150569) true = box27719_14_gram77_right := by decide +kernel

private def box27719_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram77_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263406264b1b490642063b943b9a3b842a7a48696a3b083a26384b164b142b1b490b31063b9a3b8b083b3213250b3a8ba6596a3a983b0618061ba5153213210a386b165a1655263a65386b140b1b2615261b061506121606310))).map Grid.toRows)
private def box27719_14_gram78_run0 : Option (Grid 12) := box27719_14_gram78_run0Rows.map Grid.ofRows
private theorem box27719_14_gram78_run0_eq : (box27719_14_gram77_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263406264b1b490642063b943b9a3b842a7a48696a3b083a26384b164b142b1b490b31063b9a3b8b083b3213250b3a8ba6596a3a983b0618061ba5153213210a386b165a1655263a65386b140b1b2615261b061506121606310)) = box27719_14_gram78_run0 := by decide +kernel

private def box27719_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram78_run0.bind (run row27719Orientation.signs 16 0x642042a7a463a263406264b1b490642063b943b9a3b842a7a48696a3b083a263))).map Grid.toRows)
private def box27719_14_gram78_run32 : Option (Grid 12) := box27719_14_gram78_run32Rows.map Grid.ofRows
private theorem box27719_14_gram78_run32_eq : (box27719_14_gram78_run0.bind (run row27719Orientation.signs 16 0x642042a7a463a263406264b1b490642063b943b9a3b842a7a48696a3b083a263)) = box27719_14_gram78_run32 := by decide +kernel

private theorem box27719_14_gram78_run : box27719_14_gram77_left.bind (run row27719Orientation.signs 48 0x642042a7a463a263406264b1b490642063b943b9a3b842a7a48696a3b083a26384b164b142b1b490b31063b9a3b8b083b3213250b3a8ba6596a3a983b0618061ba5153213210a386b165a1655263a65386b140b1b2615261b061506121606310) = box27719_14_gram78_run32 :=
  run_from_eq row27719Orientation.signs 32 16 0x642042a7a463a263406264b1b490642063b943b9a3b842a7a48696a3b083a26384b164b142b1b490b31063b9a3b8b083b3213250b3a8ba6596a3a983b0618061ba5153213210a386b165a1655263a65386b140b1b2615261b061506121606310 box27719_14_gram78_run0_eq (box27719_14_gram78_run32_eq)

def box27719_14_gram78 : Tree 12 := .close 48 0x642042a7a463a263406264b1b490642063b943b9a3b842a7a48696a3b083a26384b164b142b1b490b31063b9a3b8b083b3213250b3a8ba6596a3a983b0618061ba5153213210a386b165a1655263a65386b140b1b2615261b061506121606310
private theorem box27719_14_gram78_checked : box27719_14_gram78.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram78_run (by decide +kernel)

private def box27719_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram77_right.bind (run row27719Orientation.signs 32 0x6042645142515460642042a7a463a2635263a4725041423164204310321042a7a386a463a263a65386b164b154b140b1b061b490213064103210a386b16540b1b06121606310))).map Grid.toRows)
private def box27719_14_gram79_run0 : Option (Grid 12) := box27719_14_gram79_run0Rows.map Grid.ofRows
private theorem box27719_14_gram79_run0_eq : (box27719_14_gram77_right.bind (run row27719Orientation.signs 32 0x6042645142515460642042a7a463a2635263a4725041423164204310321042a7a386a463a263a65386b164b154b140b1b061b490213064103210a386b16540b1b06121606310)) = box27719_14_gram79_run0 := by decide +kernel

private def box27719_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram79_run0.bind (run row27719Orientation.signs 3 0x604264514251))).map Grid.toRows)
private def box27719_14_gram79_run32 : Option (Grid 12) := box27719_14_gram79_run32Rows.map Grid.ofRows
private theorem box27719_14_gram79_run32_eq : (box27719_14_gram79_run0.bind (run row27719Orientation.signs 3 0x604264514251)) = box27719_14_gram79_run32 := by decide +kernel

private theorem box27719_14_gram79_run : box27719_14_gram77_right.bind (run row27719Orientation.signs 35 0x6042645142515460642042a7a463a2635263a4725041423164204310321042a7a386a463a263a65386b164b154b140b1b061b490213064103210a386b16540b1b06121606310) = box27719_14_gram79_run32 :=
  run_from_eq row27719Orientation.signs 32 3 0x6042645142515460642042a7a463a2635263a4725041423164204310321042a7a386a463a263a65386b164b154b140b1b061b490213064103210a386b16540b1b06121606310 box27719_14_gram79_run0_eq (box27719_14_gram79_run32_eq)

def box27719_14_gram79 : Tree 12 := .close 35 0x6042645142515460642042a7a463a2635263a4725041423164204310321042a7a386a463a263a65386b164b154b140b1b061b490213064103210a386b16540b1b06121606310
private theorem box27719_14_gram79_checked : box27719_14_gram79.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram79_run (by decide +kernel)

def box27719_14_gram77 : Tree 12 := .split 7 0x6451435021305410321050612160 1 6 (143099958150569) box27719_14_gram78 box27719_14_gram79
private theorem box27719_14_gram77_checked : box27719_14_gram77.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram77_run box27719_14_gram77_left_eq box27719_14_gram77_right_eq box27719_14_gram78_checked box27719_14_gram79_checked

private def box27719_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram76_right.bind (run row27719Orientation.signs 8 0x64b9965396a3a9833210a38621606310))).map Grid.toRows)
private def box27719_14_gram80_run0 : Option (Grid 12) := box27719_14_gram80_run0Rows.map Grid.ofRows
private theorem box27719_14_gram80_run0_eq : (box27719_14_gram76_right.bind (run row27719Orientation.signs 8 0x64b9965396a3a9833210a38621606310)) = box27719_14_gram80_run0 := by decide +kernel

private theorem box27719_14_gram80_run : box27719_14_gram76_right.bind (run row27719Orientation.signs 8 0x64b9965396a3a9833210a38621606310) = box27719_14_gram80_run0 :=
  box27719_14_gram80_run0_eq

private def box27719_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram80_run0 0 0 1 6 (143099958150569) false).map Grid.toRows)
private def box27719_14_gram80_left : Option (Grid 12) := box27719_14_gram80_leftRows.map Grid.ofRows
private theorem box27719_14_gram80_left_eq : splitChild? row27719Orientation.signs box27719_14_gram80_run0 0 0 1 6 (143099958150569) false = box27719_14_gram80_left := by decide +kernel

private def box27719_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram80_run0 0 0 1 6 (143099958150569) true).map Grid.toRows)
private def box27719_14_gram80_right : Option (Grid 12) := box27719_14_gram80_rightRows.map Grid.ofRows
private theorem box27719_14_gram80_right_eq : splitChild? row27719Orientation.signs box27719_14_gram80_run0 0 0 1 6 (143099958150569) true = box27719_14_gram80_right := by decide +kernel

private def box27719_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram80_left.bind (run row27719Orientation.signs 32 0x64a864a784a6a486a476a472764284b164b142b1b461b261642042a7a48621b48463406284b164b1b490431042a7a486a263406284b164b142b1b4904350325042a7a486a386a263526386b184b164b140b1b261b061b4903250a386b1655263a65386b140b15261b061506121606310))).map Grid.toRows)
private def box27719_14_gram81_run0 : Option (Grid 12) := box27719_14_gram81_run0Rows.map Grid.ofRows
private theorem box27719_14_gram81_run0_eq : (box27719_14_gram80_left.bind (run row27719Orientation.signs 32 0x64a864a784a6a486a476a472764284b164b142b1b461b261642042a7a48621b48463406284b164b1b490431042a7a486a263406284b164b142b1b4904350325042a7a486a386a263526386b184b164b140b1b261b061b4903250a386b1655263a65386b140b15261b061506121606310)) = box27719_14_gram81_run0 := by decide +kernel

private def box27719_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram81_run0.bind (run row27719Orientation.signs 24 0x64a864a784a6a486a476a472764284b164b142b1b461b261642042a7a48621b48463406284b164b1b490431042a7a486))).map Grid.toRows)
private def box27719_14_gram81_run32 : Option (Grid 12) := box27719_14_gram81_run32Rows.map Grid.ofRows
private theorem box27719_14_gram81_run32_eq : (box27719_14_gram81_run0.bind (run row27719Orientation.signs 24 0x64a864a784a6a486a476a472764284b164b142b1b461b261642042a7a48621b48463406284b164b1b490431042a7a486)) = box27719_14_gram81_run32 := by decide +kernel

private theorem box27719_14_gram81_run : box27719_14_gram80_left.bind (run row27719Orientation.signs 56 0x64a864a784a6a486a476a472764284b164b142b1b461b261642042a7a48621b48463406284b164b1b490431042a7a486a263406284b164b142b1b4904350325042a7a486a386a263526386b184b164b140b1b261b061b4903250a386b1655263a65386b140b15261b061506121606310) = box27719_14_gram81_run32 :=
  run_from_eq row27719Orientation.signs 32 24 0x64a864a784a6a486a476a472764284b164b142b1b461b261642042a7a48621b48463406284b164b1b490431042a7a486a263406284b164b142b1b4904350325042a7a486a386a263526386b184b164b140b1b261b061b4903250a386b1655263a65386b140b15261b061506121606310 box27719_14_gram81_run0_eq (box27719_14_gram81_run32_eq)

def box27719_14_gram81 : Tree 12 := .close 56 0x64a864a784a6a486a476a472764284b164b142b1b461b261642042a7a48621b48463406284b164b1b490431042a7a486a263406284b164b142b1b4904350325042a7a486a386a263526386b184b164b140b1b261b061b4903250a386b1655263a65386b140b15261b061506121606310
private theorem box27719_14_gram81_checked : box27719_14_gram81.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram81_run (by decide +kernel)

private def box27719_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram80_right.bind (run row27719Orientation.signs 32 0x642042a7a486a263a472406242603250642042a7a486a263526384b164b150415321b4903250a386526386b154b140b1b061b0413250b1655261506121606310))).map Grid.toRows)
private def box27719_14_gram82_run0 : Option (Grid 12) := box27719_14_gram82_run0Rows.map Grid.ofRows
private theorem box27719_14_gram82_run0_eq : (box27719_14_gram80_right.bind (run row27719Orientation.signs 32 0x642042a7a486a263a472406242603250642042a7a486a263526384b164b150415321b4903250a386526386b154b140b1b061b0413250b1655261506121606310)) = box27719_14_gram82_run0 := by decide +kernel

private theorem box27719_14_gram82_run : box27719_14_gram80_right.bind (run row27719Orientation.signs 32 0x642042a7a486a263a472406242603250642042a7a486a263526384b164b150415321b4903250a386526386b154b140b1b061b0413250b1655261506121606310) = box27719_14_gram82_run0 :=
  box27719_14_gram82_run0_eq

def box27719_14_gram82 : Tree 12 := .close 32 0x642042a7a486a263a472406242603250642042a7a486a263526384b164b150415321b4903250a386526386b154b140b1b061b0413250b1655261506121606310
private theorem box27719_14_gram82_checked : box27719_14_gram82.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram82_run (by decide +kernel)

def box27719_14_gram80 : Tree 12 := .split 8 0x64b9965396a3a9833210a38621606310 1 6 (143099958150569) box27719_14_gram81 box27719_14_gram82
private theorem box27719_14_gram80_checked : box27719_14_gram80.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram80_run box27719_14_gram80_left_eq box27719_14_gram80_right_eq box27719_14_gram81_checked box27719_14_gram82_checked

def box27719_14_gram76 : Tree 12 := .split 7 0x84b954b1b490b410b165b0655061 0 6 (141622774436082) box27719_14_gram77 box27719_14_gram80
private theorem box27719_14_gram76_checked : box27719_14_gram76.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram76_run box27719_14_gram76_left_eq box27719_14_gram76_right_eq box27719_14_gram77_checked box27719_14_gram80_checked

private def box27719_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram75_right.bind (run row27719Orientation.signs 12 0x213032102130321021303210213054b1b0413210b1652160))).map Grid.toRows)
private def box27719_14_gram83_run0 : Option (Grid 12) := box27719_14_gram83_run0Rows.map Grid.ofRows
private theorem box27719_14_gram83_run0_eq : (box27719_14_gram75_right.bind (run row27719Orientation.signs 12 0x213032102130321021303210213054b1b0413210b1652160)) = box27719_14_gram83_run0 := by decide +kernel

private theorem box27719_14_gram83_run : box27719_14_gram75_right.bind (run row27719Orientation.signs 12 0x213032102130321021303210213054b1b0413210b1652160) = box27719_14_gram83_run0 :=
  box27719_14_gram83_run0_eq

private def box27719_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram83_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27719_14_gram83_left : Option (Grid 12) := box27719_14_gram83_leftRows.map Grid.ofRows
private theorem box27719_14_gram83_left_eq : splitChild? row27719Orientation.signs box27719_14_gram83_run0 0 0 0 6 (141622774436082) false = box27719_14_gram83_left := by decide +kernel

private def box27719_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram83_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27719_14_gram83_right : Option (Grid 12) := box27719_14_gram83_rightRows.map Grid.ofRows
private theorem box27719_14_gram83_right_eq : splitChild? row27719Orientation.signs box27719_14_gram83_run0 0 0 0 6 (141622774436082) true = box27719_14_gram83_right := by decide +kernel

private def box27719_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram83_left.bind (run row27719Orientation.signs 32 0x403143212130321043b942a7b365a463a263423153212130632064104310321064b943b9a386b365965340b1532196504350213063203210b06552635061216061206310))).map Grid.toRows)
private def box27719_14_gram84_run0 : Option (Grid 12) := box27719_14_gram84_run0Rows.map Grid.ofRows
private theorem box27719_14_gram84_run0_eq : (box27719_14_gram83_left.bind (run row27719Orientation.signs 32 0x403143212130321043b942a7b365a463a263423153212130632064104310321064b943b9a386b365965340b1532196504350213063203210b06552635061216061206310)) = box27719_14_gram84_run0 := by decide +kernel

private def box27719_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram84_run0.bind (run row27719Orientation.signs 2 0x40314321))).map Grid.toRows)
private def box27719_14_gram84_run32 : Option (Grid 12) := box27719_14_gram84_run32Rows.map Grid.ofRows
private theorem box27719_14_gram84_run32_eq : (box27719_14_gram84_run0.bind (run row27719Orientation.signs 2 0x40314321)) = box27719_14_gram84_run32 := by decide +kernel

private theorem box27719_14_gram84_run : box27719_14_gram83_left.bind (run row27719Orientation.signs 34 0x403143212130321043b942a7b365a463a263423153212130632064104310321064b943b9a386b365965340b1532196504350213063203210b06552635061216061206310) = box27719_14_gram84_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x403143212130321043b942a7b365a463a263423153212130632064104310321064b943b9a386b365965340b1532196504350213063203210b06552635061216061206310 box27719_14_gram84_run0_eq (box27719_14_gram84_run32_eq)

def box27719_14_gram84 : Tree 12 := .close 34 0x403143212130321043b942a7b365a463a263423153212130632064104310321064b943b9a386b365965340b1532196504350213063203210b06552635061216061206310
private theorem box27719_14_gram84_checked : box27719_14_gram84.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram84_run (by decide +kernel)

private def box27719_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram83_right.bind (run row27719Orientation.signs 8 0x53212130321021303210526321606310))).map Grid.toRows)
private def box27719_14_gram85_run0 : Option (Grid 12) := box27719_14_gram85_run0Rows.map Grid.ofRows
private theorem box27719_14_gram85_run0_eq : (box27719_14_gram83_right.bind (run row27719Orientation.signs 8 0x53212130321021303210526321606310)) = box27719_14_gram85_run0 := by decide +kernel

private theorem box27719_14_gram85_run : box27719_14_gram83_right.bind (run row27719Orientation.signs 8 0x53212130321021303210526321606310) = box27719_14_gram85_run0 :=
  box27719_14_gram85_run0_eq

private def box27719_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram85_run0 0 0 1 6 (187252933878527) false).map Grid.toRows)
private def box27719_14_gram85_left : Option (Grid 12) := box27719_14_gram85_leftRows.map Grid.ofRows
private theorem box27719_14_gram85_left_eq : splitChild? row27719Orientation.signs box27719_14_gram85_run0 0 0 1 6 (187252933878527) false = box27719_14_gram85_left := by decide +kernel

private def box27719_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram85_run0 0 0 1 6 (187252933878527) true).map Grid.toRows)
private def box27719_14_gram85_right : Option (Grid 12) := box27719_14_gram85_rightRows.map Grid.ofRows
private theorem box27719_14_gram85_right_eq : splitChild? row27719Orientation.signs box27719_14_gram85_run0 0 0 1 6 (187252933878527) true = box27719_14_gram85_right := by decide +kernel

private def box27719_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram85_left.bind (run row27719Orientation.signs 32 0x642042a7a4868463a263a472406264514231546032506420431042a784a6a463a263526340623250642042a7a463a2635263532132502130642042a7a463a2635263532132502130642042a7a463a263526364b150415321b490325021306410526354b140b1b0616451435032505410a386b165b065526350616310))).map Grid.toRows)
private def box27719_14_gram86_run0 : Option (Grid 12) := box27719_14_gram86_run0Rows.map Grid.ofRows
private theorem box27719_14_gram86_run0_eq : (box27719_14_gram85_left.bind (run row27719Orientation.signs 32 0x642042a7a4868463a263a472406264514231546032506420431042a784a6a463a263526340623250642042a7a463a2635263532132502130642042a7a463a2635263532132502130642042a7a463a263526364b150415321b490325021306410526354b140b1b0616451435032505410a386b165b065526350616310)) = box27719_14_gram86_run0 := by decide +kernel

private def box27719_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram86_run0.bind (run row27719Orientation.signs 30 0x642042a7a4868463a263a472406264514231546032506420431042a784a6a463a263526340623250642042a7a463a2635263532132502130642042a7))).map Grid.toRows)
private def box27719_14_gram86_run32 : Option (Grid 12) := box27719_14_gram86_run32Rows.map Grid.ofRows
private theorem box27719_14_gram86_run32_eq : (box27719_14_gram86_run0.bind (run row27719Orientation.signs 30 0x642042a7a4868463a263a472406264514231546032506420431042a784a6a463a263526340623250642042a7a463a2635263532132502130642042a7)) = box27719_14_gram86_run32 := by decide +kernel

private theorem box27719_14_gram86_run : box27719_14_gram85_left.bind (run row27719Orientation.signs 62 0x642042a7a4868463a263a472406264514231546032506420431042a784a6a463a263526340623250642042a7a463a2635263532132502130642042a7a463a2635263532132502130642042a7a463a263526364b150415321b490325021306410526354b140b1b0616451435032505410a386b165b065526350616310) = box27719_14_gram86_run32 :=
  run_from_eq row27719Orientation.signs 32 30 0x642042a7a4868463a263a472406264514231546032506420431042a784a6a463a263526340623250642042a7a463a2635263532132502130642042a7a463a2635263532132502130642042a7a463a263526364b150415321b490325021306410526354b140b1b0616451435032505410a386b165b065526350616310 box27719_14_gram86_run0_eq (box27719_14_gram86_run32_eq)

def box27719_14_gram86 : Tree 12 := .close 62 0x642042a7a4868463a263a472406264514231546032506420431042a784a6a463a263526340623250642042a7a463a2635263532132502130642042a7a463a2635263532132502130642042a7a463a263526364b150415321b490325021306410526354b140b1b0616451435032505410a386b165b065526350616310
private theorem box27719_14_gram86_checked : box27719_14_gram86.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram86_run (by decide +kernel)

private def box27719_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram85_right.bind (run row27719Orientation.signs 32 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a26352636451534132506320641043b9a386b3655341325021306320526354b153415041b49032504310526354b140b1b0415321b49043502130632054103210b165b065506121606310))).map Grid.toRows)
private def box27719_14_gram87_run0 : Option (Grid 12) := box27719_14_gram87_run0Rows.map Grid.ofRows
private theorem box27719_14_gram87_run0_eq : (box27719_14_gram85_right.bind (run row27719Orientation.signs 32 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a26352636451534132506320641043b9a386b3655341325021306320526354b153415041b49032504310526354b140b1b0415321b49043502130632054103210b165b065506121606310)) = box27719_14_gram87_run0 := by decide +kernel

private def box27719_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram87_run0.bind (run row27719Orientation.signs 32 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a2635263645153413250))).map Grid.toRows)
private def box27719_14_gram87_run32 : Option (Grid 12) := box27719_14_gram87_run32Rows.map Grid.ofRows
private theorem box27719_14_gram87_run32_eq : (box27719_14_gram87_run0.bind (run row27719Orientation.signs 32 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a2635263645153413250)) = box27719_14_gram87_run32 := by decide +kernel

private def box27719_14_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram87_run32.bind (run row27719Orientation.signs 32 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7))).map Grid.toRows)
private def box27719_14_gram87_run64 : Option (Grid 12) := box27719_14_gram87_run64Rows.map Grid.ofRows
private theorem box27719_14_gram87_run64_eq : (box27719_14_gram87_run32.bind (run row27719Orientation.signs 32 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7)) = box27719_14_gram87_run64 := by decide +kernel

private def box27719_14_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram87_run64.bind (run row27719Orientation.signs 6 0x4321214043b942a743a6b365))).map Grid.toRows)
private def box27719_14_gram87_run96 : Option (Grid 12) := box27719_14_gram87_run96Rows.map Grid.ofRows
private theorem box27719_14_gram87_run96_eq : (box27719_14_gram87_run64.bind (run row27719Orientation.signs 6 0x4321214043b942a743a6b365)) = box27719_14_gram87_run96 := by decide +kernel

private theorem box27719_14_gram87_run : box27719_14_gram85_right.bind (run row27719Orientation.signs 102 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a26352636451534132506320641043b9a386b3655341325021306320526354b153415041b49032504310526354b140b1b0415321b49043502130632054103210b165b065506121606310) = box27719_14_gram87_run96 :=
  run_from_eq row27719Orientation.signs 32 70 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a26352636451534132506320641043b9a386b3655341325021306320526354b153415041b49032504310526354b140b1b0415321b49043502130632054103210b165b065506121606310 box27719_14_gram87_run0_eq (run_from_eq row27719Orientation.signs 32 38 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a2635263645153413250 box27719_14_gram87_run32_eq (run_from_eq row27719Orientation.signs 32 6 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7 box27719_14_gram87_run64_eq (box27719_14_gram87_run96_eq)))

def box27719_14_gram87 : Tree 12 := .close 102 0x4321214043b942a743a6b365a463a253a47240b164515341423140316420632043b942a7a386b365a463a26352634352b04254326451534142314031b4903250b24021306420632043b942a7b365b265a274a463a26352639053a47254326451534143b942a7a386b365a463a2635432534142313250632043b942a7a386b365a463a26352636451534132506320641043b9a386b3655341325021306320526354b153415041b49032504310526354b140b1b0415321b49043502130632054103210b165b065506121606310
private theorem box27719_14_gram87_checked : box27719_14_gram87.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram87_run (by decide +kernel)

def box27719_14_gram85 : Tree 12 := .split 8 0x53212130321021303210526321606310 1 6 (187252933878527) box27719_14_gram86 box27719_14_gram87
private theorem box27719_14_gram85_checked : box27719_14_gram85.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram85_run box27719_14_gram85_left_eq box27719_14_gram85_right_eq box27719_14_gram86_checked box27719_14_gram87_checked

def box27719_14_gram83 : Tree 12 := .split 12 0x213032102130321021303210213054b1b0413210b1652160 0 6 (141622774436082) box27719_14_gram84 box27719_14_gram85
private theorem box27719_14_gram83_checked : box27719_14_gram83.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram83_run box27719_14_gram83_left_eq box27719_14_gram83_right_eq box27719_14_gram84_checked box27719_14_gram85_checked

def box27719_14_gram75 : Tree 12 := .split 0 0x0 1 6 (165176446014548) box27719_14_gram76 box27719_14_gram83
theorem box27719_14_gram75_checked : box27719_14_gram75.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram75_run box27719_14_gram75_left_eq box27719_14_gram75_right_eq box27719_14_gram76_checked box27719_14_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
