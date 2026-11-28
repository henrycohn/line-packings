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
private def box27719_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram88_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_14_gram89_run0 : Option (Grid 12) := box27719_14_gram89_run0Rows.map Grid.ofRows
private theorem box27719_14_gram89_run0_eq : (box27719_14_gram88_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_14_gram89_run0 := by decide +kernel

private theorem box27719_14_gram89_run : box27719_14_gram88_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_14_gram89_run0 :=
  box27719_14_gram89_run0_eq

private def box27719_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram89_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27719_14_gram89_left : Option (Grid 12) := box27719_14_gram89_leftRows.map Grid.ofRows
private theorem box27719_14_gram89_left_eq : splitChild? row27719Orientation.signs box27719_14_gram89_run0 0 0 0 6 (186760539307031) false = box27719_14_gram89_left := by decide +kernel

private def box27719_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram89_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27719_14_gram89_right : Option (Grid 12) := box27719_14_gram89_rightRows.map Grid.ofRows
private theorem box27719_14_gram89_right_eq : splitChild? row27719Orientation.signs box27719_14_gram89_run0 0 0 0 6 (186760539307031) true = box27719_14_gram89_right := by decide +kernel

private def box27719_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram89_left.bind (run row27719Orientation.signs 6 0x96a3a983a386b06521606310))).map Grid.toRows)
private def box27719_14_gram90_run0 : Option (Grid 12) := box27719_14_gram90_run0Rows.map Grid.ofRows
private theorem box27719_14_gram90_run0_eq : (box27719_14_gram89_left.bind (run row27719Orientation.signs 6 0x96a3a983a386b06521606310)) = box27719_14_gram90_run0 := by decide +kernel

private theorem box27719_14_gram90_run : box27719_14_gram89_left.bind (run row27719Orientation.signs 6 0x96a3a983a386b06521606310) = box27719_14_gram90_run0 :=
  box27719_14_gram90_run0_eq

private def box27719_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram90_run0 0 0 1 6 (143099958150569) false).map Grid.toRows)
private def box27719_14_gram90_left : Option (Grid 12) := box27719_14_gram90_leftRows.map Grid.ofRows
private theorem box27719_14_gram90_left_eq : splitChild? row27719Orientation.signs box27719_14_gram90_run0 0 0 1 6 (143099958150569) false = box27719_14_gram90_left := by decide +kernel

private def box27719_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram90_run0 0 0 1 6 (143099958150569) true).map Grid.toRows)
private def box27719_14_gram90_right : Option (Grid 12) := box27719_14_gram90_rightRows.map Grid.ofRows
private theorem box27719_14_gram90_right_eq : splitChild? row27719Orientation.signs box27719_14_gram90_run0 0 0 1 6 (143099958150569) true = box27719_14_gram90_right := by decide +kernel

private def box27719_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram90_left.bind (run row27719Orientation.signs 16 0x84b164b1b49084b9a38686b1b061b490325064b9b16596535261b06150616310))).map Grid.toRows)
private def box27719_14_gram91_run0 : Option (Grid 12) := box27719_14_gram91_run0Rows.map Grid.ofRows
private theorem box27719_14_gram91_run0_eq : (box27719_14_gram90_left.bind (run row27719Orientation.signs 16 0x84b164b1b49084b9a38686b1b061b490325064b9b16596535261b06150616310)) = box27719_14_gram91_run0 := by decide +kernel

private theorem box27719_14_gram91_run : box27719_14_gram90_left.bind (run row27719Orientation.signs 16 0x84b164b1b49084b9a38686b1b061b490325064b9b16596535261b06150616310) = box27719_14_gram91_run0 :=
  box27719_14_gram91_run0_eq

private def box27719_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram91_run0 0 0 0 6 (175476098089294) false).map Grid.toRows)
private def box27719_14_gram91_left : Option (Grid 12) := box27719_14_gram91_leftRows.map Grid.ofRows
private theorem box27719_14_gram91_left_eq : splitChild? row27719Orientation.signs box27719_14_gram91_run0 0 0 0 6 (175476098089294) false = box27719_14_gram91_left := by decide +kernel

private def box27719_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram91_run0 0 0 0 6 (175476098089294) true).map Grid.toRows)
private def box27719_14_gram91_right : Option (Grid 12) := box27719_14_gram91_rightRows.map Grid.ofRows
private theorem box27719_14_gram91_right_eq : splitChild? row27719Orientation.signs box27719_14_gram91_run0 0 0 0 6 (175476098089294) true = box27719_14_gram91_right := by decide +kernel

private def box27719_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram91_left.bind (run row27719Orientation.signs 20 0x642042a7a486a263a653406284b164b142b1b490325042a7a486a386a263b261b061506121606310))).map Grid.toRows)
private def box27719_14_gram92_run0 : Option (Grid 12) := box27719_14_gram92_run0Rows.map Grid.ofRows
private theorem box27719_14_gram92_run0_eq : (box27719_14_gram91_left.bind (run row27719Orientation.signs 20 0x642042a7a486a263a653406284b164b142b1b490325042a7a486a386a263b261b061506121606310)) = box27719_14_gram92_run0 := by decide +kernel

private theorem box27719_14_gram92_run : box27719_14_gram91_left.bind (run row27719Orientation.signs 20 0x642042a7a486a263a653406284b164b142b1b490325042a7a486a386a263b261b061506121606310) = box27719_14_gram92_run0 :=
  box27719_14_gram92_run0_eq

def box27719_14_gram92 : Tree 12 := .close 20 0x642042a7a486a263a653406284b164b142b1b490325042a7a486a386a263b261b061506121606310
private theorem box27719_14_gram92_checked : box27719_14_gram92.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram92_run (by decide +kernel)

private def box27719_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram91_right.bind (run row27719Orientation.signs 27 0x604264b142b1b2414031b421431043b942a743a6a486a472406284b164b1b421b49042a7a486b365a26342b15361b261b06121606310))).map Grid.toRows)
private def box27719_14_gram93_run0 : Option (Grid 12) := box27719_14_gram93_run0Rows.map Grid.ofRows
private theorem box27719_14_gram93_run0_eq : (box27719_14_gram91_right.bind (run row27719Orientation.signs 27 0x604264b142b1b2414031b421431043b942a743a6a486a472406284b164b1b421b49042a7a486b365a26342b15361b261b06121606310)) = box27719_14_gram93_run0 := by decide +kernel

private theorem box27719_14_gram93_run : box27719_14_gram91_right.bind (run row27719Orientation.signs 27 0x604264b142b1b2414031b421431043b942a743a6a486a472406284b164b1b421b49042a7a486b365a26342b15361b261b06121606310) = box27719_14_gram93_run0 :=
  box27719_14_gram93_run0_eq

def box27719_14_gram93 : Tree 12 := .close 27 0x604264b142b1b2414031b421431043b942a743a6a486a472406284b164b1b421b49042a7a486b365a26342b15361b261b06121606310
private theorem box27719_14_gram93_checked : box27719_14_gram93.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram93_run (by decide +kernel)

def box27719_14_gram91 : Tree 12 := .split 16 0x84b164b1b49084b9a38686b1b061b490325064b9b16596535261b06150616310 0 6 (175476098089294) box27719_14_gram92 box27719_14_gram93
private theorem box27719_14_gram91_checked : box27719_14_gram91.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram91_run box27719_14_gram91_left_eq box27719_14_gram91_right_eq box27719_14_gram92_checked box27719_14_gram93_checked

private def box27719_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram90_right.bind (run row27719Orientation.signs 19 0x526340b15321b49084b9526386b154b1b0616451b49054903250b410b165b065526150616310))).map Grid.toRows)
private def box27719_14_gram94_run0 : Option (Grid 12) := box27719_14_gram94_run0Rows.map Grid.ofRows
private theorem box27719_14_gram94_run0_eq : (box27719_14_gram90_right.bind (run row27719Orientation.signs 19 0x526340b15321b49084b9526386b154b1b0616451b49054903250b410b165b065526150616310)) = box27719_14_gram94_run0 := by decide +kernel

private theorem box27719_14_gram94_run : box27719_14_gram90_right.bind (run row27719Orientation.signs 19 0x526340b15321b49084b9526386b154b1b0616451b49054903250b410b165b065526150616310) = box27719_14_gram94_run0 :=
  box27719_14_gram94_run0_eq

private def box27719_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram94_run0 0 0 0 6 (175476098089294) false).map Grid.toRows)
private def box27719_14_gram94_left : Option (Grid 12) := box27719_14_gram94_leftRows.map Grid.ofRows
private theorem box27719_14_gram94_left_eq : splitChild? row27719Orientation.signs box27719_14_gram94_run0 0 0 0 6 (175476098089294) false = box27719_14_gram94_left := by decide +kernel

private def box27719_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram94_run0 0 0 0 6 (175476098089294) true).map Grid.toRows)
private def box27719_14_gram94_right : Option (Grid 12) := box27719_14_gram94_rightRows.map Grid.ofRows
private theorem box27719_14_gram94_right_eq : splitChild? row27719Orientation.signs box27719_14_gram94_run0 0 0 0 6 (175476098089294) true = box27719_14_gram94_right := by decide +kernel

private def box27719_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram94_left.bind (run row27719Orientation.signs 14 0x642042a7a463a26364b1b490321043b9a386b365b061532121606310))).map Grid.toRows)
private def box27719_14_gram95_run0 : Option (Grid 12) := box27719_14_gram95_run0Rows.map Grid.ofRows
private theorem box27719_14_gram95_run0_eq : (box27719_14_gram94_left.bind (run row27719Orientation.signs 14 0x642042a7a463a26364b1b490321043b9a386b365b061532121606310)) = box27719_14_gram95_run0 := by decide +kernel

private theorem box27719_14_gram95_run : box27719_14_gram94_left.bind (run row27719Orientation.signs 14 0x642042a7a463a26364b1b490321043b9a386b365b061532121606310) = box27719_14_gram95_run0 :=
  box27719_14_gram95_run0_eq

def box27719_14_gram95 : Tree 12 := .close 14 0x642042a7a463a26364b1b490321043b9a386b365b061532121606310
private theorem box27719_14_gram95_checked : box27719_14_gram95.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram95_run (by decide +kernel)

private def box27719_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram94_right.bind (run row27719Orientation.signs 24 0x645154215460642042a7a486a2635263a65384b164b140b142315321b49043503250a3865263b0615061532121606310))).map Grid.toRows)
private def box27719_14_gram96_run0 : Option (Grid 12) := box27719_14_gram96_run0Rows.map Grid.ofRows
private theorem box27719_14_gram96_run0_eq : (box27719_14_gram94_right.bind (run row27719Orientation.signs 24 0x645154215460642042a7a486a2635263a65384b164b140b142315321b49043503250a3865263b0615061532121606310)) = box27719_14_gram96_run0 := by decide +kernel

private theorem box27719_14_gram96_run : box27719_14_gram94_right.bind (run row27719Orientation.signs 24 0x645154215460642042a7a486a2635263a65384b164b140b142315321b49043503250a3865263b0615061532121606310) = box27719_14_gram96_run0 :=
  box27719_14_gram96_run0_eq

def box27719_14_gram96 : Tree 12 := .close 24 0x645154215460642042a7a486a2635263a65384b164b140b142315321b49043503250a3865263b0615061532121606310
private theorem box27719_14_gram96_checked : box27719_14_gram96.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram96_run (by decide +kernel)

def box27719_14_gram94 : Tree 12 := .split 19 0x526340b15321b49084b9526386b154b1b0616451b49054903250b410b165b065526150616310 0 6 (175476098089294) box27719_14_gram95 box27719_14_gram96
private theorem box27719_14_gram94_checked : box27719_14_gram94.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram94_run box27719_14_gram94_left_eq box27719_14_gram94_right_eq box27719_14_gram95_checked box27719_14_gram96_checked

def box27719_14_gram90 : Tree 12 := .split 6 0x96a3a983a386b06521606310 1 6 (143099958150569) box27719_14_gram91 box27719_14_gram94
private theorem box27719_14_gram90_checked : box27719_14_gram90.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram90_run box27719_14_gram90_left_eq box27719_14_gram90_right_eq box27719_14_gram91_checked box27719_14_gram94_checked

private def box27719_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram89_right.bind (run row27719Orientation.signs 5 0x64b9b065965350616310))).map Grid.toRows)
private def box27719_14_gram97_run0 : Option (Grid 12) := box27719_14_gram97_run0Rows.map Grid.ofRows
private theorem box27719_14_gram97_run0_eq : (box27719_14_gram89_right.bind (run row27719Orientation.signs 5 0x64b9b065965350616310)) = box27719_14_gram97_run0 := by decide +kernel

private theorem box27719_14_gram97_run : box27719_14_gram89_right.bind (run row27719Orientation.signs 5 0x64b9b065965350616310) = box27719_14_gram97_run0 :=
  box27719_14_gram97_run0_eq

private def box27719_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram97_run0 0 0 1 6 (143099958150569) false).map Grid.toRows)
private def box27719_14_gram97_left : Option (Grid 12) := box27719_14_gram97_leftRows.map Grid.ofRows
private theorem box27719_14_gram97_left_eq : splitChild? row27719Orientation.signs box27719_14_gram97_run0 0 0 1 6 (143099958150569) false = box27719_14_gram97_left := by decide +kernel

private def box27719_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram97_run0 0 0 1 6 (143099958150569) true).map Grid.toRows)
private def box27719_14_gram97_right : Option (Grid 12) := box27719_14_gram97_rightRows.map Grid.ofRows
private theorem box27719_14_gram97_right_eq : splitChild? row27719Orientation.signs box27719_14_gram97_run0 0 0 1 6 (143099958150569) true = box27719_14_gram97_right := by decide +kernel

private def box27719_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram97_left.bind (run row27719Orientation.signs 8 0x648184b9b490b41086b184b1b061b165))).map Grid.toRows)
private def box27719_14_gram98_run0 : Option (Grid 12) := box27719_14_gram98_run0Rows.map Grid.ofRows
private theorem box27719_14_gram98_run0_eq : (box27719_14_gram97_left.bind (run row27719Orientation.signs 8 0x648184b9b490b41086b184b1b061b165)) = box27719_14_gram98_run0 := by decide +kernel

private theorem box27719_14_gram98_run : box27719_14_gram97_left.bind (run row27719Orientation.signs 8 0x648184b9b490b41086b184b1b061b165) = box27719_14_gram98_run0 :=
  box27719_14_gram98_run0_eq

private def box27719_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram98_run0 0 0 0 6 (198044980524768) false).map Grid.toRows)
private def box27719_14_gram98_left : Option (Grid 12) := box27719_14_gram98_leftRows.map Grid.ofRows
private theorem box27719_14_gram98_left_eq : splitChild? row27719Orientation.signs box27719_14_gram98_run0 0 0 0 6 (198044980524768) false = box27719_14_gram98_left := by decide +kernel

private def box27719_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram98_run0 0 0 0 6 (198044980524768) true).map Grid.toRows)
private def box27719_14_gram98_right : Option (Grid 12) := box27719_14_gram98_rightRows.map Grid.ofRows
private theorem box27719_14_gram98_right_eq : splitChild? row27719Orientation.signs box27719_14_gram98_run0 0 0 0 6 (198044980524768) true = box27719_14_gram98_right := by decide +kernel

private def box27719_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram98_left.bind (run row27719Orientation.signs 5 0x84b1b490a386b0616310))).map Grid.toRows)
private def box27719_14_gram99_run0 : Option (Grid 12) := box27719_14_gram99_run0Rows.map Grid.ofRows
private theorem box27719_14_gram99_run0_eq : (box27719_14_gram98_left.bind (run row27719Orientation.signs 5 0x84b1b490a386b0616310)) = box27719_14_gram99_run0 := by decide +kernel

private theorem box27719_14_gram99_run : box27719_14_gram98_left.bind (run row27719Orientation.signs 5 0x84b1b490a386b0616310) = box27719_14_gram99_run0 :=
  box27719_14_gram99_run0_eq

private def box27719_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram99_run0 0 0 1 6 (132061714218579) false).map Grid.toRows)
private def box27719_14_gram99_left : Option (Grid 12) := box27719_14_gram99_leftRows.map Grid.ofRows
private theorem box27719_14_gram99_left_eq : splitChild? row27719Orientation.signs box27719_14_gram99_run0 0 0 1 6 (132061714218579) false = box27719_14_gram99_left := by decide +kernel

private def box27719_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram99_run0 0 0 1 6 (132061714218579) true).map Grid.toRows)
private def box27719_14_gram99_right : Option (Grid 12) := box27719_14_gram99_rightRows.map Grid.ofRows
private theorem box27719_14_gram99_right_eq : splitChild? row27719Orientation.signs box27719_14_gram99_run0 0 0 1 6 (132061714218579) true = box27719_14_gram99_right := by decide +kernel

private def box27719_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram99_left.bind (run row27719Orientation.signs 22 0x604264b142b140b1b061b241b421b49042a7a486b165a263a65386b164b142b15361b2613261b06121606310))).map Grid.toRows)
private def box27719_14_gram100_run0 : Option (Grid 12) := box27719_14_gram100_run0Rows.map Grid.ofRows
private theorem box27719_14_gram100_run0_eq : (box27719_14_gram99_left.bind (run row27719Orientation.signs 22 0x604264b142b140b1b061b241b421b49042a7a486b165a263a65386b164b142b15361b2613261b06121606310)) = box27719_14_gram100_run0 := by decide +kernel

private theorem box27719_14_gram100_run : box27719_14_gram99_left.bind (run row27719Orientation.signs 22 0x604264b142b140b1b061b241b421b49042a7a486b165a263a65386b164b142b15361b2613261b06121606310) = box27719_14_gram100_run0 :=
  box27719_14_gram100_run0_eq

def box27719_14_gram100 : Tree 12 := .close 22 0x604264b142b140b1b061b241b421b49042a7a486b165a263a65386b164b142b15361b2613261b06121606310
private theorem box27719_14_gram100_checked : box27719_14_gram100.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram100_run (by decide +kernel)

private def box27719_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram99_right.bind (run row27719Orientation.signs 13 0x6240642042a7a486a263a65364b142b15361b261326121606310))).map Grid.toRows)
private def box27719_14_gram101_run0 : Option (Grid 12) := box27719_14_gram101_run0Rows.map Grid.ofRows
private theorem box27719_14_gram101_run0_eq : (box27719_14_gram99_right.bind (run row27719Orientation.signs 13 0x6240642042a7a486a263a65364b142b15361b261326121606310)) = box27719_14_gram101_run0 := by decide +kernel

private theorem box27719_14_gram101_run : box27719_14_gram99_right.bind (run row27719Orientation.signs 13 0x6240642042a7a486a263a65364b142b15361b261326121606310) = box27719_14_gram101_run0 :=
  box27719_14_gram101_run0_eq

def box27719_14_gram101 : Tree 12 := .close 13 0x6240642042a7a486a263a65364b142b15361b261326121606310
private theorem box27719_14_gram101_checked : box27719_14_gram101.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram101_run (by decide +kernel)

def box27719_14_gram99 : Tree 12 := .split 5 0x84b1b490a386b0616310 1 6 (132061714218579) box27719_14_gram100 box27719_14_gram101
private theorem box27719_14_gram99_checked : box27719_14_gram99.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram99_run box27719_14_gram99_left_eq box27719_14_gram99_right_eq box27719_14_gram100_checked box27719_14_gram101_checked

private theorem box27719_14_gram102_run : box27719_14_gram98_right.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram98_right :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram98_right

private def box27719_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram98_right 0 0 1 6 (132061714218579) false).map Grid.toRows)
private def box27719_14_gram102_left : Option (Grid 12) := box27719_14_gram102_leftRows.map Grid.ofRows
private theorem box27719_14_gram102_left_eq : splitChild? row27719Orientation.signs box27719_14_gram98_right 0 0 1 6 (132061714218579) false = box27719_14_gram102_left := by decide +kernel

private def box27719_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram98_right 0 0 1 6 (132061714218579) true).map Grid.toRows)
private def box27719_14_gram102_right : Option (Grid 12) := box27719_14_gram102_rightRows.map Grid.ofRows
private theorem box27719_14_gram102_right_eq : splitChild? row27719Orientation.signs box27719_14_gram98_right 0 0 1 6 (132061714218579) true = box27719_14_gram102_right := by decide +kernel

private def box27719_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram102_left.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310))).map Grid.toRows)
private def box27719_14_gram103_run0 : Option (Grid 12) := box27719_14_gram103_run0Rows.map Grid.ofRows
private theorem box27719_14_gram103_run0_eq : (box27719_14_gram102_left.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310)) = box27719_14_gram103_run0 := by decide +kernel

private theorem box27719_14_gram103_run : box27719_14_gram102_left.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310) = box27719_14_gram103_run0 :=
  box27719_14_gram103_run0_eq

def box27719_14_gram103 : Tree 12 := .close 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310
private theorem box27719_14_gram103_checked : box27719_14_gram103.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram103_run (by decide +kernel)

private def box27719_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram102_right.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b1b261b4903250a386b16581635261b061506121606310))).map Grid.toRows)
private def box27719_14_gram104_run0 : Option (Grid 12) := box27719_14_gram104_run0Rows.map Grid.ofRows
private theorem box27719_14_gram104_run0_eq : (box27719_14_gram102_right.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b1b261b4903250a386b16581635261b061506121606310)) = box27719_14_gram104_run0 := by decide +kernel

private theorem box27719_14_gram104_run : box27719_14_gram102_right.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b1b261b4903250a386b16581635261b061506121606310) = box27719_14_gram104_run0 :=
  box27719_14_gram104_run0_eq

def box27719_14_gram104 : Tree 12 := .close 17 0x42a7a486a26384b164b142b1b261b4903250a386b16581635261b061506121606310
private theorem box27719_14_gram104_checked : box27719_14_gram104.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram104_run (by decide +kernel)

def box27719_14_gram102 : Tree 12 := .split 0 0x0 1 6 (132061714218579) box27719_14_gram103 box27719_14_gram104
private theorem box27719_14_gram102_checked : box27719_14_gram102.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram102_run box27719_14_gram102_left_eq box27719_14_gram102_right_eq box27719_14_gram103_checked box27719_14_gram104_checked

def box27719_14_gram98 : Tree 12 := .split 8 0x648184b9b490b41086b184b1b061b165 0 6 (198044980524768) box27719_14_gram99 box27719_14_gram102
private theorem box27719_14_gram98_checked : box27719_14_gram98.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram97_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram98_run box27719_14_gram98_left_eq box27719_14_gram98_right_eq box27719_14_gram99_checked box27719_14_gram102_checked

private def box27719_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram97_right.bind (run row27719Orientation.signs 7 0x84b986b154b1b490b410b165b061))).map Grid.toRows)
private def box27719_14_gram105_run0 : Option (Grid 12) := box27719_14_gram105_run0Rows.map Grid.ofRows
private theorem box27719_14_gram105_run0_eq : (box27719_14_gram97_right.bind (run row27719Orientation.signs 7 0x84b986b154b1b490b410b165b061)) = box27719_14_gram105_run0 := by decide +kernel

private theorem box27719_14_gram105_run : box27719_14_gram97_right.bind (run row27719Orientation.signs 7 0x84b986b154b1b490b410b165b061) = box27719_14_gram105_run0 :=
  box27719_14_gram105_run0_eq

private def box27719_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram105_run0 0 0 0 6 (198044980524768) false).map Grid.toRows)
private def box27719_14_gram105_left : Option (Grid 12) := box27719_14_gram105_leftRows.map Grid.ofRows
private theorem box27719_14_gram105_left_eq : splitChild? row27719Orientation.signs box27719_14_gram105_run0 0 0 0 6 (198044980524768) false = box27719_14_gram105_left := by decide +kernel

private def box27719_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram105_run0 0 0 0 6 (198044980524768) true).map Grid.toRows)
private def box27719_14_gram105_right : Option (Grid 12) := box27719_14_gram105_rightRows.map Grid.ofRows
private theorem box27719_14_gram105_right_eq : splitChild? row27719Orientation.signs box27719_14_gram105_run0 0 0 0 6 (198044980524768) true = box27719_14_gram105_right := by decide +kernel

private def box27719_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram105_left.bind (run row27719Orientation.signs 11 0x84b16451b49054903250a3865261b061506121606310))).map Grid.toRows)
private def box27719_14_gram106_run0 : Option (Grid 12) := box27719_14_gram106_run0Rows.map Grid.ofRows
private theorem box27719_14_gram106_run0_eq : (box27719_14_gram105_left.bind (run row27719Orientation.signs 11 0x84b16451b49054903250a3865261b061506121606310)) = box27719_14_gram106_run0 := by decide +kernel

private theorem box27719_14_gram106_run : box27719_14_gram105_left.bind (run row27719Orientation.signs 11 0x84b16451b49054903250a3865261b061506121606310) = box27719_14_gram106_run0 :=
  box27719_14_gram106_run0_eq

private def box27719_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram106_run0 0 0 1 6 (154138202082558) false).map Grid.toRows)
private def box27719_14_gram106_left : Option (Grid 12) := box27719_14_gram106_leftRows.map Grid.ofRows
private theorem box27719_14_gram106_left_eq : splitChild? row27719Orientation.signs box27719_14_gram106_run0 0 0 1 6 (154138202082558) false = box27719_14_gram106_left := by decide +kernel

private def box27719_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram106_run0 0 0 1 6 (154138202082558) true).map Grid.toRows)
private def box27719_14_gram106_right : Option (Grid 12) := box27719_14_gram106_rightRows.map Grid.ofRows
private theorem box27719_14_gram106_right_eq : splitChild? row27719Orientation.signs box27719_14_gram106_run0 0 0 1 6 (154138202082558) true = box27719_14_gram106_right := by decide +kernel

private def box27719_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram106_left.bind (run row27719Orientation.signs 18 0xb241b490b24042a7a486b165a263a653905386b164b142b15361b261b061506121606310))).map Grid.toRows)
private def box27719_14_gram107_run0 : Option (Grid 12) := box27719_14_gram107_run0Rows.map Grid.ofRows
private theorem box27719_14_gram107_run0_eq : (box27719_14_gram106_left.bind (run row27719Orientation.signs 18 0xb241b490b24042a7a486b165a263a653905386b164b142b15361b261b061506121606310)) = box27719_14_gram107_run0 := by decide +kernel

private theorem box27719_14_gram107_run : box27719_14_gram106_left.bind (run row27719Orientation.signs 18 0xb241b490b24042a7a486b165a263a653905386b164b142b15361b261b061506121606310) = box27719_14_gram107_run0 :=
  box27719_14_gram107_run0_eq

def box27719_14_gram107 : Tree 12 := .close 18 0xb241b490b24042a7a486b165a263a653905386b164b142b15361b261b061506121606310
private theorem box27719_14_gram107_checked : box27719_14_gram107.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram107_run (by decide +kernel)

private def box27719_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram106_right.bind (run row27719Orientation.signs 23 0x604264b142314031b49043503250542043b942a7a486b365b165a2635263905386b164b15361b061506121606310))).map Grid.toRows)
private def box27719_14_gram108_run0 : Option (Grid 12) := box27719_14_gram108_run0Rows.map Grid.ofRows
private theorem box27719_14_gram108_run0_eq : (box27719_14_gram106_right.bind (run row27719Orientation.signs 23 0x604264b142314031b49043503250542043b942a7a486b365b165a2635263905386b164b15361b061506121606310)) = box27719_14_gram108_run0 := by decide +kernel

private theorem box27719_14_gram108_run : box27719_14_gram106_right.bind (run row27719Orientation.signs 23 0x604264b142314031b49043503250542043b942a7a486b365b165a2635263905386b164b15361b061506121606310) = box27719_14_gram108_run0 :=
  box27719_14_gram108_run0_eq

def box27719_14_gram108 : Tree 12 := .close 23 0x604264b142314031b49043503250542043b942a7a486b365b165a2635263905386b164b15361b061506121606310
private theorem box27719_14_gram108_checked : box27719_14_gram108.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram108_run (by decide +kernel)

def box27719_14_gram106 : Tree 12 := .split 11 0x84b16451b49054903250a3865261b061506121606310 1 6 (154138202082558) box27719_14_gram107 box27719_14_gram108
private theorem box27719_14_gram106_checked : box27719_14_gram106.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram106_run box27719_14_gram106_left_eq box27719_14_gram106_right_eq box27719_14_gram107_checked box27719_14_gram108_checked

private def box27719_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram105_right.bind (run row27719Orientation.signs 1 0x2160))).map Grid.toRows)
private def box27719_14_gram109_run0 : Option (Grid 12) := box27719_14_gram109_run0Rows.map Grid.ofRows
private theorem box27719_14_gram109_run0_eq : (box27719_14_gram105_right.bind (run row27719Orientation.signs 1 0x2160)) = box27719_14_gram109_run0 := by decide +kernel

private theorem box27719_14_gram109_run : box27719_14_gram105_right.bind (run row27719Orientation.signs 1 0x2160) = box27719_14_gram109_run0 :=
  box27719_14_gram109_run0_eq

private def box27719_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram109_run0 0 0 1 6 (154138202082558) false).map Grid.toRows)
private def box27719_14_gram109_left : Option (Grid 12) := box27719_14_gram109_leftRows.map Grid.ofRows
private theorem box27719_14_gram109_left_eq : splitChild? row27719Orientation.signs box27719_14_gram109_run0 0 0 1 6 (154138202082558) false = box27719_14_gram109_left := by decide +kernel

private def box27719_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram109_run0 0 0 1 6 (154138202082558) true).map Grid.toRows)
private def box27719_14_gram109_right : Option (Grid 12) := box27719_14_gram109_rightRows.map Grid.ofRows
private theorem box27719_14_gram109_right_eq : splitChild? row27719Orientation.signs box27719_14_gram109_run0 0 0 1 6 (154138202082558) true = box27719_14_gram109_right := by decide +kernel

private def box27719_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram109_left.bind (run row27719Orientation.signs 23 0x42a7a486a263a65386b184b164b142b1b2616431b4903250a386b1658163905343b1b36153615261b06150616310))).map Grid.toRows)
private def box27719_14_gram110_run0 : Option (Grid 12) := box27719_14_gram110_run0Rows.map Grid.ofRows
private theorem box27719_14_gram110_run0_eq : (box27719_14_gram109_left.bind (run row27719Orientation.signs 23 0x42a7a486a263a65386b184b164b142b1b2616431b4903250a386b1658163905343b1b36153615261b06150616310)) = box27719_14_gram110_run0 := by decide +kernel

private theorem box27719_14_gram110_run : box27719_14_gram109_left.bind (run row27719Orientation.signs 23 0x42a7a486a263a65386b184b164b142b1b2616431b4903250a386b1658163905343b1b36153615261b06150616310) = box27719_14_gram110_run0 :=
  box27719_14_gram110_run0_eq

def box27719_14_gram110 : Tree 12 := .close 23 0x42a7a486a263a65386b184b164b142b1b2616431b4903250a386b1658163905343b1b36153615261b06150616310
private theorem box27719_14_gram110_checked : box27719_14_gram110.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram110_run (by decide +kernel)

private def box27719_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram109_right.bind (run row27719Orientation.signs 18 0x642042a7a486a26386b184b164b164314231b49043503250a386b1655261b06150616310))).map Grid.toRows)
private def box27719_14_gram111_run0 : Option (Grid 12) := box27719_14_gram111_run0Rows.map Grid.ofRows
private theorem box27719_14_gram111_run0_eq : (box27719_14_gram109_right.bind (run row27719Orientation.signs 18 0x642042a7a486a26386b184b164b164314231b49043503250a386b1655261b06150616310)) = box27719_14_gram111_run0 := by decide +kernel

private theorem box27719_14_gram111_run : box27719_14_gram109_right.bind (run row27719Orientation.signs 18 0x642042a7a486a26386b184b164b164314231b49043503250a386b1655261b06150616310) = box27719_14_gram111_run0 :=
  box27719_14_gram111_run0_eq

def box27719_14_gram111 : Tree 12 := .close 18 0x642042a7a486a26386b184b164b164314231b49043503250a386b1655261b06150616310
private theorem box27719_14_gram111_checked : box27719_14_gram111.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram111_run (by decide +kernel)

def box27719_14_gram109 : Tree 12 := .split 1 0x2160 1 6 (154138202082558) box27719_14_gram110 box27719_14_gram111
private theorem box27719_14_gram109_checked : box27719_14_gram109.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram109_run box27719_14_gram109_left_eq box27719_14_gram109_right_eq box27719_14_gram110_checked box27719_14_gram111_checked

def box27719_14_gram105 : Tree 12 := .split 7 0x84b986b154b1b490b410b165b061 0 6 (198044980524768) box27719_14_gram106 box27719_14_gram109
private theorem box27719_14_gram105_checked : box27719_14_gram105.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram97_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram105_run box27719_14_gram105_left_eq box27719_14_gram105_right_eq box27719_14_gram106_checked box27719_14_gram109_checked

def box27719_14_gram97 : Tree 12 := .split 5 0x64b9b065965350616310 1 6 (143099958150569) box27719_14_gram98 box27719_14_gram105
private theorem box27719_14_gram97_checked : box27719_14_gram97.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram97_run box27719_14_gram97_left_eq box27719_14_gram97_right_eq box27719_14_gram98_checked box27719_14_gram105_checked

def box27719_14_gram89 : Tree 12 := .split 1 0xb165 0 6 (186760539307031) box27719_14_gram90 box27719_14_gram97
theorem box27719_14_gram89_checked : box27719_14_gram89.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram89_run box27719_14_gram89_left_eq box27719_14_gram89_right_eq box27719_14_gram90_checked box27719_14_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
