module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

/-! # Gram checks for row 27719 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_11_gram46_run : box27719_11_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_11_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_11_gram8_right

private def box27719_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram8_right 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27719_11_gram46_left : Option (Grid 12) := box27719_11_gram46_leftRows.map Grid.ofRows
private theorem box27719_11_gram46_left_eq : splitChild? row27719Orientation.signs box27719_11_gram8_right 0 0 0 6 (162539828117554) false = box27719_11_gram46_left := by decide +kernel

private def box27719_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram8_right 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27719_11_gram46_right : Option (Grid 12) := box27719_11_gram46_rightRows.map Grid.ofRows
private theorem box27719_11_gram46_right_eq : splitChild? row27719Orientation.signs box27719_11_gram8_right 0 0 0 6 (162539828117554) true = box27719_11_gram46_right := by decide +kernel

private theorem box27719_11_gram47_run : box27719_11_gram46_left.bind (run row27719Orientation.signs 0 0x0) = box27719_11_gram46_left :=
  run_from_zero row27719Orientation.signs 0 box27719_11_gram46_left

private def box27719_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram46_left 0 0 1 6 (163571857746970) false).map Grid.toRows)
private def box27719_11_gram47_left : Option (Grid 12) := box27719_11_gram47_leftRows.map Grid.ofRows
private theorem box27719_11_gram47_left_eq : splitChild? row27719Orientation.signs box27719_11_gram46_left 0 0 1 6 (163571857746970) false = box27719_11_gram47_left := by decide +kernel

private def box27719_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram46_left 0 0 1 6 (163571857746970) true).map Grid.toRows)
private def box27719_11_gram47_right : Option (Grid 12) := box27719_11_gram47_rightRows.map Grid.ofRows
private theorem box27719_11_gram47_right_eq : splitChild? row27719Orientation.signs box27719_11_gram46_left 0 0 1 6 (163571857746970) true = box27719_11_gram47_right := by decide +kernel

private def box27719_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram47_left.bind (run row27719Orientation.signs 8 0x84b9b49054b1b0615490b165b0655061))).map Grid.toRows)
private def box27719_11_gram48_run0 : Option (Grid 12) := box27719_11_gram48_run0Rows.map Grid.ofRows
private theorem box27719_11_gram48_run0_eq : (box27719_11_gram47_left.bind (run row27719Orientation.signs 8 0x84b9b49054b1b0615490b165b0655061)) = box27719_11_gram48_run0 := by decide +kernel

private theorem box27719_11_gram48_run : box27719_11_gram47_left.bind (run row27719Orientation.signs 8 0x84b9b49054b1b0615490b165b0655061) = box27719_11_gram48_run0 :=
  box27719_11_gram48_run0_eq

private def box27719_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram48_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27719_11_gram48_left : Option (Grid 12) := box27719_11_gram48_leftRows.map Grid.ofRows
private theorem box27719_11_gram48_left_eq : splitChild? row27719Orientation.signs box27719_11_gram48_run0 0 0 0 6 (139699185165478) false = box27719_11_gram48_left := by decide +kernel

private def box27719_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram48_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27719_11_gram48_right : Option (Grid 12) := box27719_11_gram48_rightRows.map Grid.ofRows
private theorem box27719_11_gram48_right_eq : splitChild? row27719Orientation.signs box27719_11_gram48_run0 0 0 0 6 (139699185165478) true = box27719_11_gram48_right := by decide +kernel

private def box27719_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram48_left.bind (run row27719Orientation.signs 8 0x3210a38664b164515490506121606310))).map Grid.toRows)
private def box27719_11_gram49_run0 : Option (Grid 12) := box27719_11_gram49_run0Rows.map Grid.ofRows
private theorem box27719_11_gram49_run0_eq : (box27719_11_gram48_left.bind (run row27719Orientation.signs 8 0x3210a38664b164515490506121606310)) = box27719_11_gram49_run0 := by decide +kernel

private theorem box27719_11_gram49_run : box27719_11_gram48_left.bind (run row27719Orientation.signs 8 0x3210a38664b164515490506121606310) = box27719_11_gram49_run0 :=
  box27719_11_gram49_run0_eq

private def box27719_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram49_run0 0 0 1 6 (141247229609602) false).map Grid.toRows)
private def box27719_11_gram49_left : Option (Grid 12) := box27719_11_gram49_leftRows.map Grid.ofRows
private theorem box27719_11_gram49_left_eq : splitChild? row27719Orientation.signs box27719_11_gram49_run0 0 0 1 6 (141247229609602) false = box27719_11_gram49_left := by decide +kernel

private def box27719_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram49_run0 0 0 1 6 (141247229609602) true).map Grid.toRows)
private def box27719_11_gram49_right : Option (Grid 12) := box27719_11_gram49_rightRows.map Grid.ofRows
private theorem box27719_11_gram49_right_eq : splitChild? row27719Orientation.signs box27719_11_gram49_run0 0 0 1 6 (141247229609602) true = box27719_11_gram49_right := by decide +kernel

private def box27719_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram49_left.bind (run row27719Orientation.signs 32 0xb064b0834062604264b142b1b46140316420431043b9b3a842a7a486ba65a26386b184b164b140b1ba61b0618061b321b49043503250a386b165a1655263a163a65340b1b2615261b061506121606310))).map Grid.toRows)
private def box27719_11_gram50_run0 : Option (Grid 12) := box27719_11_gram50_run0Rows.map Grid.ofRows
private theorem box27719_11_gram50_run0_eq : (box27719_11_gram49_left.bind (run row27719Orientation.signs 32 0xb064b0834062604264b142b1b46140316420431043b9b3a842a7a486ba65a26386b184b164b140b1ba61b0618061b321b49043503250a386b165a1655263a163a65340b1b2615261b061506121606310)) = box27719_11_gram50_run0 := by decide +kernel

private def box27719_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram50_run0.bind (run row27719Orientation.signs 8 0xb064b0834062604264b142b1b4614031))).map Grid.toRows)
private def box27719_11_gram50_run32 : Option (Grid 12) := box27719_11_gram50_run32Rows.map Grid.ofRows
private theorem box27719_11_gram50_run32_eq : (box27719_11_gram50_run0.bind (run row27719Orientation.signs 8 0xb064b0834062604264b142b1b4614031)) = box27719_11_gram50_run32 := by decide +kernel

private theorem box27719_11_gram50_run : box27719_11_gram49_left.bind (run row27719Orientation.signs 40 0xb064b0834062604264b142b1b46140316420431043b9b3a842a7a486ba65a26386b184b164b140b1ba61b0618061b321b49043503250a386b165a1655263a163a65340b1b2615261b061506121606310) = box27719_11_gram50_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0xb064b0834062604264b142b1b46140316420431043b9b3a842a7a486ba65a26386b184b164b140b1ba61b0618061b321b49043503250a386b165a1655263a163a65340b1b2615261b061506121606310 box27719_11_gram50_run0_eq (box27719_11_gram50_run32_eq)

def box27719_11_gram50 : Tree 12 := .close 40 0xb064b0834062604264b142b1b46140316420431043b9b3a842a7a486ba65a26386b184b164b140b1ba61b0618061b321b49043503250a386b165a1655263a163a65340b1b2615261b061506121606310
private theorem box27719_11_gram50_checked : box27719_11_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram50_run (by decide +kernel)

private def box27719_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram49_right.bind (run row27719Orientation.signs 19 0x642042a7a463a26364b140b1b061b4906420321042a7a386b165a463a263b061216064106310))).map Grid.toRows)
private def box27719_11_gram51_run0 : Option (Grid 12) := box27719_11_gram51_run0Rows.map Grid.ofRows
private theorem box27719_11_gram51_run0_eq : (box27719_11_gram49_right.bind (run row27719Orientation.signs 19 0x642042a7a463a26364b140b1b061b4906420321042a7a386b165a463a263b061216064106310)) = box27719_11_gram51_run0 := by decide +kernel

private theorem box27719_11_gram51_run : box27719_11_gram49_right.bind (run row27719Orientation.signs 19 0x642042a7a463a26364b140b1b061b4906420321042a7a386b165a463a263b061216064106310) = box27719_11_gram51_run0 :=
  box27719_11_gram51_run0_eq

def box27719_11_gram51 : Tree 12 := .close 19 0x642042a7a463a26364b140b1b061b4906420321042a7a386b165a463a263b061216064106310
private theorem box27719_11_gram51_checked : box27719_11_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram51_run (by decide +kernel)

def box27719_11_gram49 : Tree 12 := .split 8 0x3210a38664b164515490506121606310 1 6 (141247229609602) box27719_11_gram50 box27719_11_gram51
private theorem box27719_11_gram49_checked : box27719_11_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram49_run box27719_11_gram49_left_eq box27719_11_gram49_right_eq box27719_11_gram50_checked box27719_11_gram51_checked

private theorem box27719_11_gram52_run : box27719_11_gram48_right.bind (run row27719Orientation.signs 0 0x0) = box27719_11_gram48_right :=
  run_from_zero row27719Orientation.signs 0 box27719_11_gram48_right

private def box27719_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram48_right 0 0 1 6 (141247229609602) false).map Grid.toRows)
private def box27719_11_gram52_left : Option (Grid 12) := box27719_11_gram52_leftRows.map Grid.ofRows
private theorem box27719_11_gram52_left_eq : splitChild? row27719Orientation.signs box27719_11_gram48_right 0 0 1 6 (141247229609602) false = box27719_11_gram52_left := by decide +kernel

private def box27719_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram48_right 0 0 1 6 (141247229609602) true).map Grid.toRows)
private def box27719_11_gram52_right : Option (Grid 12) := box27719_11_gram52_rightRows.map Grid.ofRows
private theorem box27719_11_gram52_right_eq : splitChild? row27719Orientation.signs box27719_11_gram48_right 0 0 1 6 (141247229609602) true = box27719_11_gram52_right := by decide +kernel

private def box27719_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram52_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26386b184b164b1b4903250a386b1655261b0615061645121606310))).map Grid.toRows)
private def box27719_11_gram53_run0 : Option (Grid 12) := box27719_11_gram53_run0Rows.map Grid.ofRows
private theorem box27719_11_gram53_run0_eq : (box27719_11_gram52_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26386b184b164b1b4903250a386b1655261b0615061645121606310)) = box27719_11_gram53_run0 := by decide +kernel

private theorem box27719_11_gram53_run : box27719_11_gram52_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26386b184b164b1b4903250a386b1655261b0615061645121606310) = box27719_11_gram53_run0 :=
  box27719_11_gram53_run0_eq

def box27719_11_gram53 : Tree 12 := .close 17 0x642042a7a486a26386b184b164b1b4903250a386b1655261b0615061645121606310
private theorem box27719_11_gram53_checked : box27719_11_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram53_run (by decide +kernel)

private def box27719_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram52_right.bind (run row27719Orientation.signs 18 0xb461642042a7a486a26384b164b1b4903250a386b165b0655261b0615061645121606310))).map Grid.toRows)
private def box27719_11_gram54_run0 : Option (Grid 12) := box27719_11_gram54_run0Rows.map Grid.ofRows
private theorem box27719_11_gram54_run0_eq : (box27719_11_gram52_right.bind (run row27719Orientation.signs 18 0xb461642042a7a486a26384b164b1b4903250a386b165b0655261b0615061645121606310)) = box27719_11_gram54_run0 := by decide +kernel

private theorem box27719_11_gram54_run : box27719_11_gram52_right.bind (run row27719Orientation.signs 18 0xb461642042a7a486a26384b164b1b4903250a386b165b0655261b0615061645121606310) = box27719_11_gram54_run0 :=
  box27719_11_gram54_run0_eq

def box27719_11_gram54 : Tree 12 := .close 18 0xb461642042a7a486a26384b164b1b4903250a386b165b0655261b0615061645121606310
private theorem box27719_11_gram54_checked : box27719_11_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram54_run (by decide +kernel)

def box27719_11_gram52 : Tree 12 := .split 0 0x0 1 6 (141247229609602) box27719_11_gram53 box27719_11_gram54
private theorem box27719_11_gram52_checked : box27719_11_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram52_run box27719_11_gram52_left_eq box27719_11_gram52_right_eq box27719_11_gram53_checked box27719_11_gram54_checked

def box27719_11_gram48 : Tree 12 := .split 8 0x84b9b49054b1b0615490b165b0655061 0 6 (139699185165478) box27719_11_gram49 box27719_11_gram52
private theorem box27719_11_gram48_checked : box27719_11_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram48_run box27719_11_gram48_left_eq box27719_11_gram48_right_eq box27719_11_gram49_checked box27719_11_gram52_checked

private def box27719_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram47_right.bind (run row27719Orientation.signs 9 0x32102130321054b1b041b165b06550612160))).map Grid.toRows)
private def box27719_11_gram55_run0 : Option (Grid 12) := box27719_11_gram55_run0Rows.map Grid.ofRows
private theorem box27719_11_gram55_run0_eq : (box27719_11_gram47_right.bind (run row27719Orientation.signs 9 0x32102130321054b1b041b165b06550612160)) = box27719_11_gram55_run0 := by decide +kernel

private theorem box27719_11_gram55_run : box27719_11_gram47_right.bind (run row27719Orientation.signs 9 0x32102130321054b1b041b165b06550612160) = box27719_11_gram55_run0 :=
  box27719_11_gram55_run0_eq

private def box27719_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram55_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27719_11_gram55_left : Option (Grid 12) := box27719_11_gram55_leftRows.map Grid.ofRows
private theorem box27719_11_gram55_left_eq : splitChild? row27719Orientation.signs box27719_11_gram55_run0 0 0 0 6 (139699185165478) false = box27719_11_gram55_left := by decide +kernel

private def box27719_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram55_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27719_11_gram55_right : Option (Grid 12) := box27719_11_gram55_rightRows.map Grid.ofRows
private theorem box27719_11_gram55_right_eq : splitChild? row27719Orientation.signs box27719_11_gram55_run0 0 0 0 6 (139699185165478) true = box27719_11_gram55_right := by decide +kernel

private def box27719_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram55_left.bind (run row27719Orientation.signs 26 0x42a7a463a26342312130632064104310321064b943b9a386b365965340b153214350213063203210b06552635061216021306310))).map Grid.toRows)
private def box27719_11_gram56_run0 : Option (Grid 12) := box27719_11_gram56_run0Rows.map Grid.ofRows
private theorem box27719_11_gram56_run0_eq : (box27719_11_gram55_left.bind (run row27719Orientation.signs 26 0x42a7a463a26342312130632064104310321064b943b9a386b365965340b153214350213063203210b06552635061216021306310)) = box27719_11_gram56_run0 := by decide +kernel

private theorem box27719_11_gram56_run : box27719_11_gram55_left.bind (run row27719Orientation.signs 26 0x42a7a463a26342312130632064104310321064b943b9a386b365965340b153214350213063203210b06552635061216021306310) = box27719_11_gram56_run0 :=
  box27719_11_gram56_run0_eq

def box27719_11_gram56 : Tree 12 := .close 26 0x42a7a463a26342312130632064104310321064b943b9a386b365965340b153214350213063203210b06552635061216021306310
private theorem box27719_11_gram56_checked : box27719_11_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram56_run (by decide +kernel)

private def box27719_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram55_right.bind (run row27719Orientation.signs 11 0x53212130321021303210526321303210216021306310))).map Grid.toRows)
private def box27719_11_gram57_run0 : Option (Grid 12) := box27719_11_gram57_run0Rows.map Grid.ofRows
private theorem box27719_11_gram57_run0_eq : (box27719_11_gram55_right.bind (run row27719Orientation.signs 11 0x53212130321021303210526321303210216021306310)) = box27719_11_gram57_run0 := by decide +kernel

private theorem box27719_11_gram57_run : box27719_11_gram55_right.bind (run row27719Orientation.signs 11 0x53212130321021303210526321303210216021306310) = box27719_11_gram57_run0 :=
  box27719_11_gram57_run0_eq

private def box27719_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram57_run0 0 0 1 6 (185896485884338) false).map Grid.toRows)
private def box27719_11_gram57_left : Option (Grid 12) := box27719_11_gram57_leftRows.map Grid.ofRows
private theorem box27719_11_gram57_left_eq : splitChild? row27719Orientation.signs box27719_11_gram57_run0 0 0 1 6 (185896485884338) false = box27719_11_gram57_left := by decide +kernel

private def box27719_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram57_run0 0 0 1 6 (185896485884338) true).map Grid.toRows)
private def box27719_11_gram57_right : Option (Grid 12) := box27719_11_gram57_rightRows.map Grid.ofRows
private theorem box27719_11_gram57_right_eq : splitChild? row27719Orientation.signs box27719_11_gram57_run0 0 0 1 6 (185896485884338) true = box27719_11_gram57_right := by decide +kernel

private def box27719_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram57_left.bind (run row27719Orientation.signs 27 0x604264514231546021306420431042a7a463a26364b154b140b1b0616451b490435032505410a386b165b065526340b1b06150616310))).map Grid.toRows)
private def box27719_11_gram58_run0 : Option (Grid 12) := box27719_11_gram58_run0Rows.map Grid.ofRows
private theorem box27719_11_gram58_run0_eq : (box27719_11_gram57_left.bind (run row27719Orientation.signs 27 0x604264514231546021306420431042a7a463a26364b154b140b1b0616451b490435032505410a386b165b065526340b1b06150616310)) = box27719_11_gram58_run0 := by decide +kernel

private theorem box27719_11_gram58_run : box27719_11_gram57_left.bind (run row27719Orientation.signs 27 0x604264514231546021306420431042a7a463a26364b154b140b1b0616451b490435032505410a386b165b065526340b1b06150616310) = box27719_11_gram58_run0 :=
  box27719_11_gram58_run0_eq

def box27719_11_gram58 : Tree 12 := .close 27 0x604264514231546021306420431042a7a463a26364b154b140b1b0616451b490435032505410a386b165b065526340b1b06150616310
private theorem box27719_11_gram58_checked : box27719_11_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram58_run (by decide +kernel)

private def box27719_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram57_right.bind (run row27719Orientation.signs 32 0x43213250213043b942a7b365a463a2634352504264513250642054206320321042a7a386a463a263526354b140b1645153212130632054103210a386b165506121606310))).map Grid.toRows)
private def box27719_11_gram59_run0 : Option (Grid 12) := box27719_11_gram59_run0Rows.map Grid.ofRows
private theorem box27719_11_gram59_run0_eq : (box27719_11_gram57_right.bind (run row27719Orientation.signs 32 0x43213250213043b942a7b365a463a2634352504264513250642054206320321042a7a386a463a263526354b140b1645153212130632054103210a386b165506121606310)) = box27719_11_gram59_run0 := by decide +kernel

private def box27719_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram59_run0.bind (run row27719Orientation.signs 2 0x43213250))).map Grid.toRows)
private def box27719_11_gram59_run32 : Option (Grid 12) := box27719_11_gram59_run32Rows.map Grid.ofRows
private theorem box27719_11_gram59_run32_eq : (box27719_11_gram59_run0.bind (run row27719Orientation.signs 2 0x43213250)) = box27719_11_gram59_run32 := by decide +kernel

private theorem box27719_11_gram59_run : box27719_11_gram57_right.bind (run row27719Orientation.signs 34 0x43213250213043b942a7b365a463a2634352504264513250642054206320321042a7a386a463a263526354b140b1645153212130632054103210a386b165506121606310) = box27719_11_gram59_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x43213250213043b942a7b365a463a2634352504264513250642054206320321042a7a386a463a263526354b140b1645153212130632054103210a386b165506121606310 box27719_11_gram59_run0_eq (box27719_11_gram59_run32_eq)

def box27719_11_gram59 : Tree 12 := .close 34 0x43213250213043b942a7b365a463a2634352504264513250642054206320321042a7a386a463a263526354b140b1645153212130632054103210a386b165506121606310
private theorem box27719_11_gram59_checked : box27719_11_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram59_run (by decide +kernel)

def box27719_11_gram57 : Tree 12 := .split 11 0x53212130321021303210526321303210216021306310 1 6 (185896485884338) box27719_11_gram58 box27719_11_gram59
private theorem box27719_11_gram57_checked : box27719_11_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram57_run box27719_11_gram57_left_eq box27719_11_gram57_right_eq box27719_11_gram58_checked box27719_11_gram59_checked

def box27719_11_gram55 : Tree 12 := .split 9 0x32102130321054b1b041b165b06550612160 0 6 (139699185165478) box27719_11_gram56 box27719_11_gram57
private theorem box27719_11_gram55_checked : box27719_11_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram55_run box27719_11_gram55_left_eq box27719_11_gram55_right_eq box27719_11_gram56_checked box27719_11_gram57_checked

def box27719_11_gram47 : Tree 12 := .split 0 0x0 1 6 (163571857746970) box27719_11_gram48 box27719_11_gram55
private theorem box27719_11_gram47_checked : box27719_11_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram47_run box27719_11_gram47_left_eq box27719_11_gram47_right_eq box27719_11_gram48_checked box27719_11_gram55_checked

private theorem box27719_11_gram60_run : box27719_11_gram46_right.bind (run row27719Orientation.signs 0 0x0) = box27719_11_gram46_right :=
  run_from_zero row27719Orientation.signs 0 box27719_11_gram46_right

private def box27719_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram46_right 0 0 1 6 (163571857746970) false).map Grid.toRows)
private def box27719_11_gram60_left : Option (Grid 12) := box27719_11_gram60_leftRows.map Grid.ofRows
private theorem box27719_11_gram60_left_eq : splitChild? row27719Orientation.signs box27719_11_gram46_right 0 0 1 6 (163571857746970) false = box27719_11_gram60_left := by decide +kernel

private def box27719_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram46_right 0 0 1 6 (163571857746970) true).map Grid.toRows)
private def box27719_11_gram60_right : Option (Grid 12) := box27719_11_gram60_rightRows.map Grid.ofRows
private theorem box27719_11_gram60_right_eq : splitChild? row27719Orientation.signs box27719_11_gram46_right 0 0 1 6 (163571857746970) true = box27719_11_gram60_right := by decide +kernel

private def box27719_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram60_left.bind (run row27719Orientation.signs 2 0x54b1b165))).map Grid.toRows)
private def box27719_11_gram61_run0 : Option (Grid 12) := box27719_11_gram61_run0Rows.map Grid.ofRows
private theorem box27719_11_gram61_run0_eq : (box27719_11_gram60_left.bind (run row27719Orientation.signs 2 0x54b1b165)) = box27719_11_gram61_run0 := by decide +kernel

private theorem box27719_11_gram61_run : box27719_11_gram60_left.bind (run row27719Orientation.signs 2 0x54b1b165) = box27719_11_gram61_run0 :=
  box27719_11_gram61_run0_eq

private def box27719_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram61_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27719_11_gram61_left : Option (Grid 12) := box27719_11_gram61_leftRows.map Grid.ofRows
private theorem box27719_11_gram61_left_eq : splitChild? row27719Orientation.signs box27719_11_gram61_run0 0 0 0 6 (185380471069630) false = box27719_11_gram61_left := by decide +kernel

private def box27719_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram61_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27719_11_gram61_right : Option (Grid 12) := box27719_11_gram61_rightRows.map Grid.ofRows
private theorem box27719_11_gram61_right_eq : splitChild? row27719Orientation.signs box27719_11_gram61_run0 0 0 0 6 (185380471069630) true = box27719_11_gram61_right := by decide +kernel

private def box27719_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram61_left.bind (run row27719Orientation.signs 2 0xb0652160))).map Grid.toRows)
private def box27719_11_gram62_run0 : Option (Grid 12) := box27719_11_gram62_run0Rows.map Grid.ofRows
private theorem box27719_11_gram62_run0_eq : (box27719_11_gram61_left.bind (run row27719Orientation.signs 2 0xb0652160)) = box27719_11_gram62_run0 := by decide +kernel

private theorem box27719_11_gram62_run : box27719_11_gram61_left.bind (run row27719Orientation.signs 2 0xb0652160) = box27719_11_gram62_run0 :=
  box27719_11_gram62_run0_eq

private def box27719_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram62_run0 0 0 1 6 (141247229609602) false).map Grid.toRows)
private def box27719_11_gram62_left : Option (Grid 12) := box27719_11_gram62_leftRows.map Grid.ofRows
private theorem box27719_11_gram62_left_eq : splitChild? row27719Orientation.signs box27719_11_gram62_run0 0 0 1 6 (141247229609602) false = box27719_11_gram62_left := by decide +kernel

private def box27719_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram62_run0 0 0 1 6 (141247229609602) true).map Grid.toRows)
private def box27719_11_gram62_right : Option (Grid 12) := box27719_11_gram62_rightRows.map Grid.ofRows
private theorem box27719_11_gram62_right_eq : splitChild? row27719Orientation.signs box27719_11_gram62_run0 0 0 1 6 (141247229609602) true = box27719_11_gram62_right := by decide +kernel

private def box27719_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram62_left.bind (run row27719Orientation.signs 23 0x642042a7a486a26384b164b142b1b49084b9a38686b1b0616451b49054903250b165b2615261b061506121606310))).map Grid.toRows)
private def box27719_11_gram63_run0 : Option (Grid 12) := box27719_11_gram63_run0Rows.map Grid.ofRows
private theorem box27719_11_gram63_run0_eq : (box27719_11_gram62_left.bind (run row27719Orientation.signs 23 0x642042a7a486a26384b164b142b1b49084b9a38686b1b0616451b49054903250b165b2615261b061506121606310)) = box27719_11_gram63_run0 := by decide +kernel

private theorem box27719_11_gram63_run : box27719_11_gram62_left.bind (run row27719Orientation.signs 23 0x642042a7a486a26384b164b142b1b49084b9a38686b1b0616451b49054903250b165b2615261b061506121606310) = box27719_11_gram63_run0 :=
  box27719_11_gram63_run0_eq

def box27719_11_gram63 : Tree 12 := .close 23 0x642042a7a486a26384b164b142b1b49084b9a38686b1b0616451b49054903250b165b2615261b061506121606310
private theorem box27719_11_gram63_checked : box27719_11_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram63_run (by decide +kernel)

private def box27719_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram62_right.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310))).map Grid.toRows)
private def box27719_11_gram64_run0 : Option (Grid 12) := box27719_11_gram64_run0Rows.map Grid.ofRows
private theorem box27719_11_gram64_run0_eq : (box27719_11_gram62_right.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310)) = box27719_11_gram64_run0 := by decide +kernel

private theorem box27719_11_gram64_run : box27719_11_gram62_right.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310) = box27719_11_gram64_run0 :=
  box27719_11_gram64_run0_eq

def box27719_11_gram64 : Tree 12 := .close 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310
private theorem box27719_11_gram64_checked : box27719_11_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram64_run (by decide +kernel)

def box27719_11_gram62 : Tree 12 := .split 2 0xb0652160 1 6 (141247229609602) box27719_11_gram63 box27719_11_gram64
private theorem box27719_11_gram62_checked : box27719_11_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram62_run box27719_11_gram62_left_eq box27719_11_gram62_right_eq box27719_11_gram63_checked box27719_11_gram64_checked

private def box27719_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram61_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_11_gram65_run0 : Option (Grid 12) := box27719_11_gram65_run0Rows.map Grid.ofRows
private theorem box27719_11_gram65_run0_eq : (box27719_11_gram61_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_11_gram65_run0 := by decide +kernel

private theorem box27719_11_gram65_run : box27719_11_gram61_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_11_gram65_run0 :=
  box27719_11_gram65_run0_eq

private def box27719_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram65_run0 0 0 1 6 (141247229609602) false).map Grid.toRows)
private def box27719_11_gram65_left : Option (Grid 12) := box27719_11_gram65_leftRows.map Grid.ofRows
private theorem box27719_11_gram65_left_eq : splitChild? row27719Orientation.signs box27719_11_gram65_run0 0 0 1 6 (141247229609602) false = box27719_11_gram65_left := by decide +kernel

private def box27719_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram65_run0 0 0 1 6 (141247229609602) true).map Grid.toRows)
private def box27719_11_gram65_right : Option (Grid 12) := box27719_11_gram65_rightRows.map Grid.ofRows
private theorem box27719_11_gram65_right_eq : splitChild? row27719Orientation.signs box27719_11_gram65_run0 0 0 1 6 (141247229609602) true = box27719_11_gram65_right := by decide +kernel

private def box27719_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram65_left.bind (run row27719Orientation.signs 18 0xa48684b164b16451b49084b9a38686b1b061b4905490b4103210b165b061506121606310))).map Grid.toRows)
private def box27719_11_gram66_run0 : Option (Grid 12) := box27719_11_gram66_run0Rows.map Grid.ofRows
private theorem box27719_11_gram66_run0_eq : (box27719_11_gram65_left.bind (run row27719Orientation.signs 18 0xa48684b164b16451b49084b9a38686b1b061b4905490b4103210b165b061506121606310)) = box27719_11_gram66_run0 := by decide +kernel

private theorem box27719_11_gram66_run : box27719_11_gram65_left.bind (run row27719Orientation.signs 18 0xa48684b164b16451b49084b9a38686b1b061b4905490b4103210b165b061506121606310) = box27719_11_gram66_run0 :=
  box27719_11_gram66_run0_eq

private def box27719_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram66_run0 0 0 0 6 (196800792545668) false).map Grid.toRows)
private def box27719_11_gram66_left : Option (Grid 12) := box27719_11_gram66_leftRows.map Grid.ofRows
private theorem box27719_11_gram66_left_eq : splitChild? row27719Orientation.signs box27719_11_gram66_run0 0 0 0 6 (196800792545668) false = box27719_11_gram66_left := by decide +kernel

private def box27719_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram66_run0 0 0 0 6 (196800792545668) true).map Grid.toRows)
private def box27719_11_gram66_right : Option (Grid 12) := box27719_11_gram66_rightRows.map Grid.ofRows
private theorem box27719_11_gram66_right_eq : splitChild? row27719Orientation.signs box27719_11_gram66_run0 0 0 0 6 (196800792545668) true = box27719_11_gram66_right := by decide +kernel

private def box27719_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram66_left.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b1b421b490325042a7a386a263b2615261b061506121606310))).map Grid.toRows)
private def box27719_11_gram67_run0 : Option (Grid 12) := box27719_11_gram67_run0Rows.map Grid.ofRows
private theorem box27719_11_gram67_run0_eq : (box27719_11_gram66_left.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b1b421b490325042a7a386a263b2615261b061506121606310)) = box27719_11_gram67_run0 := by decide +kernel

private theorem box27719_11_gram67_run : box27719_11_gram66_left.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b1b421b490325042a7a386a263b2615261b061506121606310) = box27719_11_gram67_run0 :=
  box27719_11_gram67_run0_eq

def box27719_11_gram67 : Tree 12 := .close 18 0x42a7a486a26384b164b142b1b421b490325042a7a386a263b2615261b061506121606310
private theorem box27719_11_gram67_checked : box27719_11_gram67.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram67_run (by decide +kernel)

private def box27719_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram66_right.bind (run row27719Orientation.signs 25 0x432121b0b24043b942a743a6a486a263a47284b164b142b1b241b421b490321042a7a386b365a2638163b261b06121606310))).map Grid.toRows)
private def box27719_11_gram68_run0 : Option (Grid 12) := box27719_11_gram68_run0Rows.map Grid.ofRows
private theorem box27719_11_gram68_run0_eq : (box27719_11_gram66_right.bind (run row27719Orientation.signs 25 0x432121b0b24043b942a743a6a486a263a47284b164b142b1b241b421b490321042a7a386b365a2638163b261b06121606310)) = box27719_11_gram68_run0 := by decide +kernel

private theorem box27719_11_gram68_run : box27719_11_gram66_right.bind (run row27719Orientation.signs 25 0x432121b0b24043b942a743a6a486a263a47284b164b142b1b241b421b490321042a7a386b365a2638163b261b06121606310) = box27719_11_gram68_run0 :=
  box27719_11_gram68_run0_eq

def box27719_11_gram68 : Tree 12 := .close 25 0x432121b0b24043b942a743a6a486a263a47284b164b142b1b241b421b490321042a7a386b365a2638163b261b06121606310
private theorem box27719_11_gram68_checked : box27719_11_gram68.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram68_run (by decide +kernel)

def box27719_11_gram66 : Tree 12 := .split 18 0xa48684b164b16451b49084b9a38686b1b061b4905490b4103210b165b061506121606310 0 6 (196800792545668) box27719_11_gram67 box27719_11_gram68
private theorem box27719_11_gram66_checked : box27719_11_gram66.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram66_run box27719_11_gram66_left_eq box27719_11_gram66_right_eq box27719_11_gram67_checked box27719_11_gram68_checked

private def box27719_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram65_right.bind (run row27719Orientation.signs 19 0xa48684b164b1b49084b9a38686b1b0616451b49054903250b410b1655261b061506121606310))).map Grid.toRows)
private def box27719_11_gram69_run0 : Option (Grid 12) := box27719_11_gram69_run0Rows.map Grid.ofRows
private theorem box27719_11_gram69_run0_eq : (box27719_11_gram65_right.bind (run row27719Orientation.signs 19 0xa48684b164b1b49084b9a38686b1b0616451b49054903250b410b1655261b061506121606310)) = box27719_11_gram69_run0 := by decide +kernel

private theorem box27719_11_gram69_run : box27719_11_gram65_right.bind (run row27719Orientation.signs 19 0xa48684b164b1b49084b9a38686b1b0616451b49054903250b410b1655261b061506121606310) = box27719_11_gram69_run0 :=
  box27719_11_gram69_run0_eq

private def box27719_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram69_run0 0 0 0 6 (196800792545668) false).map Grid.toRows)
private def box27719_11_gram69_left : Option (Grid 12) := box27719_11_gram69_leftRows.map Grid.ofRows
private theorem box27719_11_gram69_left_eq : splitChild? row27719Orientation.signs box27719_11_gram69_run0 0 0 0 6 (196800792545668) false = box27719_11_gram69_left := by decide +kernel

private def box27719_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram69_run0 0 0 0 6 (196800792545668) true).map Grid.toRows)
private def box27719_11_gram69_right : Option (Grid 12) := box27719_11_gram69_rightRows.map Grid.ofRows
private theorem box27719_11_gram69_right_eq : splitChild? row27719Orientation.signs box27719_11_gram69_run0 0 0 0 6 (196800792545668) true = box27719_11_gram69_right := by decide +kernel

private def box27719_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram69_left.bind (run row27719Orientation.signs 12 0x642042a7a486a26384b164b142b1b4903250b261b0615061))).map Grid.toRows)
private def box27719_11_gram70_run0 : Option (Grid 12) := box27719_11_gram70_run0Rows.map Grid.ofRows
private theorem box27719_11_gram70_run0_eq : (box27719_11_gram69_left.bind (run row27719Orientation.signs 12 0x642042a7a486a26384b164b142b1b4903250b261b0615061)) = box27719_11_gram70_run0 := by decide +kernel

private theorem box27719_11_gram70_run : box27719_11_gram69_left.bind (run row27719Orientation.signs 12 0x642042a7a486a26384b164b142b1b4903250b261b0615061) = box27719_11_gram70_run0 :=
  box27719_11_gram70_run0_eq

def box27719_11_gram70 : Tree 12 := .close 12 0x642042a7a486a26384b164b142b1b4903250b261b0615061
private theorem box27719_11_gram70_checked : box27719_11_gram70.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram70_run (by decide +kernel)

private def box27719_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram69_right.bind (run row27719Orientation.signs 15 0x431043b940b243b1b241b421b49042a7b365a26342b1b261b06121606310))).map Grid.toRows)
private def box27719_11_gram71_run0 : Option (Grid 12) := box27719_11_gram71_run0Rows.map Grid.ofRows
private theorem box27719_11_gram71_run0_eq : (box27719_11_gram69_right.bind (run row27719Orientation.signs 15 0x431043b940b243b1b241b421b49042a7b365a26342b1b261b06121606310)) = box27719_11_gram71_run0 := by decide +kernel

private theorem box27719_11_gram71_run : box27719_11_gram69_right.bind (run row27719Orientation.signs 15 0x431043b940b243b1b241b421b49042a7b365a26342b1b261b06121606310) = box27719_11_gram71_run0 :=
  box27719_11_gram71_run0_eq

def box27719_11_gram71 : Tree 12 := .close 15 0x431043b940b243b1b241b421b49042a7b365a26342b1b261b06121606310
private theorem box27719_11_gram71_checked : box27719_11_gram71.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram71_run (by decide +kernel)

def box27719_11_gram69 : Tree 12 := .split 19 0xa48684b164b1b49084b9a38686b1b0616451b49054903250b410b1655261b061506121606310 0 6 (196800792545668) box27719_11_gram70 box27719_11_gram71
private theorem box27719_11_gram69_checked : box27719_11_gram69.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram69_run box27719_11_gram69_left_eq box27719_11_gram69_right_eq box27719_11_gram70_checked box27719_11_gram71_checked

def box27719_11_gram65 : Tree 12 := .split 2 0xb0655061 1 6 (141247229609602) box27719_11_gram66 box27719_11_gram69
private theorem box27719_11_gram65_checked : box27719_11_gram65.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram65_run box27719_11_gram65_left_eq box27719_11_gram65_right_eq box27719_11_gram66_checked box27719_11_gram69_checked

def box27719_11_gram61 : Tree 12 := .split 2 0x54b1b165 0 6 (185380471069630) box27719_11_gram62 box27719_11_gram65
private theorem box27719_11_gram61_checked : box27719_11_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram61_run box27719_11_gram61_left_eq box27719_11_gram61_right_eq box27719_11_gram62_checked box27719_11_gram65_checked

private def box27719_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram60_right.bind (run row27719Orientation.signs 4 0xba53b041b1655061))).map Grid.toRows)
private def box27719_11_gram72_run0 : Option (Grid 12) := box27719_11_gram72_run0Rows.map Grid.ofRows
private theorem box27719_11_gram72_run0_eq : (box27719_11_gram60_right.bind (run row27719Orientation.signs 4 0xba53b041b1655061)) = box27719_11_gram72_run0 := by decide +kernel

private theorem box27719_11_gram72_run : box27719_11_gram60_right.bind (run row27719Orientation.signs 4 0xba53b041b1655061) = box27719_11_gram72_run0 :=
  box27719_11_gram72_run0_eq

private def box27719_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram72_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27719_11_gram72_left : Option (Grid 12) := box27719_11_gram72_leftRows.map Grid.ofRows
private theorem box27719_11_gram72_left_eq : splitChild? row27719Orientation.signs box27719_11_gram72_run0 0 0 0 6 (185380471069630) false = box27719_11_gram72_left := by decide +kernel

private def box27719_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram72_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27719_11_gram72_right : Option (Grid 12) := box27719_11_gram72_rightRows.map Grid.ofRows
private theorem box27719_11_gram72_right_eq : splitChild? row27719Orientation.signs box27719_11_gram72_run0 0 0 0 6 (185380471069630) true = box27719_11_gram72_right := by decide +kernel

private def box27719_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram72_left.bind (run row27719Orientation.signs 5 0x325052603210b0655061))).map Grid.toRows)
private def box27719_11_gram73_run0 : Option (Grid 12) := box27719_11_gram73_run0Rows.map Grid.ofRows
private theorem box27719_11_gram73_run0_eq : (box27719_11_gram72_left.bind (run row27719Orientation.signs 5 0x325052603210b0655061)) = box27719_11_gram73_run0 := by decide +kernel

private theorem box27719_11_gram73_run : box27719_11_gram72_left.bind (run row27719Orientation.signs 5 0x325052603210b0655061) = box27719_11_gram73_run0 :=
  box27719_11_gram73_run0_eq

private def box27719_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram73_run0 0 0 1 6 (185896485884338) false).map Grid.toRows)
private def box27719_11_gram73_left : Option (Grid 12) := box27719_11_gram73_leftRows.map Grid.ofRows
private theorem box27719_11_gram73_left_eq : splitChild? row27719Orientation.signs box27719_11_gram73_run0 0 0 1 6 (185896485884338) false = box27719_11_gram73_left := by decide +kernel

private def box27719_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram73_run0 0 0 1 6 (185896485884338) true).map Grid.toRows)
private def box27719_11_gram73_right : Option (Grid 12) := box27719_11_gram73_rightRows.map Grid.ofRows
private theorem box27719_11_gram73_right_eq : splitChild? row27719Orientation.signs box27719_11_gram73_run0 0 0 1 6 (185896485884338) true = box27719_11_gram73_right := by decide +kernel

private def box27719_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram73_left.bind (run row27719Orientation.signs 32 0x642042a7a48684634062642042a7a463642042a7a486a26384b164b14231b4904350325084b9526354b140b1b0616451b49054903250a386b1655263b061506121606310))).map Grid.toRows)
private def box27719_11_gram74_run0 : Option (Grid 12) := box27719_11_gram74_run0Rows.map Grid.ofRows
private theorem box27719_11_gram74_run0_eq : (box27719_11_gram73_left.bind (run row27719Orientation.signs 32 0x642042a7a48684634062642042a7a463642042a7a486a26384b164b14231b4904350325084b9526354b140b1b0616451b49054903250a386b1655263b061506121606310)) = box27719_11_gram74_run0 := by decide +kernel

private def box27719_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram74_run0.bind (run row27719Orientation.signs 2 0x642042a7))).map Grid.toRows)
private def box27719_11_gram74_run32 : Option (Grid 12) := box27719_11_gram74_run32Rows.map Grid.ofRows
private theorem box27719_11_gram74_run32_eq : (box27719_11_gram74_run0.bind (run row27719Orientation.signs 2 0x642042a7)) = box27719_11_gram74_run32 := by decide +kernel

private theorem box27719_11_gram74_run : box27719_11_gram73_left.bind (run row27719Orientation.signs 34 0x642042a7a48684634062642042a7a463642042a7a486a26384b164b14231b4904350325084b9526354b140b1b0616451b49054903250a386b1655263b061506121606310) = box27719_11_gram74_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x642042a7a48684634062642042a7a463642042a7a486a26384b164b14231b4904350325084b9526354b140b1b0616451b49054903250a386b1655263b061506121606310 box27719_11_gram74_run0_eq (box27719_11_gram74_run32_eq)

def box27719_11_gram74 : Tree 12 := .close 34 0x642042a7a48684634062642042a7a463642042a7a486a26384b164b14231b4904350325084b9526354b140b1b0616451b49054903250a386b1655263b061506121606310
private theorem box27719_11_gram74_checked : box27719_11_gram74.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram74_run (by decide +kernel)

private def box27719_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram73_right.bind (run row27719Orientation.signs 10 0x435021303250526354b13210b165506121606310))).map Grid.toRows)
private def box27719_11_gram75_run0 : Option (Grid 12) := box27719_11_gram75_run0Rows.map Grid.ofRows
private theorem box27719_11_gram75_run0_eq : (box27719_11_gram73_right.bind (run row27719Orientation.signs 10 0x435021303250526354b13210b165506121606310)) = box27719_11_gram75_run0 := by decide +kernel

private theorem box27719_11_gram75_run : box27719_11_gram73_right.bind (run row27719Orientation.signs 10 0x435021303250526354b13210b165506121606310) = box27719_11_gram75_run0 :=
  box27719_11_gram75_run0_eq

private def box27719_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram75_run0 0 0 0 6 (173960149593592) false).map Grid.toRows)
private def box27719_11_gram75_left : Option (Grid 12) := box27719_11_gram75_leftRows.map Grid.ofRows
private theorem box27719_11_gram75_left_eq : splitChild? row27719Orientation.signs box27719_11_gram75_run0 0 0 0 6 (173960149593592) false = box27719_11_gram75_left := by decide +kernel

private def box27719_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram75_run0 0 0 0 6 (173960149593592) true).map Grid.toRows)
private def box27719_11_gram75_right : Option (Grid 12) := box27719_11_gram75_rightRows.map Grid.ofRows
private theorem box27719_11_gram75_right_eq : splitChild? row27719Orientation.signs box27719_11_gram75_run0 0 0 0 6 (173960149593592) true = box27719_11_gram75_right := by decide +kernel

private def box27719_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram75_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263406243526451425132506420542042a7a463a2635263506264515321325021306410541043103210a386526340b1b0615061532121606310))).map Grid.toRows)
private def box27719_11_gram76_run0 : Option (Grid 12) := box27719_11_gram76_run0Rows.map Grid.ofRows
private theorem box27719_11_gram76_run0_eq : (box27719_11_gram75_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263406243526451425132506420542042a7a463a2635263506264515321325021306410541043103210a386526340b1b0615061532121606310)) = box27719_11_gram76_run0 := by decide +kernel

private theorem box27719_11_gram76_run : box27719_11_gram75_left.bind (run row27719Orientation.signs 32 0x642042a7a463a263406243526451425132506420542042a7a463a2635263506264515321325021306410541043103210a386526340b1b0615061532121606310) = box27719_11_gram76_run0 :=
  box27719_11_gram76_run0_eq

def box27719_11_gram76 : Tree 12 := .close 32 0x642042a7a463a263406243526451425132506420542042a7a463a2635263506264515321325021306410541043103210a386526340b1b0615061532121606310
private theorem box27719_11_gram76_checked : box27719_11_gram76.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram76_run (by decide +kernel)

private def box27719_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram75_right.bind (run row27719Orientation.signs 5 0x32505410a38650626310))).map Grid.toRows)
private def box27719_11_gram77_run0 : Option (Grid 12) := box27719_11_gram77_run0Rows.map Grid.ofRows
private theorem box27719_11_gram77_run0_eq : (box27719_11_gram75_right.bind (run row27719Orientation.signs 5 0x32505410a38650626310)) = box27719_11_gram77_run0 := by decide +kernel

private theorem box27719_11_gram77_run : box27719_11_gram75_right.bind (run row27719Orientation.signs 5 0x32505410a38650626310) = box27719_11_gram77_run0 :=
  box27719_11_gram77_run0_eq

private def box27719_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram77_run0 0 0 1 6 (197058799953022) false).map Grid.toRows)
private def box27719_11_gram77_left : Option (Grid 12) := box27719_11_gram77_leftRows.map Grid.ofRows
private theorem box27719_11_gram77_left_eq : splitChild? row27719Orientation.signs box27719_11_gram77_run0 0 0 1 6 (197058799953022) false = box27719_11_gram77_left := by decide +kernel

private def box27719_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram77_run0 0 0 1 6 (197058799953022) true).map Grid.toRows)
private def box27719_11_gram77_right : Option (Grid 12) := box27719_11_gram77_rightRows.map Grid.ofRows
private theorem box27719_11_gram77_right_eq : splitChild? row27719Orientation.signs box27719_11_gram77_run0 0 0 1 6 (197058799953022) true = box27719_11_gram77_right := by decide +kernel

private def box27719_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram77_left.bind (run row27719Orientation.signs 14 0x604264514031542043b942a7b365a463a26352636451532121606310))).map Grid.toRows)
private def box27719_11_gram78_run0 : Option (Grid 12) := box27719_11_gram78_run0Rows.map Grid.ofRows
private theorem box27719_11_gram78_run0_eq : (box27719_11_gram77_left.bind (run row27719Orientation.signs 14 0x604264514031542043b942a7b365a463a26352636451532121606310)) = box27719_11_gram78_run0 := by decide +kernel

private theorem box27719_11_gram78_run : box27719_11_gram77_left.bind (run row27719Orientation.signs 14 0x604264514031542043b942a7b365a463a26352636451532121606310) = box27719_11_gram78_run0 :=
  box27719_11_gram78_run0_eq

def box27719_11_gram78 : Tree 12 := .close 14 0x604264514031542043b942a7b365a463a26352636451532121606310
private theorem box27719_11_gram78_checked : box27719_11_gram78.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram78_run (by decide +kernel)

private def box27719_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram77_right.bind (run row27719Orientation.signs 23 0x642042a7a463a2534062435264514251534164205420321042a7a3862165a463a263526350616451532121606310))).map Grid.toRows)
private def box27719_11_gram79_run0 : Option (Grid 12) := box27719_11_gram79_run0Rows.map Grid.ofRows
private theorem box27719_11_gram79_run0_eq : (box27719_11_gram77_right.bind (run row27719Orientation.signs 23 0x642042a7a463a2534062435264514251534164205420321042a7a3862165a463a263526350616451532121606310)) = box27719_11_gram79_run0 := by decide +kernel

private theorem box27719_11_gram79_run : box27719_11_gram77_right.bind (run row27719Orientation.signs 23 0x642042a7a463a2534062435264514251534164205420321042a7a3862165a463a263526350616451532121606310) = box27719_11_gram79_run0 :=
  box27719_11_gram79_run0_eq

def box27719_11_gram79 : Tree 12 := .close 23 0x642042a7a463a2534062435264514251534164205420321042a7a3862165a463a263526350616451532121606310
private theorem box27719_11_gram79_checked : box27719_11_gram79.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram79_run (by decide +kernel)

def box27719_11_gram77 : Tree 12 := .split 5 0x32505410a38650626310 1 6 (197058799953022) box27719_11_gram78 box27719_11_gram79
private theorem box27719_11_gram77_checked : box27719_11_gram77.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram75_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram77_run box27719_11_gram77_left_eq box27719_11_gram77_right_eq box27719_11_gram78_checked box27719_11_gram79_checked

def box27719_11_gram75 : Tree 12 := .split 10 0x435021303250526354b13210b165506121606310 0 6 (173960149593592) box27719_11_gram76 box27719_11_gram77
private theorem box27719_11_gram75_checked : box27719_11_gram75.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram75_run box27719_11_gram75_left_eq box27719_11_gram75_right_eq box27719_11_gram76_checked box27719_11_gram77_checked

def box27719_11_gram73 : Tree 12 := .split 5 0x325052603210b0655061 1 6 (185896485884338) box27719_11_gram74 box27719_11_gram75
private theorem box27719_11_gram73_checked : box27719_11_gram73.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram73_run box27719_11_gram73_left_eq box27719_11_gram73_right_eq box27719_11_gram74_checked box27719_11_gram75_checked

private def box27719_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram72_right.bind (run row27719Orientation.signs 4 0x5260a3b8b3656310))).map Grid.toRows)
private def box27719_11_gram80_run0 : Option (Grid 12) := box27719_11_gram80_run0Rows.map Grid.ofRows
private theorem box27719_11_gram80_run0_eq : (box27719_11_gram72_right.bind (run row27719Orientation.signs 4 0x5260a3b8b3656310)) = box27719_11_gram80_run0 := by decide +kernel

private theorem box27719_11_gram80_run : box27719_11_gram72_right.bind (run row27719Orientation.signs 4 0x5260a3b8b3656310) = box27719_11_gram80_run0 :=
  box27719_11_gram80_run0_eq

private def box27719_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram80_run0 0 0 1 6 (185896485884338) false).map Grid.toRows)
private def box27719_11_gram80_left : Option (Grid 12) := box27719_11_gram80_leftRows.map Grid.ofRows
private theorem box27719_11_gram80_left_eq : splitChild? row27719Orientation.signs box27719_11_gram80_run0 0 0 1 6 (185896485884338) false = box27719_11_gram80_left := by decide +kernel

private def box27719_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram80_run0 0 0 1 6 (185896485884338) true).map Grid.toRows)
private def box27719_11_gram80_right : Option (Grid 12) := box27719_11_gram80_rightRows.map Grid.ofRows
private theorem box27719_11_gram80_right_eq : splitChild? row27719Orientation.signs box27719_11_gram80_run0 0 0 1 6 (185896485884338) true = box27719_11_gram80_right := by decide +kernel

private def box27719_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram80_left.bind (run row27719Orientation.signs 18 0x3250526350625321216552633250526354b1b451645154903210b165b065506121606310))).map Grid.toRows)
private def box27719_11_gram81_run0 : Option (Grid 12) := box27719_11_gram81_run0Rows.map Grid.ofRows
private theorem box27719_11_gram81_run0_eq : (box27719_11_gram80_left.bind (run row27719Orientation.signs 18 0x3250526350625321216552633250526354b1b451645154903210b165b065506121606310)) = box27719_11_gram81_run0 := by decide +kernel

private theorem box27719_11_gram81_run : box27719_11_gram80_left.bind (run row27719Orientation.signs 18 0x3250526350625321216552633250526354b1b451645154903210b165b065506121606310) = box27719_11_gram81_run0 :=
  box27719_11_gram81_run0_eq

private def box27719_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram81_run0 0 0 0 6 (196800792545668) false).map Grid.toRows)
private def box27719_11_gram81_left : Option (Grid 12) := box27719_11_gram81_leftRows.map Grid.ofRows
private theorem box27719_11_gram81_left_eq : splitChild? row27719Orientation.signs box27719_11_gram81_run0 0 0 0 6 (196800792545668) false = box27719_11_gram81_left := by decide +kernel

private def box27719_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram81_run0 0 0 0 6 (196800792545668) true).map Grid.toRows)
private def box27719_11_gram81_right : Option (Grid 12) := box27719_11_gram81_rightRows.map Grid.ofRows
private theorem box27719_11_gram81_right_eq : splitChild? row27719Orientation.signs box27719_11_gram81_run0 0 0 0 6 (196800792545668) true = box27719_11_gram81_right := by decide +kernel

private def box27719_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram81_left.bind (run row27719Orientation.signs 22 0x5421542042a7a463a2635263a653506264b15321b490325043b9a386b365b0655263b0615061532121606310))).map Grid.toRows)
private def box27719_11_gram82_run0 : Option (Grid 12) := box27719_11_gram82_run0Rows.map Grid.ofRows
private theorem box27719_11_gram82_run0_eq : (box27719_11_gram81_left.bind (run row27719Orientation.signs 22 0x5421542042a7a463a2635263a653506264b15321b490325043b9a386b365b0655263b0615061532121606310)) = box27719_11_gram82_run0 := by decide +kernel

private theorem box27719_11_gram82_run : box27719_11_gram81_left.bind (run row27719Orientation.signs 22 0x5421542042a7a463a2635263a653506264b15321b490325043b9a386b365b0655263b0615061532121606310) = box27719_11_gram82_run0 :=
  box27719_11_gram82_run0_eq

def box27719_11_gram82 : Tree 12 := .close 22 0x5421542042a7a463a2635263a653506264b15321b490325043b9a386b365b0655263b0615061532121606310
private theorem box27719_11_gram82_checked : box27719_11_gram82.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram82_run (by decide +kernel)

private def box27719_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram81_right.bind (run row27719Orientation.signs 32 0x645154216420542042a7a486a653a25384b16451425140315321b4903250542043b942a7a486a386b0655263a653a2539053506284b164b143b15321b490325084b9a386b3652165b0655263a65390535062645142315321b4903250a38621655263506243b1b061532121606310))).map Grid.toRows)
private def box27719_11_gram83_run0 : Option (Grid 12) := box27719_11_gram83_run0Rows.map Grid.ofRows
private theorem box27719_11_gram83_run0_eq : (box27719_11_gram81_right.bind (run row27719Orientation.signs 32 0x645154216420542042a7a486a653a25384b16451425140315321b4903250542043b942a7a486a386b0655263a653a2539053506284b164b143b15321b490325084b9a386b3652165b0655263a65390535062645142315321b4903250a38621655263506243b1b061532121606310)) = box27719_11_gram83_run0 := by decide +kernel

private def box27719_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram83_run0.bind (run row27719Orientation.signs 23 0x645154216420542042a7a486a653a25384b16451425140315321b4903250542043b942a7a486a386b0655263a653))).map Grid.toRows)
private def box27719_11_gram83_run32 : Option (Grid 12) := box27719_11_gram83_run32Rows.map Grid.ofRows
private theorem box27719_11_gram83_run32_eq : (box27719_11_gram83_run0.bind (run row27719Orientation.signs 23 0x645154216420542042a7a486a653a25384b16451425140315321b4903250542043b942a7a486a386b0655263a653)) = box27719_11_gram83_run32 := by decide +kernel

private theorem box27719_11_gram83_run : box27719_11_gram81_right.bind (run row27719Orientation.signs 55 0x645154216420542042a7a486a653a25384b16451425140315321b4903250542043b942a7a486a386b0655263a653a2539053506284b164b143b15321b490325084b9a386b3652165b0655263a65390535062645142315321b4903250a38621655263506243b1b061532121606310) = box27719_11_gram83_run32 :=
  run_from_eq row27719Orientation.signs 32 23 0x645154216420542042a7a486a653a25384b16451425140315321b4903250542043b942a7a486a386b0655263a653a2539053506284b164b143b15321b490325084b9a386b3652165b0655263a65390535062645142315321b4903250a38621655263506243b1b061532121606310 box27719_11_gram83_run0_eq (box27719_11_gram83_run32_eq)

def box27719_11_gram83 : Tree 12 := .close 55 0x645154216420542042a7a486a653a25384b16451425140315321b4903250542043b942a7a486a386b0655263a653a2539053506284b164b143b15321b490325084b9a386b3652165b0655263a65390535062645142315321b4903250a38621655263506243b1b061532121606310
private theorem box27719_11_gram83_checked : box27719_11_gram83.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram83_run (by decide +kernel)

def box27719_11_gram81 : Tree 12 := .split 18 0x3250526350625321216552633250526354b1b451645154903210b165b065506121606310 0 6 (196800792545668) box27719_11_gram82 box27719_11_gram83
private theorem box27719_11_gram81_checked : box27719_11_gram81.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram81_run box27719_11_gram81_left_eq box27719_11_gram81_right_eq box27719_11_gram82_checked box27719_11_gram83_checked

private def box27719_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram80_right.bind (run row27719Orientation.signs 14 0x52632130321021655263213032102165526321303210b16521656310))).map Grid.toRows)
private def box27719_11_gram84_run0 : Option (Grid 12) := box27719_11_gram84_run0Rows.map Grid.ofRows
private theorem box27719_11_gram84_run0_eq : (box27719_11_gram80_right.bind (run row27719Orientation.signs 14 0x52632130321021655263213032102165526321303210b16521656310)) = box27719_11_gram84_run0 := by decide +kernel

private theorem box27719_11_gram84_run : box27719_11_gram80_right.bind (run row27719Orientation.signs 14 0x52632130321021655263213032102165526321303210b16521656310) = box27719_11_gram84_run0 :=
  box27719_11_gram84_run0_eq

private def box27719_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram84_run0 0 0 0 6 (196800792545668) false).map Grid.toRows)
private def box27719_11_gram84_left : Option (Grid 12) := box27719_11_gram84_leftRows.map Grid.ofRows
private theorem box27719_11_gram84_left_eq : splitChild? row27719Orientation.signs box27719_11_gram84_run0 0 0 0 6 (196800792545668) false = box27719_11_gram84_left := by decide +kernel

private def box27719_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram84_run0 0 0 0 6 (196800792545668) true).map Grid.toRows)
private def box27719_11_gram84_right : Option (Grid 12) := box27719_11_gram84_rightRows.map Grid.ofRows
private theorem box27719_11_gram84_right_eq : splitChild? row27719Orientation.signs box27719_11_gram84_run0 0 0 0 6 (196800792545668) true = box27719_11_gram84_right := by decide +kernel

private def box27719_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram84_left.bind (run row27719Orientation.signs 13 0x53213210216550628493526398b143b13210b365532121606310))).map Grid.toRows)
private def box27719_11_gram85_run0 : Option (Grid 12) := box27719_11_gram85_run0Rows.map Grid.ofRows
private theorem box27719_11_gram85_run0_eq : (box27719_11_gram84_left.bind (run row27719Orientation.signs 13 0x53213210216550628493526398b143b13210b365532121606310)) = box27719_11_gram85_run0 := by decide +kernel

private theorem box27719_11_gram85_run : box27719_11_gram84_left.bind (run row27719Orientation.signs 13 0x53213210216550628493526398b143b13210b365532121606310) = box27719_11_gram85_run0 :=
  box27719_11_gram85_run0_eq

private def box27719_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram85_run0 0 0 1 6 (197058799953022) false).map Grid.toRows)
private def box27719_11_gram85_left : Option (Grid 12) := box27719_11_gram85_leftRows.map Grid.ofRows
private theorem box27719_11_gram85_left_eq : splitChild? row27719Orientation.signs box27719_11_gram85_run0 0 0 1 6 (197058799953022) false = box27719_11_gram85_left := by decide +kernel

private def box27719_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram85_run0 0 0 1 6 (197058799953022) true).map Grid.toRows)
private def box27719_11_gram85_right : Option (Grid 12) := box27719_11_gram85_rightRows.map Grid.ofRows
private theorem box27719_11_gram85_right_eq : splitChild? row27719Orientation.signs box27719_11_gram85_run0 0 0 1 6 (197058799953022) true = box27719_11_gram85_right := by decide +kernel

private def box27719_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram85_left.bind (run row27719Orientation.signs 20 0x42a7a486a653a25384b164b164514231b49054103210a386b165b065526390535061532121606310))).map Grid.toRows)
private def box27719_11_gram86_run0 : Option (Grid 12) := box27719_11_gram86_run0Rows.map Grid.ofRows
private theorem box27719_11_gram86_run0_eq : (box27719_11_gram85_left.bind (run row27719Orientation.signs 20 0x42a7a486a653a25384b164b164514231b49054103210a386b165b065526390535061532121606310)) = box27719_11_gram86_run0 := by decide +kernel

private theorem box27719_11_gram86_run : box27719_11_gram85_left.bind (run row27719Orientation.signs 20 0x42a7a486a653a25384b164b164514231b49054103210a386b165b065526390535061532121606310) = box27719_11_gram86_run0 :=
  box27719_11_gram86_run0_eq

def box27719_11_gram86 : Tree 12 := .close 20 0x42a7a486a653a25384b164b164514231b49054103210a386b165b065526390535061532121606310
private theorem box27719_11_gram86_checked : box27719_11_gram86.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram86_run (by decide +kernel)

private def box27719_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram85_right.bind (run row27719Orientation.signs 22 0xb42042a7a486b2655263a25384b164b16451b051532154b0b4903210a386b1652165b0655263905350616310))).map Grid.toRows)
private def box27719_11_gram87_run0 : Option (Grid 12) := box27719_11_gram87_run0Rows.map Grid.ofRows
private theorem box27719_11_gram87_run0_eq : (box27719_11_gram85_right.bind (run row27719Orientation.signs 22 0xb42042a7a486b2655263a25384b164b16451b051532154b0b4903210a386b1652165b0655263905350616310)) = box27719_11_gram87_run0 := by decide +kernel

private theorem box27719_11_gram87_run : box27719_11_gram85_right.bind (run row27719Orientation.signs 22 0xb42042a7a486b2655263a25384b164b16451b051532154b0b4903210a386b1652165b0655263905350616310) = box27719_11_gram87_run0 :=
  box27719_11_gram87_run0_eq

def box27719_11_gram87 : Tree 12 := .close 22 0xb42042a7a486b2655263a25384b164b16451b051532154b0b4903210a386b1652165b0655263905350616310
private theorem box27719_11_gram87_checked : box27719_11_gram87.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram85_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram87_run (by decide +kernel)

def box27719_11_gram85 : Tree 12 := .split 13 0x53213210216550628493526398b143b13210b365532121606310 1 6 (197058799953022) box27719_11_gram86 box27719_11_gram87
private theorem box27719_11_gram85_checked : box27719_11_gram85.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram84_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram85_run box27719_11_gram85_left_eq box27719_11_gram85_right_eq box27719_11_gram86_checked box27719_11_gram87_checked

private def box27719_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram84_right.bind (run row27719Orientation.signs 32 0xb42042a7a48684b16451b4206420b21042a7a48684b154b16451b051b490a2539053506254b1b0515321b0215021b4905490b2652165b065849352639053506298b143b1b051532150213210a386b3652165b065526350625321216063103210))).map Grid.toRows)
private def box27719_11_gram88_run0 : Option (Grid 12) := box27719_11_gram88_run0Rows.map Grid.ofRows
private theorem box27719_11_gram88_run0_eq : (box27719_11_gram84_right.bind (run row27719Orientation.signs 32 0xb42042a7a48684b16451b4206420b21042a7a48684b154b16451b051b490a2539053506254b1b0515321b0215021b4905490b2652165b065849352639053506298b143b1b051532150213210a386b3652165b065526350625321216063103210)) = box27719_11_gram88_run0 := by decide +kernel

private def box27719_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram88_run0.bind (run row27719Orientation.signs 16 0xb42042a7a48684b16451b4206420b21042a7a48684b154b16451b051b490a253))).map Grid.toRows)
private def box27719_11_gram88_run32 : Option (Grid 12) := box27719_11_gram88_run32Rows.map Grid.ofRows
private theorem box27719_11_gram88_run32_eq : (box27719_11_gram88_run0.bind (run row27719Orientation.signs 16 0xb42042a7a48684b16451b4206420b21042a7a48684b154b16451b051b490a253)) = box27719_11_gram88_run32 := by decide +kernel

private theorem box27719_11_gram88_run : box27719_11_gram84_right.bind (run row27719Orientation.signs 48 0xb42042a7a48684b16451b4206420b21042a7a48684b154b16451b051b490a2539053506254b1b0515321b0215021b4905490b2652165b065849352639053506298b143b1b051532150213210a386b3652165b065526350625321216063103210) = box27719_11_gram88_run32 :=
  run_from_eq row27719Orientation.signs 32 16 0xb42042a7a48684b16451b4206420b21042a7a48684b154b16451b051b490a2539053506254b1b0515321b0215021b4905490b2652165b065849352639053506298b143b1b051532150213210a386b3652165b065526350625321216063103210 box27719_11_gram88_run0_eq (box27719_11_gram88_run32_eq)

def box27719_11_gram88 : Tree 12 := .close 48 0xb42042a7a48684b16451b4206420b21042a7a48684b154b16451b051b490a2539053506254b1b0515321b0215021b4905490b2652165b065849352639053506298b143b1b051532150213210a386b3652165b065526350625321216063103210
private theorem box27719_11_gram88_checked : box27719_11_gram88.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram88_run (by decide +kernel)

def box27719_11_gram84 : Tree 12 := .split 14 0x52632130321021655263213032102165526321303210b16521656310 0 6 (196800792545668) box27719_11_gram85 box27719_11_gram88
private theorem box27719_11_gram84_checked : box27719_11_gram84.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram84_run box27719_11_gram84_left_eq box27719_11_gram84_right_eq box27719_11_gram85_checked box27719_11_gram88_checked

def box27719_11_gram80 : Tree 12 := .split 4 0x5260a3b8b3656310 1 6 (185896485884338) box27719_11_gram81 box27719_11_gram84
private theorem box27719_11_gram80_checked : box27719_11_gram80.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram80_run box27719_11_gram80_left_eq box27719_11_gram80_right_eq box27719_11_gram81_checked box27719_11_gram84_checked

def box27719_11_gram72 : Tree 12 := .split 4 0xba53b041b1655061 0 6 (185380471069630) box27719_11_gram73 box27719_11_gram80
private theorem box27719_11_gram72_checked : box27719_11_gram72.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram72_run box27719_11_gram72_left_eq box27719_11_gram72_right_eq box27719_11_gram73_checked box27719_11_gram80_checked

def box27719_11_gram60 : Tree 12 := .split 0 0x0 1 6 (163571857746970) box27719_11_gram61 box27719_11_gram72
private theorem box27719_11_gram60_checked : box27719_11_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram60_run box27719_11_gram60_left_eq box27719_11_gram60_right_eq box27719_11_gram61_checked box27719_11_gram72_checked

def box27719_11_gram46 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box27719_11_gram47 box27719_11_gram60
theorem box27719_11_gram46_checked : box27719_11_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram46_run box27719_11_gram46_left_eq box27719_11_gram46_right_eq box27719_11_gram47_checked box27719_11_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
