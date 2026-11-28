module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.Bounds

/-! # Gram checks for row 27719 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_10_gram44_run : box27719_10_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram8_right

private def box27719_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram8_right 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27719_10_gram44_left : Option (Grid 12) := box27719_10_gram44_leftRows.map Grid.ofRows
private theorem box27719_10_gram44_left_eq : splitChild? row27719Orientation.signs box27719_10_gram8_right 0 0 0 6 (161990188302143) false = box27719_10_gram44_left := by decide +kernel

private def box27719_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram8_right 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27719_10_gram44_right : Option (Grid 12) := box27719_10_gram44_rightRows.map Grid.ofRows
private theorem box27719_10_gram44_right_eq : splitChild? row27719Orientation.signs box27719_10_gram8_right 0 0 0 6 (161990188302143) true = box27719_10_gram44_right := by decide +kernel

private theorem box27719_10_gram45_run : box27719_10_gram44_left.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram44_left :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram44_left

private def box27719_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram44_left 0 0 1 6 (163038303686166) false).map Grid.toRows)
private def box27719_10_gram45_left : Option (Grid 12) := box27719_10_gram45_leftRows.map Grid.ofRows
private theorem box27719_10_gram45_left_eq : splitChild? row27719Orientation.signs box27719_10_gram44_left 0 0 1 6 (163038303686166) false = box27719_10_gram45_left := by decide +kernel

private def box27719_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram44_left 0 0 1 6 (163038303686166) true).map Grid.toRows)
private def box27719_10_gram45_right : Option (Grid 12) := box27719_10_gram45_rightRows.map Grid.ofRows
private theorem box27719_10_gram45_right_eq : splitChild? row27719Orientation.signs box27719_10_gram44_left 0 0 1 6 (163038303686166) true = box27719_10_gram45_right := by decide +kernel

private def box27719_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram45_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061))).map Grid.toRows)
private def box27719_10_gram46_run0 : Option (Grid 12) := box27719_10_gram46_run0Rows.map Grid.ofRows
private theorem box27719_10_gram46_run0_eq : (box27719_10_gram45_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061)) = box27719_10_gram46_run0 := by decide +kernel

private theorem box27719_10_gram46_run : box27719_10_gram45_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061) = box27719_10_gram46_run0 :=
  box27719_10_gram46_run0_eq

private def box27719_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram46_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27719_10_gram46_left : Option (Grid 12) := box27719_10_gram46_leftRows.map Grid.ofRows
private theorem box27719_10_gram46_left_eq : splitChild? row27719Orientation.signs box27719_10_gram46_run0 0 0 0 6 (139059443395827) false = box27719_10_gram46_left := by decide +kernel

private def box27719_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram46_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27719_10_gram46_right : Option (Grid 12) := box27719_10_gram46_rightRows.map Grid.ofRows
private theorem box27719_10_gram46_right_eq : splitChild? row27719Orientation.signs box27719_10_gram46_run0 0 0 0 6 (139059443395827) true = box27719_10_gram46_right := by decide +kernel

private def box27719_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram46_left.bind (run row27719Orientation.signs 9 0xa386321064b1b49021303210b06121606310))).map Grid.toRows)
private def box27719_10_gram47_run0 : Option (Grid 12) := box27719_10_gram47_run0Rows.map Grid.ofRows
private theorem box27719_10_gram47_run0_eq : (box27719_10_gram46_left.bind (run row27719Orientation.signs 9 0xa386321064b1b49021303210b06121606310)) = box27719_10_gram47_run0 := by decide +kernel

private theorem box27719_10_gram47_run : box27719_10_gram46_left.bind (run row27719Orientation.signs 9 0xa386321064b1b49021303210b06121606310) = box27719_10_gram47_run0 :=
  box27719_10_gram47_run0_eq

private def box27719_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram47_run0 0 0 1 6 (140631616471862) false).map Grid.toRows)
private def box27719_10_gram47_left : Option (Grid 12) := box27719_10_gram47_leftRows.map Grid.ofRows
private theorem box27719_10_gram47_left_eq : splitChild? row27719Orientation.signs box27719_10_gram47_run0 0 0 1 6 (140631616471862) false = box27719_10_gram47_left := by decide +kernel

private def box27719_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram47_run0 0 0 1 6 (140631616471862) true).map Grid.toRows)
private def box27719_10_gram47_right : Option (Grid 12) := box27719_10_gram47_rightRows.map Grid.ofRows
private theorem box27719_10_gram47_right_eq : splitChild? row27719Orientation.signs box27719_10_gram47_run0 0 0 1 6 (140631616471862) true = box27719_10_gram47_right := by decide +kernel

private def box27719_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram47_left.bind (run row27719Orientation.signs 21 0xb461642042a7a486a26386b184b164b140b1b4903250a386b1655263a65340b15261b061506121606310))).map Grid.toRows)
private def box27719_10_gram48_run0 : Option (Grid 12) := box27719_10_gram48_run0Rows.map Grid.ofRows
private theorem box27719_10_gram48_run0_eq : (box27719_10_gram47_left.bind (run row27719Orientation.signs 21 0xb461642042a7a486a26386b184b164b140b1b4903250a386b1655263a65340b15261b061506121606310)) = box27719_10_gram48_run0 := by decide +kernel

private theorem box27719_10_gram48_run : box27719_10_gram47_left.bind (run row27719Orientation.signs 21 0xb461642042a7a486a26386b184b164b140b1b4903250a386b1655263a65340b15261b061506121606310) = box27719_10_gram48_run0 :=
  box27719_10_gram48_run0_eq

def box27719_10_gram48 : Tree 12 := .close 21 0xb461642042a7a486a26386b184b164b140b1b4903250a386b1655263a65340b15261b061506121606310
private theorem box27719_10_gram48_checked : box27719_10_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram48_run (by decide +kernel)

private def box27719_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram47_right.bind (run row27719Orientation.signs 23 0xa486a476764286b184b164b142b1b461b261b24021306420321042a7b165a463a263a65340b1b061216064106310))).map Grid.toRows)
private def box27719_10_gram49_run0 : Option (Grid 12) := box27719_10_gram49_run0Rows.map Grid.ofRows
private theorem box27719_10_gram49_run0_eq : (box27719_10_gram47_right.bind (run row27719Orientation.signs 23 0xa486a476764286b184b164b142b1b461b261b24021306420321042a7b165a463a263a65340b1b061216064106310)) = box27719_10_gram49_run0 := by decide +kernel

private theorem box27719_10_gram49_run : box27719_10_gram47_right.bind (run row27719Orientation.signs 23 0xa486a476764286b184b164b142b1b461b261b24021306420321042a7b165a463a263a65340b1b061216064106310) = box27719_10_gram49_run0 :=
  box27719_10_gram49_run0_eq

def box27719_10_gram49 : Tree 12 := .close 23 0xa486a476764286b184b164b142b1b461b261b24021306420321042a7b165a463a263a65340b1b061216064106310
private theorem box27719_10_gram49_checked : box27719_10_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram49_run (by decide +kernel)

def box27719_10_gram47 : Tree 12 := .split 9 0xa386321064b1b49021303210b06121606310 1 6 (140631616471862) box27719_10_gram48 box27719_10_gram49
private theorem box27719_10_gram47_checked : box27719_10_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram47_run box27719_10_gram47_left_eq box27719_10_gram47_right_eq box27719_10_gram48_checked box27719_10_gram49_checked

private theorem box27719_10_gram50_run : box27719_10_gram46_right.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram46_right :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram46_right

private def box27719_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram46_right 0 0 1 6 (140631616471862) false).map Grid.toRows)
private def box27719_10_gram50_left : Option (Grid 12) := box27719_10_gram50_leftRows.map Grid.ofRows
private theorem box27719_10_gram50_left_eq : splitChild? row27719Orientation.signs box27719_10_gram46_right 0 0 1 6 (140631616471862) false = box27719_10_gram50_left := by decide +kernel

private def box27719_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram46_right 0 0 1 6 (140631616471862) true).map Grid.toRows)
private def box27719_10_gram50_right : Option (Grid 12) := box27719_10_gram50_rightRows.map Grid.ofRows
private theorem box27719_10_gram50_right_eq : splitChild? row27719Orientation.signs box27719_10_gram46_right 0 0 1 6 (140631616471862) true = box27719_10_gram50_right := by decide +kernel

private def box27719_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram50_left.bind (run row27719Orientation.signs 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506121606310))).map Grid.toRows)
private def box27719_10_gram51_run0 : Option (Grid 12) := box27719_10_gram51_run0Rows.map Grid.ofRows
private theorem box27719_10_gram51_run0_eq : (box27719_10_gram50_left.bind (run row27719Orientation.signs 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506121606310)) = box27719_10_gram51_run0 := by decide +kernel

private theorem box27719_10_gram51_run : box27719_10_gram50_left.bind (run row27719Orientation.signs 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506121606310) = box27719_10_gram51_run0 :=
  box27719_10_gram51_run0_eq

def box27719_10_gram51 : Tree 12 := .close 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506121606310
private theorem box27719_10_gram51_checked : box27719_10_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram51_run (by decide +kernel)

private def box27719_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram50_right.bind (run row27719Orientation.signs 16 0x642042a7a486a26384b164b140b1b4903250a386b1655261b061506121606310))).map Grid.toRows)
private def box27719_10_gram52_run0 : Option (Grid 12) := box27719_10_gram52_run0Rows.map Grid.ofRows
private theorem box27719_10_gram52_run0_eq : (box27719_10_gram50_right.bind (run row27719Orientation.signs 16 0x642042a7a486a26384b164b140b1b4903250a386b1655261b061506121606310)) = box27719_10_gram52_run0 := by decide +kernel

private theorem box27719_10_gram52_run : box27719_10_gram50_right.bind (run row27719Orientation.signs 16 0x642042a7a486a26384b164b140b1b4903250a386b1655261b061506121606310) = box27719_10_gram52_run0 :=
  box27719_10_gram52_run0_eq

def box27719_10_gram52 : Tree 12 := .close 16 0x642042a7a486a26384b164b140b1b4903250a386b1655261b061506121606310
private theorem box27719_10_gram52_checked : box27719_10_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram52_run (by decide +kernel)

def box27719_10_gram50 : Tree 12 := .split 0 0x0 1 6 (140631616471862) box27719_10_gram51 box27719_10_gram52
private theorem box27719_10_gram50_checked : box27719_10_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram50_run box27719_10_gram50_left_eq box27719_10_gram50_right_eq box27719_10_gram51_checked box27719_10_gram52_checked

def box27719_10_gram46 : Tree 12 := .split 8 0x645184b954b1b4905490b165b0655061 0 6 (139059443395827) box27719_10_gram47 box27719_10_gram50
private theorem box27719_10_gram46_checked : box27719_10_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram46_run box27719_10_gram46_left_eq box27719_10_gram46_right_eq box27719_10_gram47_checked box27719_10_gram50_checked

private def box27719_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram45_right.bind (run row27719Orientation.signs 22 0x325021305263325052633250526332505263321064512130321054b1549021303210b165b065506121606310))).map Grid.toRows)
private def box27719_10_gram53_run0 : Option (Grid 12) := box27719_10_gram53_run0Rows.map Grid.ofRows
private theorem box27719_10_gram53_run0_eq : (box27719_10_gram45_right.bind (run row27719Orientation.signs 22 0x325021305263325052633250526332505263321064512130321054b1549021303210b165b065506121606310)) = box27719_10_gram53_run0 := by decide +kernel

private theorem box27719_10_gram53_run : box27719_10_gram45_right.bind (run row27719Orientation.signs 22 0x325021305263325052633250526332505263321064512130321054b1549021303210b165b065506121606310) = box27719_10_gram53_run0 :=
  box27719_10_gram53_run0_eq

private def box27719_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram53_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27719_10_gram53_left : Option (Grid 12) := box27719_10_gram53_leftRows.map Grid.ofRows
private theorem box27719_10_gram53_left_eq : splitChild? row27719Orientation.signs box27719_10_gram53_run0 0 0 0 6 (139059443395827) false = box27719_10_gram53_left := by decide +kernel

private def box27719_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram53_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27719_10_gram53_right : Option (Grid 12) := box27719_10_gram53_rightRows.map Grid.ofRows
private theorem box27719_10_gram53_right_eq : splitChild? row27719Orientation.signs box27719_10_gram53_run0 0 0 0 6 (139059443395827) true = box27719_10_gram53_right := by decide +kernel

private def box27719_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram53_left.bind (run row27719Orientation.signs 32 0x64a3a47264514231546021306420632061204310321043b942a7a386b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310))).map Grid.toRows)
private def box27719_10_gram54_run0 : Option (Grid 12) := box27719_10_gram54_run0Rows.map Grid.ofRows
private theorem box27719_10_gram54_run0_eq : (box27719_10_gram53_left.bind (run row27719Orientation.signs 32 0x64a3a47264514231546021306420632061204310321043b942a7a386b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310)) = box27719_10_gram54_run0 := by decide +kernel

private def box27719_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram54_run0.bind (run row27719Orientation.signs 8 0x64a3a472645142315460213064206320))).map Grid.toRows)
private def box27719_10_gram54_run32 : Option (Grid 12) := box27719_10_gram54_run32Rows.map Grid.ofRows
private theorem box27719_10_gram54_run32_eq : (box27719_10_gram54_run0.bind (run row27719Orientation.signs 8 0x64a3a472645142315460213064206320)) = box27719_10_gram54_run32 := by decide +kernel

private theorem box27719_10_gram54_run : box27719_10_gram53_left.bind (run row27719Orientation.signs 40 0x64a3a47264514231546021306420632061204310321043b942a7a386b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310) = box27719_10_gram54_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0x64a3a47264514231546021306420632061204310321043b942a7a386b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310 box27719_10_gram54_run0_eq (box27719_10_gram54_run32_eq)

def box27719_10_gram54 : Tree 12 := .close 40 0x64a3a47264514231546021306420632061204310321043b942a7a386b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310
private theorem box27719_10_gram54_checked : box27719_10_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram54_run (by decide +kernel)

private def box27719_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram53_right.bind (run row27719Orientation.signs 9 0x213032102130321021303210a38621606310))).map Grid.toRows)
private def box27719_10_gram55_run0 : Option (Grid 12) := box27719_10_gram55_run0Rows.map Grid.ofRows
private theorem box27719_10_gram55_run0_eq : (box27719_10_gram53_right.bind (run row27719Orientation.signs 9 0x213032102130321021303210a38621606310)) = box27719_10_gram55_run0 := by decide +kernel

private theorem box27719_10_gram55_run : box27719_10_gram53_right.bind (run row27719Orientation.signs 9 0x213032102130321021303210a38621606310) = box27719_10_gram55_run0 :=
  box27719_10_gram55_run0_eq

private def box27719_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram55_run0 0 0 1 6 (185444990900470) false).map Grid.toRows)
private def box27719_10_gram55_left : Option (Grid 12) := box27719_10_gram55_leftRows.map Grid.ofRows
private theorem box27719_10_gram55_left_eq : splitChild? row27719Orientation.signs box27719_10_gram55_run0 0 0 1 6 (185444990900470) false = box27719_10_gram55_left := by decide +kernel

private def box27719_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram55_run0 0 0 1 6 (185444990900470) true).map Grid.toRows)
private def box27719_10_gram55_right : Option (Grid 12) := box27719_10_gram55_rightRows.map Grid.ofRows
private theorem box27719_10_gram55_right_eq : splitChild? row27719Orientation.signs box27719_10_gram55_run0 0 0 1 6 (185444990900470) true = box27719_10_gram55_right := by decide +kernel

private def box27719_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram55_left.bind (run row27719Orientation.signs 20 0x642042a7a463a26364b140b1b4903250642042a7a386b165b065a463a26352635061645164106310))).map Grid.toRows)
private def box27719_10_gram56_run0 : Option (Grid 12) := box27719_10_gram56_run0Rows.map Grid.ofRows
private theorem box27719_10_gram56_run0_eq : (box27719_10_gram55_left.bind (run row27719Orientation.signs 20 0x642042a7a463a26364b140b1b4903250642042a7a386b165b065a463a26352635061645164106310)) = box27719_10_gram56_run0 := by decide +kernel

private theorem box27719_10_gram56_run : box27719_10_gram55_left.bind (run row27719Orientation.signs 20 0x642042a7a463a26364b140b1b4903250642042a7a386b165b065a463a26352635061645164106310) = box27719_10_gram56_run0 :=
  box27719_10_gram56_run0_eq

def box27719_10_gram56 : Tree 12 := .close 20 0x642042a7a463a26364b140b1b4903250642042a7a386b165b065a463a26352635061645164106310
private theorem box27719_10_gram56_checked : box27719_10_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram56_run (by decide +kernel)

private def box27719_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram55_right.bind (run row27719Orientation.signs 32 0x543242515341524154213250213054204310321043b942a7b365a463a2635263435254b140b1645153213250213063205410321042a7a386b165b065a463a263526350616451532121606310))).map Grid.toRows)
private def box27719_10_gram57_run0 : Option (Grid 12) := box27719_10_gram57_run0Rows.map Grid.ofRows
private theorem box27719_10_gram57_run0_eq : (box27719_10_gram55_right.bind (run row27719Orientation.signs 32 0x543242515341524154213250213054204310321043b942a7b365a463a2635263435254b140b1645153213250213063205410321042a7a386b165b065a463a263526350616451532121606310)) = box27719_10_gram57_run0 := by decide +kernel

private def box27719_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram57_run0.bind (run row27719Orientation.signs 6 0x543242515341524154213250))).map Grid.toRows)
private def box27719_10_gram57_run32 : Option (Grid 12) := box27719_10_gram57_run32Rows.map Grid.ofRows
private theorem box27719_10_gram57_run32_eq : (box27719_10_gram57_run0.bind (run row27719Orientation.signs 6 0x543242515341524154213250)) = box27719_10_gram57_run32 := by decide +kernel

private theorem box27719_10_gram57_run : box27719_10_gram55_right.bind (run row27719Orientation.signs 38 0x543242515341524154213250213054204310321043b942a7b365a463a2635263435254b140b1645153213250213063205410321042a7a386b165b065a463a263526350616451532121606310) = box27719_10_gram57_run32 :=
  run_from_eq row27719Orientation.signs 32 6 0x543242515341524154213250213054204310321043b942a7b365a463a2635263435254b140b1645153213250213063205410321042a7a386b165b065a463a263526350616451532121606310 box27719_10_gram57_run0_eq (box27719_10_gram57_run32_eq)

def box27719_10_gram57 : Tree 12 := .close 38 0x543242515341524154213250213054204310321043b942a7b365a463a2635263435254b140b1645153213250213063205410321042a7a386b165b065a463a263526350616451532121606310
private theorem box27719_10_gram57_checked : box27719_10_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram57_run (by decide +kernel)

def box27719_10_gram55 : Tree 12 := .split 9 0x213032102130321021303210a38621606310 1 6 (185444990900470) box27719_10_gram56 box27719_10_gram57
private theorem box27719_10_gram55_checked : box27719_10_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram55_run box27719_10_gram55_left_eq box27719_10_gram55_right_eq box27719_10_gram56_checked box27719_10_gram57_checked

def box27719_10_gram53 : Tree 12 := .split 22 0x325021305263325052633250526332505263321064512130321054b1549021303210b165b065506121606310 0 6 (139059443395827) box27719_10_gram54 box27719_10_gram55
private theorem box27719_10_gram53_checked : box27719_10_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram53_run box27719_10_gram53_left_eq box27719_10_gram53_right_eq box27719_10_gram54_checked box27719_10_gram55_checked

def box27719_10_gram45 : Tree 12 := .split 0 0x0 1 6 (163038303686166) box27719_10_gram46 box27719_10_gram53
private theorem box27719_10_gram45_checked : box27719_10_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram45_run box27719_10_gram45_left_eq box27719_10_gram45_right_eq box27719_10_gram46_checked box27719_10_gram53_checked

private theorem box27719_10_gram58_run : box27719_10_gram44_right.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram44_right :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram44_right

private def box27719_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram44_right 0 0 1 6 (163038303686166) false).map Grid.toRows)
private def box27719_10_gram58_left : Option (Grid 12) := box27719_10_gram58_leftRows.map Grid.ofRows
private theorem box27719_10_gram58_left_eq : splitChild? row27719Orientation.signs box27719_10_gram44_right 0 0 1 6 (163038303686166) false = box27719_10_gram58_left := by decide +kernel

private def box27719_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram44_right 0 0 1 6 (163038303686166) true).map Grid.toRows)
private def box27719_10_gram58_right : Option (Grid 12) := box27719_10_gram58_rightRows.map Grid.ofRows
private theorem box27719_10_gram58_right_eq : splitChild? row27719Orientation.signs box27719_10_gram44_right 0 0 1 6 (163038303686166) true = box27719_10_gram58_right := by decide +kernel

private def box27719_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram58_left.bind (run row27719Orientation.signs 2 0x54b1b165))).map Grid.toRows)
private def box27719_10_gram59_run0 : Option (Grid 12) := box27719_10_gram59_run0Rows.map Grid.ofRows
private theorem box27719_10_gram59_run0_eq : (box27719_10_gram58_left.bind (run row27719Orientation.signs 2 0x54b1b165)) = box27719_10_gram59_run0 := by decide +kernel

private theorem box27719_10_gram59_run : box27719_10_gram58_left.bind (run row27719Orientation.signs 2 0x54b1b165) = box27719_10_gram59_run0 :=
  box27719_10_gram59_run0_eq

private def box27719_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram59_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27719_10_gram59_left : Option (Grid 12) := box27719_10_gram59_leftRows.map Grid.ofRows
private theorem box27719_10_gram59_left_eq : splitChild? row27719Orientation.signs box27719_10_gram59_run0 0 0 0 6 (184920933208458) false = box27719_10_gram59_left := by decide +kernel

private def box27719_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram59_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27719_10_gram59_right : Option (Grid 12) := box27719_10_gram59_rightRows.map Grid.ofRows
private theorem box27719_10_gram59_right_eq : splitChild? row27719Orientation.signs box27719_10_gram59_run0 0 0 0 6 (184920933208458) true = box27719_10_gram59_right := by decide +kernel

private def box27719_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram59_left.bind (run row27719Orientation.signs 2 0xb0652160))).map Grid.toRows)
private def box27719_10_gram60_run0 : Option (Grid 12) := box27719_10_gram60_run0Rows.map Grid.ofRows
private theorem box27719_10_gram60_run0_eq : (box27719_10_gram59_left.bind (run row27719Orientation.signs 2 0xb0652160)) = box27719_10_gram60_run0 := by decide +kernel

private theorem box27719_10_gram60_run : box27719_10_gram59_left.bind (run row27719Orientation.signs 2 0xb0652160) = box27719_10_gram60_run0 :=
  box27719_10_gram60_run0_eq

private def box27719_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram60_run0 0 0 1 6 (140631616471862) false).map Grid.toRows)
private def box27719_10_gram60_left : Option (Grid 12) := box27719_10_gram60_leftRows.map Grid.ofRows
private theorem box27719_10_gram60_left_eq : splitChild? row27719Orientation.signs box27719_10_gram60_run0 0 0 1 6 (140631616471862) false = box27719_10_gram60_left := by decide +kernel

private def box27719_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram60_run0 0 0 1 6 (140631616471862) true).map Grid.toRows)
private def box27719_10_gram60_right : Option (Grid 12) := box27719_10_gram60_rightRows.map Grid.ofRows
private theorem box27719_10_gram60_right_eq : splitChild? row27719Orientation.signs box27719_10_gram60_run0 0 0 1 6 (140631616471862) true = box27719_10_gram60_right := by decide +kernel

private def box27719_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram60_left.bind (run row27719Orientation.signs 20 0x642042a7a486a26384b164b142b184b9b2616451b49054903250a386b1655261b061506121606310))).map Grid.toRows)
private def box27719_10_gram61_run0 : Option (Grid 12) := box27719_10_gram61_run0Rows.map Grid.ofRows
private theorem box27719_10_gram61_run0_eq : (box27719_10_gram60_left.bind (run row27719Orientation.signs 20 0x642042a7a486a26384b164b142b184b9b2616451b49054903250a386b1655261b061506121606310)) = box27719_10_gram61_run0 := by decide +kernel

private theorem box27719_10_gram61_run : box27719_10_gram60_left.bind (run row27719Orientation.signs 20 0x642042a7a486a26384b164b142b184b9b2616451b49054903250a386b1655261b061506121606310) = box27719_10_gram61_run0 :=
  box27719_10_gram61_run0_eq

def box27719_10_gram61 : Tree 12 := .close 20 0x642042a7a486a26384b164b142b184b9b2616451b49054903250a386b1655261b061506121606310
private theorem box27719_10_gram61_checked : box27719_10_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram61_run (by decide +kernel)

private def box27719_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram60_right.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310))).map Grid.toRows)
private def box27719_10_gram62_run0 : Option (Grid 12) := box27719_10_gram62_run0Rows.map Grid.ofRows
private theorem box27719_10_gram62_run0_eq : (box27719_10_gram60_right.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310)) = box27719_10_gram62_run0 := by decide +kernel

private theorem box27719_10_gram62_run : box27719_10_gram60_right.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310) = box27719_10_gram62_run0 :=
  box27719_10_gram62_run0_eq

def box27719_10_gram62 : Tree 12 := .close 19 0x642042a7a486a26384b164b1b49084b9b0616451b49054903250a386b165b065526150616310
private theorem box27719_10_gram62_checked : box27719_10_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram62_run (by decide +kernel)

def box27719_10_gram60 : Tree 12 := .split 2 0xb0652160 1 6 (140631616471862) box27719_10_gram61 box27719_10_gram62
private theorem box27719_10_gram60_checked : box27719_10_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram60_run box27719_10_gram60_left_eq box27719_10_gram60_right_eq box27719_10_gram61_checked box27719_10_gram62_checked

private def box27719_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram59_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_10_gram63_run0 : Option (Grid 12) := box27719_10_gram63_run0Rows.map Grid.ofRows
private theorem box27719_10_gram63_run0_eq : (box27719_10_gram59_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_10_gram63_run0 := by decide +kernel

private theorem box27719_10_gram63_run : box27719_10_gram59_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_10_gram63_run0 :=
  box27719_10_gram63_run0_eq

private def box27719_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram63_run0 0 0 1 6 (140631616471862) false).map Grid.toRows)
private def box27719_10_gram63_left : Option (Grid 12) := box27719_10_gram63_leftRows.map Grid.ofRows
private theorem box27719_10_gram63_left_eq : splitChild? row27719Orientation.signs box27719_10_gram63_run0 0 0 1 6 (140631616471862) false = box27719_10_gram63_left := by decide +kernel

private def box27719_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram63_run0 0 0 1 6 (140631616471862) true).map Grid.toRows)
private def box27719_10_gram63_right : Option (Grid 12) := box27719_10_gram63_rightRows.map Grid.ofRows
private theorem box27719_10_gram63_right_eq : splitChild? row27719Orientation.signs box27719_10_gram63_run0 0 0 1 6 (140631616471862) true = box27719_10_gram63_right := by decide +kernel

private def box27719_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram63_left.bind (run row27719Orientation.signs 23 0xa27442a7a486a26384b164b142b1b49084b9a38686b1b0616451b4905490b4103210b165b261b061506121606310))).map Grid.toRows)
private def box27719_10_gram64_run0 : Option (Grid 12) := box27719_10_gram64_run0Rows.map Grid.ofRows
private theorem box27719_10_gram64_run0_eq : (box27719_10_gram63_left.bind (run row27719Orientation.signs 23 0xa27442a7a486a26384b164b142b1b49084b9a38686b1b0616451b4905490b4103210b165b261b061506121606310)) = box27719_10_gram64_run0 := by decide +kernel

private theorem box27719_10_gram64_run : box27719_10_gram63_left.bind (run row27719Orientation.signs 23 0xa27442a7a486a26384b164b142b1b49084b9a38686b1b0616451b4905490b4103210b165b261b061506121606310) = box27719_10_gram64_run0 :=
  box27719_10_gram64_run0_eq

private def box27719_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram64_run0 0 0 0 6 (196386305661616) false).map Grid.toRows)
private def box27719_10_gram64_left : Option (Grid 12) := box27719_10_gram64_leftRows.map Grid.ofRows
private theorem box27719_10_gram64_left_eq : splitChild? row27719Orientation.signs box27719_10_gram64_run0 0 0 0 6 (196386305661616) false = box27719_10_gram64_left := by decide +kernel

private def box27719_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram64_run0 0 0 0 6 (196386305661616) true).map Grid.toRows)
private def box27719_10_gram64_right : Option (Grid 12) := box27719_10_gram64_rightRows.map Grid.ofRows
private theorem box27719_10_gram64_right_eq : splitChild? row27719Orientation.signs box27719_10_gram64_run0 0 0 0 6 (196386305661616) true = box27719_10_gram64_right := by decide +kernel

private def box27719_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram64_left.bind (run row27719Orientation.signs 11 0x6240642042a7a486a26384b164b142b1b42121606310))).map Grid.toRows)
private def box27719_10_gram65_run0 : Option (Grid 12) := box27719_10_gram65_run0Rows.map Grid.ofRows
private theorem box27719_10_gram65_run0_eq : (box27719_10_gram64_left.bind (run row27719Orientation.signs 11 0x6240642042a7a486a26384b164b142b1b42121606310)) = box27719_10_gram65_run0 := by decide +kernel

private theorem box27719_10_gram65_run : box27719_10_gram64_left.bind (run row27719Orientation.signs 11 0x6240642042a7a486a26384b164b142b1b42121606310) = box27719_10_gram65_run0 :=
  box27719_10_gram65_run0_eq

def box27719_10_gram65 : Tree 12 := .close 11 0x6240642042a7a486a26384b164b142b1b42121606310
private theorem box27719_10_gram65_checked : box27719_10_gram65.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram65_run (by decide +kernel)

private def box27719_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram64_right.bind (run row27719Orientation.signs 20 0x432121b0b2403240b42043b942a743a6a486a386b365b094a263a47284b164b142b1b42121606310))).map Grid.toRows)
private def box27719_10_gram66_run0 : Option (Grid 12) := box27719_10_gram66_run0Rows.map Grid.ofRows
private theorem box27719_10_gram66_run0_eq : (box27719_10_gram64_right.bind (run row27719Orientation.signs 20 0x432121b0b2403240b42043b942a743a6a486a386b365b094a263a47284b164b142b1b42121606310)) = box27719_10_gram66_run0 := by decide +kernel

private theorem box27719_10_gram66_run : box27719_10_gram64_right.bind (run row27719Orientation.signs 20 0x432121b0b2403240b42043b942a743a6a486a386b365b094a263a47284b164b142b1b42121606310) = box27719_10_gram66_run0 :=
  box27719_10_gram66_run0_eq

def box27719_10_gram66 : Tree 12 := .close 20 0x432121b0b2403240b42043b942a743a6a486a386b365b094a263a47284b164b142b1b42121606310
private theorem box27719_10_gram66_checked : box27719_10_gram66.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram66_run (by decide +kernel)

def box27719_10_gram64 : Tree 12 := .split 23 0xa27442a7a486a26384b164b142b1b49084b9a38686b1b0616451b4905490b4103210b165b261b061506121606310 0 6 (196386305661616) box27719_10_gram65 box27719_10_gram66
private theorem box27719_10_gram64_checked : box27719_10_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram64_run box27719_10_gram64_left_eq box27719_10_gram64_right_eq box27719_10_gram65_checked box27719_10_gram66_checked

private def box27719_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram63_right.bind (run row27719Orientation.signs 23 0x42a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b410b1655261b061506121606310))).map Grid.toRows)
private def box27719_10_gram67_run0 : Option (Grid 12) := box27719_10_gram67_run0Rows.map Grid.ofRows
private theorem box27719_10_gram67_run0_eq : (box27719_10_gram63_right.bind (run row27719Orientation.signs 23 0x42a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b410b1655261b061506121606310)) = box27719_10_gram67_run0 := by decide +kernel

private theorem box27719_10_gram67_run : box27719_10_gram63_right.bind (run row27719Orientation.signs 23 0x42a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b410b1655261b061506121606310) = box27719_10_gram67_run0 :=
  box27719_10_gram67_run0_eq

private def box27719_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram67_run0 0 0 0 6 (196386305661616) false).map Grid.toRows)
private def box27719_10_gram67_left : Option (Grid 12) := box27719_10_gram67_leftRows.map Grid.ofRows
private theorem box27719_10_gram67_left_eq : splitChild? row27719Orientation.signs box27719_10_gram67_run0 0 0 0 6 (196386305661616) false = box27719_10_gram67_left := by decide +kernel

private def box27719_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram67_run0 0 0 0 6 (196386305661616) true).map Grid.toRows)
private def box27719_10_gram67_right : Option (Grid 12) := box27719_10_gram67_rightRows.map Grid.ofRows
private theorem box27719_10_gram67_right_eq : splitChild? row27719Orientation.signs box27719_10_gram67_run0 0 0 0 6 (196386305661616) true = box27719_10_gram67_right := by decide +kernel

private def box27719_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram67_left.bind (run row27719Orientation.signs 14 0x431043b940b943a6b365a472406264b142b15361b061b42121606310))).map Grid.toRows)
private def box27719_10_gram68_run0 : Option (Grid 12) := box27719_10_gram68_run0Rows.map Grid.ofRows
private theorem box27719_10_gram68_run0_eq : (box27719_10_gram67_left.bind (run row27719Orientation.signs 14 0x431043b940b943a6b365a472406264b142b15361b061b42121606310)) = box27719_10_gram68_run0 := by decide +kernel

private theorem box27719_10_gram68_run : box27719_10_gram67_left.bind (run row27719Orientation.signs 14 0x431043b940b943a6b365a472406264b142b15361b061b42121606310) = box27719_10_gram68_run0 :=
  box27719_10_gram68_run0_eq

def box27719_10_gram68 : Tree 12 := .close 14 0x431043b940b943a6b365a472406264b142b15361b061b42121606310
private theorem box27719_10_gram68_checked : box27719_10_gram68.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram68_run (by decide +kernel)

private def box27719_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram67_right.bind (run row27719Orientation.signs 8 0x106550b2b042b261b061b241b4212160))).map Grid.toRows)
private def box27719_10_gram69_run0 : Option (Grid 12) := box27719_10_gram69_run0Rows.map Grid.ofRows
private theorem box27719_10_gram69_run0_eq : (box27719_10_gram67_right.bind (run row27719Orientation.signs 8 0x106550b2b042b261b061b241b4212160)) = box27719_10_gram69_run0 := by decide +kernel

private theorem box27719_10_gram69_run : box27719_10_gram67_right.bind (run row27719Orientation.signs 8 0x106550b2b042b261b061b241b4212160) = box27719_10_gram69_run0 :=
  box27719_10_gram69_run0_eq

def box27719_10_gram69 : Tree 12 := .close 8 0x106550b2b042b261b061b241b4212160
private theorem box27719_10_gram69_checked : box27719_10_gram69.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram69_run (by decide +kernel)

def box27719_10_gram67 : Tree 12 := .split 23 0x42a7a486a26384b164b142b1b49084b9a38686b1b261b0616451b49054903250b410b1655261b061506121606310 0 6 (196386305661616) box27719_10_gram68 box27719_10_gram69
private theorem box27719_10_gram67_checked : box27719_10_gram67.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram67_run box27719_10_gram67_left_eq box27719_10_gram67_right_eq box27719_10_gram68_checked box27719_10_gram69_checked

def box27719_10_gram63 : Tree 12 := .split 2 0xb0655061 1 6 (140631616471862) box27719_10_gram64 box27719_10_gram67
private theorem box27719_10_gram63_checked : box27719_10_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram63_run box27719_10_gram63_left_eq box27719_10_gram63_right_eq box27719_10_gram64_checked box27719_10_gram67_checked

def box27719_10_gram59 : Tree 12 := .split 2 0x54b1b165 0 6 (184920933208458) box27719_10_gram60 box27719_10_gram63
private theorem box27719_10_gram59_checked : box27719_10_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram59_run box27719_10_gram59_left_eq box27719_10_gram59_right_eq box27719_10_gram60_checked box27719_10_gram63_checked

private def box27719_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram58_right.bind (run row27719Orientation.signs 5 0xa3b8b365b16550616310))).map Grid.toRows)
private def box27719_10_gram70_run0 : Option (Grid 12) := box27719_10_gram70_run0Rows.map Grid.ofRows
private theorem box27719_10_gram70_run0_eq : (box27719_10_gram58_right.bind (run row27719Orientation.signs 5 0xa3b8b365b16550616310)) = box27719_10_gram70_run0 := by decide +kernel

private theorem box27719_10_gram70_run : box27719_10_gram58_right.bind (run row27719Orientation.signs 5 0xa3b8b365b16550616310) = box27719_10_gram70_run0 :=
  box27719_10_gram70_run0_eq

private def box27719_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram70_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27719_10_gram70_left : Option (Grid 12) := box27719_10_gram70_leftRows.map Grid.ofRows
private theorem box27719_10_gram70_left_eq : splitChild? row27719Orientation.signs box27719_10_gram70_run0 0 0 0 6 (184920933208458) false = box27719_10_gram70_left := by decide +kernel

private def box27719_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram70_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27719_10_gram70_right : Option (Grid 12) := box27719_10_gram70_rightRows.map Grid.ofRows
private theorem box27719_10_gram70_right_eq : splitChild? row27719Orientation.signs box27719_10_gram70_run0 0 0 0 6 (184920933208458) true = box27719_10_gram70_right := by decide +kernel

private def box27719_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram70_left.bind (run row27719Orientation.signs 3 0x52603210b065))).map Grid.toRows)
private def box27719_10_gram71_run0 : Option (Grid 12) := box27719_10_gram71_run0Rows.map Grid.ofRows
private theorem box27719_10_gram71_run0_eq : (box27719_10_gram70_left.bind (run row27719Orientation.signs 3 0x52603210b065)) = box27719_10_gram71_run0 := by decide +kernel

private theorem box27719_10_gram71_run : box27719_10_gram70_left.bind (run row27719Orientation.signs 3 0x52603210b065) = box27719_10_gram71_run0 :=
  box27719_10_gram71_run0_eq

private def box27719_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram71_run0 0 0 1 6 (185444990900470) false).map Grid.toRows)
private def box27719_10_gram71_left : Option (Grid 12) := box27719_10_gram71_leftRows.map Grid.ofRows
private theorem box27719_10_gram71_left_eq : splitChild? row27719Orientation.signs box27719_10_gram71_run0 0 0 1 6 (185444990900470) false = box27719_10_gram71_left := by decide +kernel

private def box27719_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram71_run0 0 0 1 6 (185444990900470) true).map Grid.toRows)
private def box27719_10_gram71_right : Option (Grid 12) := box27719_10_gram71_rightRows.map Grid.ofRows
private theorem box27719_10_gram71_right_eq : splitChild? row27719Orientation.signs box27719_10_gram71_run0 0 0 1 6 (185444990900470) true = box27719_10_gram71_right := by decide +kernel

private def box27719_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram71_left.bind (run row27719Orientation.signs 24 0x642042a7a4634062642042a7a486a26384b164b16451b4905490325084b95263b061b4903250a386b165b06150616310))).map Grid.toRows)
private def box27719_10_gram72_run0 : Option (Grid 12) := box27719_10_gram72_run0Rows.map Grid.ofRows
private theorem box27719_10_gram72_run0_eq : (box27719_10_gram71_left.bind (run row27719Orientation.signs 24 0x642042a7a4634062642042a7a486a26384b164b16451b4905490325084b95263b061b4903250a386b165b06150616310)) = box27719_10_gram72_run0 := by decide +kernel

private theorem box27719_10_gram72_run : box27719_10_gram71_left.bind (run row27719Orientation.signs 24 0x642042a7a4634062642042a7a486a26384b164b16451b4905490325084b95263b061b4903250a386b165b06150616310) = box27719_10_gram72_run0 :=
  box27719_10_gram72_run0_eq

def box27719_10_gram72 : Tree 12 := .close 24 0x642042a7a4634062642042a7a486a26384b164b16451b4905490325084b95263b061b4903250a386b165b06150616310
private theorem box27719_10_gram72_checked : box27719_10_gram72.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram72_run (by decide +kernel)

private def box27719_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram71_right.bind (run row27719Orientation.signs 12 0x645143503250526354b154103210a386b165506121606310))).map Grid.toRows)
private def box27719_10_gram73_run0 : Option (Grid 12) := box27719_10_gram73_run0Rows.map Grid.ofRows
private theorem box27719_10_gram73_run0_eq : (box27719_10_gram71_right.bind (run row27719Orientation.signs 12 0x645143503250526354b154103210a386b165506121606310)) = box27719_10_gram73_run0 := by decide +kernel

private theorem box27719_10_gram73_run : box27719_10_gram71_right.bind (run row27719Orientation.signs 12 0x645143503250526354b154103210a386b165506121606310) = box27719_10_gram73_run0 :=
  box27719_10_gram73_run0_eq

private def box27719_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram73_run0 0 0 0 6 (173455560755300) false).map Grid.toRows)
private def box27719_10_gram73_left : Option (Grid 12) := box27719_10_gram73_leftRows.map Grid.ofRows
private theorem box27719_10_gram73_left_eq : splitChild? row27719Orientation.signs box27719_10_gram73_run0 0 0 0 6 (173455560755300) false = box27719_10_gram73_left := by decide +kernel

private def box27719_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram73_run0 0 0 0 6 (173455560755300) true).map Grid.toRows)
private def box27719_10_gram73_right : Option (Grid 12) := box27719_10_gram73_rightRows.map Grid.ofRows
private theorem box27719_10_gram73_right_eq : splitChild? row27719Orientation.signs box27719_10_gram73_run0 0 0 0 6 (173455560755300) true = box27719_10_gram73_right := by decide +kernel

private def box27719_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram73_left.bind (run row27719Orientation.signs 27 0x54212130542042a7a463a26352634352645153213250213064205410321042a7a386a463a263526340b1b06150615321216064106310))).map Grid.toRows)
private def box27719_10_gram74_run0 : Option (Grid 12) := box27719_10_gram74_run0Rows.map Grid.ofRows
private theorem box27719_10_gram74_run0_eq : (box27719_10_gram73_left.bind (run row27719Orientation.signs 27 0x54212130542042a7a463a26352634352645153213250213064205410321042a7a386a463a263526340b1b06150615321216064106310)) = box27719_10_gram74_run0 := by decide +kernel

private theorem box27719_10_gram74_run : box27719_10_gram73_left.bind (run row27719Orientation.signs 27 0x54212130542042a7a463a26352634352645153213250213064205410321042a7a386a463a263526340b1b06150615321216064106310) = box27719_10_gram74_run0 :=
  box27719_10_gram74_run0_eq

def box27719_10_gram74 : Tree 12 := .close 27 0x54212130542042a7a463a26352634352645153213250213064205410321042a7a386a463a263526340b1b06150615321216064106310
private theorem box27719_10_gram74_checked : box27719_10_gram74.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram74_run (by decide +kernel)

private def box27719_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram73_right.bind (run row27719Orientation.signs 22 0x60426451542042a7a463435264516420542042a7a463a2635263645154903250a38690535062532121606310))).map Grid.toRows)
private def box27719_10_gram75_run0 : Option (Grid 12) := box27719_10_gram75_run0Rows.map Grid.ofRows
private theorem box27719_10_gram75_run0_eq : (box27719_10_gram73_right.bind (run row27719Orientation.signs 22 0x60426451542042a7a463435264516420542042a7a463a2635263645154903250a38690535062532121606310)) = box27719_10_gram75_run0 := by decide +kernel

private theorem box27719_10_gram75_run : box27719_10_gram73_right.bind (run row27719Orientation.signs 22 0x60426451542042a7a463435264516420542042a7a463a2635263645154903250a38690535062532121606310) = box27719_10_gram75_run0 :=
  box27719_10_gram75_run0_eq

def box27719_10_gram75 : Tree 12 := .close 22 0x60426451542042a7a463435264516420542042a7a463a2635263645154903250a38690535062532121606310
private theorem box27719_10_gram75_checked : box27719_10_gram75.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram75_run (by decide +kernel)

def box27719_10_gram73 : Tree 12 := .split 12 0x645143503250526354b154103210a386b165506121606310 0 6 (173455560755300) box27719_10_gram74 box27719_10_gram75
private theorem box27719_10_gram73_checked : box27719_10_gram73.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram73_run box27719_10_gram73_left_eq box27719_10_gram73_right_eq box27719_10_gram74_checked box27719_10_gram75_checked

def box27719_10_gram71 : Tree 12 := .split 3 0x52603210b065 1 6 (185444990900470) box27719_10_gram72 box27719_10_gram73
private theorem box27719_10_gram71_checked : box27719_10_gram71.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram71_run box27719_10_gram71_left_eq box27719_10_gram71_right_eq box27719_10_gram72_checked box27719_10_gram73_checked

private def box27719_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram70_right.bind (run row27719Orientation.signs 8 0xb0655062526352603210506221606310))).map Grid.toRows)
private def box27719_10_gram76_run0 : Option (Grid 12) := box27719_10_gram76_run0Rows.map Grid.ofRows
private theorem box27719_10_gram76_run0_eq : (box27719_10_gram70_right.bind (run row27719Orientation.signs 8 0xb0655062526352603210506221606310)) = box27719_10_gram76_run0 := by decide +kernel

private theorem box27719_10_gram76_run : box27719_10_gram70_right.bind (run row27719Orientation.signs 8 0xb0655062526352603210506221606310) = box27719_10_gram76_run0 :=
  box27719_10_gram76_run0_eq

private def box27719_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram76_run0 0 0 1 6 (185444990900470) false).map Grid.toRows)
private def box27719_10_gram76_left : Option (Grid 12) := box27719_10_gram76_leftRows.map Grid.ofRows
private theorem box27719_10_gram76_left_eq : splitChild? row27719Orientation.signs box27719_10_gram76_run0 0 0 1 6 (185444990900470) false = box27719_10_gram76_left := by decide +kernel

private def box27719_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram76_run0 0 0 1 6 (185444990900470) true).map Grid.toRows)
private def box27719_10_gram76_right : Option (Grid 12) := box27719_10_gram76_rightRows.map Grid.ofRows
private theorem box27719_10_gram76_right_eq : splitChild? row27719Orientation.signs box27719_10_gram76_run0 0 0 1 6 (185444990900470) true = box27719_10_gram76_right := by decide +kernel

private def box27719_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram76_left.bind (run row27719Orientation.signs 26 0x43b1b365216552635321216552635321325084b92165526350625321b490526354b1b0613250b410b1655263b061506121606310))).map Grid.toRows)
private def box27719_10_gram77_run0 : Option (Grid 12) := box27719_10_gram77_run0Rows.map Grid.ofRows
private theorem box27719_10_gram77_run0_eq : (box27719_10_gram76_left.bind (run row27719Orientation.signs 26 0x43b1b365216552635321216552635321325084b92165526350625321b490526354b1b0613250b410b1655263b061506121606310)) = box27719_10_gram77_run0 := by decide +kernel

private theorem box27719_10_gram77_run : box27719_10_gram76_left.bind (run row27719Orientation.signs 26 0x43b1b365216552635321216552635321325084b92165526350625321b490526354b1b0613250b410b1655263b061506121606310) = box27719_10_gram77_run0 :=
  box27719_10_gram77_run0_eq

private def box27719_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram77_run0 0 0 0 6 (196386305661616) false).map Grid.toRows)
private def box27719_10_gram77_left : Option (Grid 12) := box27719_10_gram77_leftRows.map Grid.ofRows
private theorem box27719_10_gram77_left_eq : splitChild? row27719Orientation.signs box27719_10_gram77_run0 0 0 0 6 (196386305661616) false = box27719_10_gram77_left := by decide +kernel

private def box27719_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram77_run0 0 0 0 6 (196386305661616) true).map Grid.toRows)
private def box27719_10_gram77_right : Option (Grid 12) := box27719_10_gram77_rightRows.map Grid.ofRows
private theorem box27719_10_gram77_right_eq : splitChild? row27719Orientation.signs box27719_10_gram77_run0 0 0 0 6 (196386305661616) true = box27719_10_gram77_right := by decide +kernel

private def box27719_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram77_left.bind (run row27719Orientation.signs 19 0x642042a7a463a263a65364b16451b4905490325043b9a386b3659053b0615061532121606310))).map Grid.toRows)
private def box27719_10_gram78_run0 : Option (Grid 12) := box27719_10_gram78_run0Rows.map Grid.ofRows
private theorem box27719_10_gram78_run0_eq : (box27719_10_gram77_left.bind (run row27719Orientation.signs 19 0x642042a7a463a263a65364b16451b4905490325043b9a386b3659053b0615061532121606310)) = box27719_10_gram78_run0 := by decide +kernel

private theorem box27719_10_gram78_run : box27719_10_gram77_left.bind (run row27719Orientation.signs 19 0x642042a7a463a263a65364b16451b4905490325043b9a386b3659053b0615061532121606310) = box27719_10_gram78_run0 :=
  box27719_10_gram78_run0_eq

def box27719_10_gram78 : Tree 12 := .close 19 0x642042a7a463a263a65364b16451b4905490325043b9a386b3659053b0615061532121606310
private theorem box27719_10_gram78_checked : box27719_10_gram78.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram78_run (by decide +kernel)

private def box27719_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram77_right.bind (run row27719Orientation.signs 25 0x5421542042a7a486a2635263a653506284b164b1645142315321b49054903250a3862165b065526390535062532121606310))).map Grid.toRows)
private def box27719_10_gram79_run0 : Option (Grid 12) := box27719_10_gram79_run0Rows.map Grid.ofRows
private theorem box27719_10_gram79_run0_eq : (box27719_10_gram77_right.bind (run row27719Orientation.signs 25 0x5421542042a7a486a2635263a653506284b164b1645142315321b49054903250a3862165b065526390535062532121606310)) = box27719_10_gram79_run0 := by decide +kernel

private theorem box27719_10_gram79_run : box27719_10_gram77_right.bind (run row27719Orientation.signs 25 0x5421542042a7a486a2635263a653506284b164b1645142315321b49054903250a3862165b065526390535062532121606310) = box27719_10_gram79_run0 :=
  box27719_10_gram79_run0_eq

def box27719_10_gram79 : Tree 12 := .close 25 0x5421542042a7a486a2635263a653506284b164b1645142315321b49054903250a3862165b065526390535062532121606310
private theorem box27719_10_gram79_checked : box27719_10_gram79.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram79_run (by decide +kernel)

def box27719_10_gram77 : Tree 12 := .split 26 0x43b1b365216552635321216552635321325084b92165526350625321b490526354b1b0613250b410b1655263b061506121606310 0 6 (196386305661616) box27719_10_gram78 box27719_10_gram79
private theorem box27719_10_gram77_checked : box27719_10_gram77.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram77_run box27719_10_gram77_left_eq box27719_10_gram77_right_eq box27719_10_gram78_checked box27719_10_gram79_checked

private def box27719_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram76_right.bind (run row27719Orientation.signs 16 0x2165b0655263506253212165526354b1b4103210b1652165b065526350616310))).map Grid.toRows)
private def box27719_10_gram80_run0 : Option (Grid 12) := box27719_10_gram80_run0Rows.map Grid.ofRows
private theorem box27719_10_gram80_run0_eq : (box27719_10_gram76_right.bind (run row27719Orientation.signs 16 0x2165b0655263506253212165526354b1b4103210b1652165b065526350616310)) = box27719_10_gram80_run0 := by decide +kernel

private theorem box27719_10_gram80_run : box27719_10_gram76_right.bind (run row27719Orientation.signs 16 0x2165b0655263506253212165526354b1b4103210b1652165b065526350616310) = box27719_10_gram80_run0 :=
  box27719_10_gram80_run0_eq

private def box27719_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram80_run0 0 0 0 6 (196386305661616) false).map Grid.toRows)
private def box27719_10_gram80_left : Option (Grid 12) := box27719_10_gram80_leftRows.map Grid.ofRows
private theorem box27719_10_gram80_left_eq : splitChild? row27719Orientation.signs box27719_10_gram80_run0 0 0 0 6 (196386305661616) false = box27719_10_gram80_left := by decide +kernel

private def box27719_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram80_run0 0 0 0 6 (196386305661616) true).map Grid.toRows)
private def box27719_10_gram80_right : Option (Grid 12) := box27719_10_gram80_rightRows.map Grid.ofRows
private theorem box27719_10_gram80_right_eq : splitChild? row27719Orientation.signs box27719_10_gram80_run0 0 0 0 6 (196386305661616) true = box27719_10_gram80_right := by decide +kernel

private def box27719_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram80_left.bind (run row27719Orientation.signs 32 0x5421542042a7a486846364516420542042a7a486a253506284b16451b4904350b06552639053506254b15321b4905490321084b9a3862165b0655263905350615321b490216063103210))).map Grid.toRows)
private def box27719_10_gram81_run0 : Option (Grid 12) := box27719_10_gram81_run0Rows.map Grid.ofRows
private theorem box27719_10_gram81_run0_eq : (box27719_10_gram80_left.bind (run row27719Orientation.signs 32 0x5421542042a7a486846364516420542042a7a486a253506284b16451b4904350b06552639053506254b15321b4905490321084b9a3862165b0655263905350615321b490216063103210)) = box27719_10_gram81_run0 := by decide +kernel

private def box27719_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram81_run0.bind (run row27719Orientation.signs 5 0x5421542042a7a4868463))).map Grid.toRows)
private def box27719_10_gram81_run32 : Option (Grid 12) := box27719_10_gram81_run32Rows.map Grid.ofRows
private theorem box27719_10_gram81_run32_eq : (box27719_10_gram81_run0.bind (run row27719Orientation.signs 5 0x5421542042a7a4868463)) = box27719_10_gram81_run32 := by decide +kernel

private theorem box27719_10_gram81_run : box27719_10_gram80_left.bind (run row27719Orientation.signs 37 0x5421542042a7a486846364516420542042a7a486a253506284b16451b4904350b06552639053506254b15321b4905490321084b9a3862165b0655263905350615321b490216063103210) = box27719_10_gram81_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0x5421542042a7a486846364516420542042a7a486a253506284b16451b4904350b06552639053506254b15321b4905490321084b9a3862165b0655263905350615321b490216063103210 box27719_10_gram81_run0_eq (box27719_10_gram81_run32_eq)

def box27719_10_gram81 : Tree 12 := .close 37 0x5421542042a7a486846364516420542042a7a486a253506284b16451b4904350b06552639053506254b15321b4905490321084b9a3862165b0655263905350615321b490216063103210
private theorem box27719_10_gram81_checked : box27719_10_gram81.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram81_run (by decide +kernel)

private def box27719_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram80_right.bind (run row27719Orientation.signs 32 0x604264514051542042a7a486a253506284b164515321502142b0b49054903210b2652165526390535062b251b0515321b0215021321084b9a386b2652165526350625321b490216063103210))).map Grid.toRows)
private def box27719_10_gram82_run0 : Option (Grid 12) := box27719_10_gram82_run0Rows.map Grid.ofRows
private theorem box27719_10_gram82_run0_eq : (box27719_10_gram80_right.bind (run row27719Orientation.signs 32 0x604264514051542042a7a486a253506284b164515321502142b0b49054903210b2652165526390535062b251b0515321b0215021321084b9a386b2652165526350625321b490216063103210)) = box27719_10_gram82_run0 := by decide +kernel

private def box27719_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram82_run0.bind (run row27719Orientation.signs 6 0x604264514051542042a7a486))).map Grid.toRows)
private def box27719_10_gram82_run32 : Option (Grid 12) := box27719_10_gram82_run32Rows.map Grid.ofRows
private theorem box27719_10_gram82_run32_eq : (box27719_10_gram82_run0.bind (run row27719Orientation.signs 6 0x604264514051542042a7a486)) = box27719_10_gram82_run32 := by decide +kernel

private theorem box27719_10_gram82_run : box27719_10_gram80_right.bind (run row27719Orientation.signs 38 0x604264514051542042a7a486a253506284b164515321502142b0b49054903210b2652165526390535062b251b0515321b0215021321084b9a386b2652165526350625321b490216063103210) = box27719_10_gram82_run32 :=
  run_from_eq row27719Orientation.signs 32 6 0x604264514051542042a7a486a253506284b164515321502142b0b49054903210b2652165526390535062b251b0515321b0215021321084b9a386b2652165526350625321b490216063103210 box27719_10_gram82_run0_eq (box27719_10_gram82_run32_eq)

def box27719_10_gram82 : Tree 12 := .close 38 0x604264514051542042a7a486a253506284b164515321502142b0b49054903210b2652165526390535062b251b0515321b0215021321084b9a386b2652165526350625321b490216063103210
private theorem box27719_10_gram82_checked : box27719_10_gram82.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram82_run (by decide +kernel)

def box27719_10_gram80 : Tree 12 := .split 16 0x2165b0655263506253212165526354b1b4103210b1652165b065526350616310 0 6 (196386305661616) box27719_10_gram81 box27719_10_gram82
private theorem box27719_10_gram80_checked : box27719_10_gram80.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram80_run box27719_10_gram80_left_eq box27719_10_gram80_right_eq box27719_10_gram81_checked box27719_10_gram82_checked

def box27719_10_gram76 : Tree 12 := .split 8 0xb0655062526352603210506221606310 1 6 (185444990900470) box27719_10_gram77 box27719_10_gram80
private theorem box27719_10_gram76_checked : box27719_10_gram76.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram70_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram76_run box27719_10_gram76_left_eq box27719_10_gram76_right_eq box27719_10_gram77_checked box27719_10_gram80_checked

def box27719_10_gram70 : Tree 12 := .split 5 0xa3b8b365b16550616310 0 6 (184920933208458) box27719_10_gram71 box27719_10_gram76
private theorem box27719_10_gram70_checked : box27719_10_gram70.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram70_run box27719_10_gram70_left_eq box27719_10_gram70_right_eq box27719_10_gram71_checked box27719_10_gram76_checked

def box27719_10_gram58 : Tree 12 := .split 0 0x0 1 6 (163038303686166) box27719_10_gram59 box27719_10_gram70
private theorem box27719_10_gram58_checked : box27719_10_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram58_run box27719_10_gram58_left_eq box27719_10_gram58_right_eq box27719_10_gram59_checked box27719_10_gram70_checked

def box27719_10_gram44 : Tree 12 := .split 0 0x0 0 6 (161990188302143) box27719_10_gram45 box27719_10_gram58
theorem box27719_10_gram44_checked : box27719_10_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram44_run box27719_10_gram44_left_eq box27719_10_gram44_right_eq box27719_10_gram45_checked box27719_10_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
