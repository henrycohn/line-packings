module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram548_left.bind (run row27686Orientation.signs 24 0x984080a38493a031a9409740981080a3a1739741a03140319230a0738073914387a1a37143719541a9317031327071a3))).map Grid.toRows)
private def box27686_20_gram549_run0 : Option (Grid 12) := box27686_20_gram549_run0Rows.map Grid.ofRows
private theorem box27686_20_gram549_run0_eq : (box27686_20_gram548_left.bind (run row27686Orientation.signs 24 0x984080a38493a031a9409740981080a3a1739741a03140319230a0738073914387a1a37143719541a9317031327071a3)) = box27686_20_gram549_run0 := by decide +kernel

private theorem box27686_20_gram549_run : box27686_20_gram548_left.bind (run row27686Orientation.signs 24 0x984080a38493a031a9409740981080a3a1739741a03140319230a0738073914387a1a37143719541a9317031327071a3) = box27686_20_gram549_run0 :=
  box27686_20_gram549_run0_eq

private def box27686_20_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram549_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram549_left : Option (Grid 12) := box27686_20_gram549_leftRows.map Grid.ofRows
private theorem box27686_20_gram549_left_eq : splitChild? row27686Orientation.signs box27686_20_gram549_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram549_left := by decide +kernel

private def box27686_20_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram549_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram549_right : Option (Grid 12) := box27686_20_gram549_rightRows.map Grid.ofRows
private theorem box27686_20_gram549_right_eq : splitChild? row27686Orientation.signs box27686_20_gram549_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram549_right := by decide +kernel

private def box27686_20_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram549_left.bind (run row27686Orientation.signs 32 0x85b995b8b5a8ba98ba93ba83a97398739573857387a185a175a153719740b3a8b39887a375a381a390a3a9839873a173a3717031974097a387a371a370a3a983a371))).map Grid.toRows)
private def box27686_20_gram550_run0 : Option (Grid 12) := box27686_20_gram550_run0Rows.map Grid.ofRows
private theorem box27686_20_gram550_run0_eq : (box27686_20_gram549_left.bind (run row27686Orientation.signs 32 0x85b995b8b5a8ba98ba93ba83a97398739573857387a185a175a153719740b3a8b39887a375a381a390a3a9839873a173a3717031974097a387a371a370a3a983a371)) = box27686_20_gram550_run0 := by decide +kernel

private def box27686_20_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram550_run0.bind (run row27686Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box27686_20_gram550_run32 : Option (Grid 12) := box27686_20_gram550_run32Rows.map Grid.ofRows
private theorem box27686_20_gram550_run32_eq : (box27686_20_gram550_run0.bind (run row27686Orientation.signs 1 0x85b9)) = box27686_20_gram550_run32 := by decide +kernel

private theorem box27686_20_gram550_run : box27686_20_gram549_left.bind (run row27686Orientation.signs 33 0x85b995b8b5a8ba98ba93ba83a97398739573857387a185a175a153719740b3a8b39887a375a381a390a3a9839873a173a3717031974097a387a371a370a3a983a371) = box27686_20_gram550_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x85b995b8b5a8ba98ba93ba83a97398739573857387a185a175a153719740b3a8b39887a375a381a390a3a9839873a173a3717031974097a387a371a370a3a983a371 box27686_20_gram550_run0_eq (box27686_20_gram550_run32_eq)

def box27686_20_gram550 : Tree 12 := .close 33 0x85b995b8b5a8ba98ba93ba83a97398739573857387a185a175a153719740b3a8b39887a375a381a390a3a9839873a173a3717031974097a387a371a370a3a983a371
private theorem box27686_20_gram550_checked : box27686_20_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram549_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram550_run (by decide +kernel)

private def box27686_20_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram549_right.bind (run row27686Orientation.signs 10 0x9173a4713270974090a3a983a973a073a3717031))).map Grid.toRows)
private def box27686_20_gram551_run0 : Option (Grid 12) := box27686_20_gram551_run0Rows.map Grid.ofRows
private theorem box27686_20_gram551_run0_eq : (box27686_20_gram549_right.bind (run row27686Orientation.signs 10 0x9173a4713270974090a3a983a973a073a3717031)) = box27686_20_gram551_run0 := by decide +kernel

private theorem box27686_20_gram551_run : box27686_20_gram549_right.bind (run row27686Orientation.signs 10 0x9173a4713270974090a3a983a973a073a3717031) = box27686_20_gram551_run0 :=
  box27686_20_gram551_run0_eq

private def box27686_20_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram551_run0 0 0 1 10 (170873096699166) false).map Grid.toRows)
private def box27686_20_gram551_left : Option (Grid 12) := box27686_20_gram551_leftRows.map Grid.ofRows
private theorem box27686_20_gram551_left_eq : splitChild? row27686Orientation.signs box27686_20_gram551_run0 0 0 1 10 (170873096699166) false = box27686_20_gram551_left := by decide +kernel

private def box27686_20_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram551_run0 0 0 1 10 (170873096699166) true).map Grid.toRows)
private def box27686_20_gram551_right : Option (Grid 12) := box27686_20_gram551_rightRows.map Grid.ofRows
private theorem box27686_20_gram551_right_eq : splitChild? row27686Orientation.signs box27686_20_gram551_run0 0 0 1 10 (170873096699166) true = box27686_20_gram551_right := by decide +kernel

private def box27686_20_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram551_left.bind (run row27686Orientation.signs 32 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a890a3a273ba8132a0b193b783a27332a0a940b39897839873a27387a15371a03132a0b3a887a375a381a3a9839783a2735371a34132a087a3a27375a1a471a341))).map Grid.toRows)
private def box27686_20_gram552_run0 : Option (Grid 12) := box27686_20_gram552_run0Rows.map Grid.ofRows
private theorem box27686_20_gram552_run0_eq : (box27686_20_gram551_left.bind (run row27686Orientation.signs 32 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a890a3a273ba8132a0b193b783a27332a0a940b39897839873a27387a15371a03132a0b3a887a375a381a3a9839783a2735371a34132a087a3a27375a1a471a341)) = box27686_20_gram552_run0 := by decide +kernel

private def box27686_20_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram552_run0.bind (run row27686Orientation.signs 32 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a8))).map Grid.toRows)
private def box27686_20_gram552_run32 : Option (Grid 12) := box27686_20_gram552_run32Rows.map Grid.ofRows
private theorem box27686_20_gram552_run32_eq : (box27686_20_gram552_run0.bind (run row27686Orientation.signs 32 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a8)) = box27686_20_gram552_run32 := by decide +kernel

private def box27686_20_gram552_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram552_run32.bind (run row27686Orientation.signs 12 0xb198b193b375b573b792b26592a3b5735273b79232a0b265))).map Grid.toRows)
private def box27686_20_gram552_run64 : Option (Grid 12) := box27686_20_gram552_run64Rows.map Grid.ofRows
private theorem box27686_20_gram552_run64_eq : (box27686_20_gram552_run32.bind (run row27686Orientation.signs 12 0xb198b193b375b573b792b26592a3b5735273b79232a0b265)) = box27686_20_gram552_run64 := by decide +kernel

private theorem box27686_20_gram552_run : box27686_20_gram551_left.bind (run row27686Orientation.signs 76 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a890a3a273ba8132a0b193b783a27332a0a940b39897839873a27387a15371a03132a0b3a887a375a381a3a9839783a2735371a34132a087a3a27375a1a471a341) = box27686_20_gram552_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a890a3a273ba8132a0b193b783a27332a0a940b39897839873a27387a15371a03132a0b3a887a375a381a3a9839783a2735371a34132a087a3a27375a1a471a341 box27686_20_gram552_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a8 box27686_20_gram552_run32_eq (box27686_20_gram552_run64_eq))

private def box27686_20_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram552_run64 0 0 1 7 (-107167786943772) false).map Grid.toRows)
private def box27686_20_gram552_left : Option (Grid 12) := box27686_20_gram552_leftRows.map Grid.ofRows
private theorem box27686_20_gram552_left_eq : splitChild? row27686Orientation.signs box27686_20_gram552_run64 0 0 1 7 (-107167786943772) false = box27686_20_gram552_left := by decide +kernel

private def box27686_20_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram552_run64 0 0 1 7 (-107167786943772) true).map Grid.toRows)
private def box27686_20_gram552_right : Option (Grid 12) := box27686_20_gram552_rightRows.map Grid.ofRows
private theorem box27686_20_gram552_right_eq : splitChild? row27686Orientation.signs box27686_20_gram552_run64 0 0 1 7 (-107167786943772) true = box27686_20_gram552_right := by decide +kernel

private def box27686_20_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram552_left.bind (run row27686Orientation.signs 27 0x52b6b5735273b792b56292a03270a9409740a9b8b7a8b2a8b375b26590a3b573a2738273527375a182a1ba81b781a471a37153717031))).map Grid.toRows)
private def box27686_20_gram553_run0 : Option (Grid 12) := box27686_20_gram553_run0Rows.map Grid.ofRows
private theorem box27686_20_gram553_run0_eq : (box27686_20_gram552_left.bind (run row27686Orientation.signs 27 0x52b6b5735273b792b56292a03270a9409740a9b8b7a8b2a8b375b26590a3b573a2738273527375a182a1ba81b781a471a37153717031)) = box27686_20_gram553_run0 := by decide +kernel

private theorem box27686_20_gram553_run : box27686_20_gram552_left.bind (run row27686Orientation.signs 27 0x52b6b5735273b792b56292a03270a9409740a9b8b7a8b2a8b375b26590a3b573a2738273527375a182a1ba81b781a471a37153717031) = box27686_20_gram553_run0 :=
  box27686_20_gram553_run0_eq

def box27686_20_gram553 : Tree 12 := .close 27 0x52b6b5735273b792b56292a03270a9409740a9b8b7a8b2a8b375b26590a3b573a2738273527375a182a1ba81b781a471a37153717031
private theorem box27686_20_gram553_checked : box27686_20_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram553_run (by decide +kernel)

private def box27686_20_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram552_right.bind (run row27686Orientation.signs 18 0x52b6b5735273b792537192a032a0a9b8b7a8b2a8b265b573a273827375a182a1ba81a371))).map Grid.toRows)
private def box27686_20_gram554_run0 : Option (Grid 12) := box27686_20_gram554_run0Rows.map Grid.ofRows
private theorem box27686_20_gram554_run0_eq : (box27686_20_gram552_right.bind (run row27686Orientation.signs 18 0x52b6b5735273b792537192a032a0a9b8b7a8b2a8b265b573a273827375a182a1ba81a371)) = box27686_20_gram554_run0 := by decide +kernel

private theorem box27686_20_gram554_run : box27686_20_gram552_right.bind (run row27686Orientation.signs 18 0x52b6b5735273b792537192a032a0a9b8b7a8b2a8b265b573a273827375a182a1ba81a371) = box27686_20_gram554_run0 :=
  box27686_20_gram554_run0_eq

def box27686_20_gram554 : Tree 12 := .close 18 0x52b6b5735273b792537192a032a0a9b8b7a8b2a8b265b573a273827375a182a1ba81a371
private theorem box27686_20_gram554_checked : box27686_20_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram554_run (by decide +kernel)

def box27686_20_gram552 : Tree 12 := .split 76 0xb198b193b375b573b792b26592a3b5735273b79232a0b265b573b792b26592a3b573a2735273b79232a0b7a8b26592a3b573a2735273b792ba8192a032a0a9409140b26592a390a3b193b573a273527332a0a9409140b7a890a3a273ba8132a0b193b783a27332a0a940b39897839873a27387a15371a03132a0b3a887a375a381a3a9839783a2735371a34132a087a3a27375a1a471a341 1 7 (-107167786943772) box27686_20_gram553 box27686_20_gram554
private theorem box27686_20_gram552_checked : box27686_20_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram552_run box27686_20_gram552_left_eq box27686_20_gram552_right_eq box27686_20_gram553_checked box27686_20_gram554_checked

private def box27686_20_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram551_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_20_gram555_run0 : Option (Grid 12) := box27686_20_gram555_run0Rows.map Grid.ofRows
private theorem box27686_20_gram555_run0_eq : (box27686_20_gram551_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_20_gram555_run0 := by decide +kernel

private theorem box27686_20_gram555_run : box27686_20_gram551_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_20_gram555_run0 :=
  box27686_20_gram555_run0_eq

def box27686_20_gram555 : Tree 12 := .close 1 0xa531
private theorem box27686_20_gram555_checked : box27686_20_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram555_run (by decide +kernel)

def box27686_20_gram551 : Tree 12 := .split 10 0x9173a4713270974090a3a983a973a073a3717031 1 10 (170873096699166) box27686_20_gram552 box27686_20_gram555
private theorem box27686_20_gram551_checked : box27686_20_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram549_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram551_run box27686_20_gram551_left_eq box27686_20_gram551_right_eq box27686_20_gram552_checked box27686_20_gram555_checked

def box27686_20_gram549 : Tree 12 := .split 24 0x984080a38493a031a9409740981080a3a1739741a03140319230a0738073914387a1a37143719541a9317031327071a3 3 7 (-18052787215374) box27686_20_gram550 box27686_20_gram551
theorem box27686_20_gram549_checked : box27686_20_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram548_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram549_run box27686_20_gram549_left_eq box27686_20_gram549_right_eq box27686_20_gram550_checked box27686_20_gram551_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
