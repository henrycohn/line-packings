module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05.Bounds

/-! # Gram checks for row 29512 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_5_gram32_run : box29512_5_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram0_right

private def box29512_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram0_right 0 0 0 8 (114756288986714) false).map Grid.toRows)
private def box29512_5_gram32_left : Option (Grid 12) := box29512_5_gram32_leftRows.map Grid.ofRows
private theorem box29512_5_gram32_left_eq : splitChild? row29512Orientation.signs box29512_5_gram0_right 0 0 0 8 (114756288986714) false = box29512_5_gram32_left := by decide +kernel

private def box29512_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram0_right 0 0 0 8 (114756288986714) true).map Grid.toRows)
private def box29512_5_gram32_right : Option (Grid 12) := box29512_5_gram32_rightRows.map Grid.ofRows
private theorem box29512_5_gram32_right_eq : splitChild? row29512Orientation.signs box29512_5_gram0_right 0 0 0 8 (114756288986714) true = box29512_5_gram32_right := by decide +kernel

private def box29512_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram32_left.bind (run row29512Orientation.signs 17 0x806585a383718541874081a454a3a1408140a374a0748130a7848470837087408720))).map Grid.toRows)
private def box29512_5_gram33_run0 : Option (Grid 12) := box29512_5_gram33_run0Rows.map Grid.ofRows
private theorem box29512_5_gram33_run0_eq : (box29512_5_gram32_left.bind (run row29512Orientation.signs 17 0x806585a383718541874081a454a3a1408140a374a0748130a7848470837087408720)) = box29512_5_gram33_run0 := by decide +kernel

private theorem box29512_5_gram33_run : box29512_5_gram32_left.bind (run row29512Orientation.signs 17 0x806585a383718541874081a454a3a1408140a374a0748130a7848470837087408720) = box29512_5_gram33_run0 :=
  box29512_5_gram33_run0_eq

def box29512_5_gram33 : Tree 12 := .close 17 0x806585a383718541874081a454a3a1408140a374a0748130a7848470837087408720
private theorem box29512_5_gram33_checked : box29512_5_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram33_run (by decide +kernel)

private theorem box29512_5_gram34_run : box29512_5_gram32_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram32_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram32_right

private def box29512_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram32_right 0 0 4 8 (-65738790323292) false).map Grid.toRows)
private def box29512_5_gram34_left : Option (Grid 12) := box29512_5_gram34_leftRows.map Grid.ofRows
private theorem box29512_5_gram34_left_eq : splitChild? row29512Orientation.signs box29512_5_gram32_right 0 0 4 8 (-65738790323292) false = box29512_5_gram34_left := by decide +kernel

private def box29512_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram32_right 0 0 4 8 (-65738790323292) true).map Grid.toRows)
private def box29512_5_gram34_right : Option (Grid 12) := box29512_5_gram34_rightRows.map Grid.ofRows
private theorem box29512_5_gram34_right_eq : splitChild? row29512Orientation.signs box29512_5_gram32_right 0 0 4 8 (-65738790323292) true = box29512_5_gram34_right := by decide +kernel

private theorem box29512_5_gram35_run : box29512_5_gram34_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram34_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram34_left

private def box29512_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram34_left 0 0 0 8 (160380393783412) false).map Grid.toRows)
private def box29512_5_gram35_left : Option (Grid 12) := box29512_5_gram35_leftRows.map Grid.ofRows
private theorem box29512_5_gram35_left_eq : splitChild? row29512Orientation.signs box29512_5_gram34_left 0 0 0 8 (160380393783412) false = box29512_5_gram35_left := by decide +kernel

private def box29512_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram34_left 0 0 0 8 (160380393783412) true).map Grid.toRows)
private def box29512_5_gram35_right : Option (Grid 12) := box29512_5_gram35_rightRows.map Grid.ofRows
private theorem box29512_5_gram35_right_eq : splitChild? row29512Orientation.signs box29512_5_gram34_left 0 0 0 8 (160380393783412) true = box29512_5_gram35_right := by decide +kernel

private theorem box29512_5_gram36_run : box29512_5_gram35_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram35_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram35_left

private def box29512_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram35_left 0 0 4 8 (-89116408366095) false).map Grid.toRows)
private def box29512_5_gram36_left : Option (Grid 12) := box29512_5_gram36_leftRows.map Grid.ofRows
private theorem box29512_5_gram36_left_eq : splitChild? row29512Orientation.signs box29512_5_gram35_left 0 0 4 8 (-89116408366095) false = box29512_5_gram36_left := by decide +kernel

private def box29512_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram35_left 0 0 4 8 (-89116408366095) true).map Grid.toRows)
private def box29512_5_gram36_right : Option (Grid 12) := box29512_5_gram36_rightRows.map Grid.ofRows
private theorem box29512_5_gram36_right_eq : splitChild? row29512Orientation.signs box29512_5_gram35_left 0 0 4 8 (-89116408366095) true = box29512_5_gram36_right := by decide +kernel

private theorem box29512_5_gram37_run : box29512_5_gram36_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram36_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram36_left

private def box29512_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram36_left 0 0 0 8 (137568341385063) false).map Grid.toRows)
private def box29512_5_gram37_left : Option (Grid 12) := box29512_5_gram37_leftRows.map Grid.ofRows
private theorem box29512_5_gram37_left_eq : splitChild? row29512Orientation.signs box29512_5_gram36_left 0 0 0 8 (137568341385063) false = box29512_5_gram37_left := by decide +kernel

private def box29512_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram36_left 0 0 0 8 (137568341385063) true).map Grid.toRows)
private def box29512_5_gram37_right : Option (Grid 12) := box29512_5_gram37_rightRows.map Grid.ofRows
private theorem box29512_5_gram37_right_eq : splitChild? row29512Orientation.signs box29512_5_gram36_left 0 0 0 8 (137568341385063) true = box29512_5_gram37_right := by decide +kernel

private def box29512_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram37_left.bind (run row29512Orientation.signs 9 0xa08770a4a784a0847084a082874242808720))).map Grid.toRows)
private def box29512_5_gram38_run0 : Option (Grid 12) := box29512_5_gram38_run0Rows.map Grid.ofRows
private theorem box29512_5_gram38_run0_eq : (box29512_5_gram37_left.bind (run row29512Orientation.signs 9 0xa08770a4a784a0847084a082874242808720)) = box29512_5_gram38_run0 := by decide +kernel

private theorem box29512_5_gram38_run : box29512_5_gram37_left.bind (run row29512Orientation.signs 9 0xa08770a4a784a0847084a082874242808720) = box29512_5_gram38_run0 :=
  box29512_5_gram38_run0_eq

def box29512_5_gram38 : Tree 12 := .close 9 0xa08770a4a784a0847084a082874242808720
private theorem box29512_5_gram38_checked : box29512_5_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram38_run (by decide +kernel)

private def box29512_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram37_right.bind (run row29512Orientation.signs 5 0x40a8a084a082a2844280))).map Grid.toRows)
private def box29512_5_gram39_run0 : Option (Grid 12) := box29512_5_gram39_run0Rows.map Grid.ofRows
private theorem box29512_5_gram39_run0_eq : (box29512_5_gram37_right.bind (run row29512Orientation.signs 5 0x40a8a084a082a2844280)) = box29512_5_gram39_run0 := by decide +kernel

private theorem box29512_5_gram39_run : box29512_5_gram37_right.bind (run row29512Orientation.signs 5 0x40a8a084a082a2844280) = box29512_5_gram39_run0 :=
  box29512_5_gram39_run0_eq

def box29512_5_gram39 : Tree 12 := .close 5 0x40a8a084a082a2844280
private theorem box29512_5_gram39_checked : box29512_5_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram39_run (by decide +kernel)

def box29512_5_gram37 : Tree 12 := .split 0 0x0 0 8 (137568341385063) box29512_5_gram38 box29512_5_gram39
private theorem box29512_5_gram37_checked : box29512_5_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram37_run box29512_5_gram37_left_eq box29512_5_gram37_right_eq box29512_5_gram38_checked box29512_5_gram39_checked

private def box29512_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram36_right.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280))).map Grid.toRows)
private def box29512_5_gram40_run0 : Option (Grid 12) := box29512_5_gram40_run0Rows.map Grid.ofRows
private theorem box29512_5_gram40_run0_eq : (box29512_5_gram36_right.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280)) = box29512_5_gram40_run0 := by decide +kernel

private theorem box29512_5_gram40_run : box29512_5_gram36_right.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280) = box29512_5_gram40_run0 :=
  box29512_5_gram40_run0_eq

private def box29512_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram40_run0 0 0 0 8 (137568341385063) false).map Grid.toRows)
private def box29512_5_gram40_left : Option (Grid 12) := box29512_5_gram40_leftRows.map Grid.ofRows
private theorem box29512_5_gram40_left_eq : splitChild? row29512Orientation.signs box29512_5_gram40_run0 0 0 0 8 (137568341385063) false = box29512_5_gram40_left := by decide +kernel

private def box29512_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram40_run0 0 0 0 8 (137568341385063) true).map Grid.toRows)
private def box29512_5_gram40_right : Option (Grid 12) := box29512_5_gram40_rightRows.map Grid.ofRows
private theorem box29512_5_gram40_right_eq : splitChild? row29512Orientation.signs box29512_5_gram40_run0 0 0 0 8 (137568341385063) true = box29512_5_gram40_right := by decide +kernel

private def box29512_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram40_left.bind (run row29512Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29512_5_gram41_run0 : Option (Grid 12) := box29512_5_gram41_run0Rows.map Grid.ofRows
private theorem box29512_5_gram41_run0_eq : (box29512_5_gram40_left.bind (run row29512Orientation.signs 1 0x8740)) = box29512_5_gram41_run0 := by decide +kernel

private theorem box29512_5_gram41_run : box29512_5_gram40_left.bind (run row29512Orientation.signs 1 0x8740) = box29512_5_gram41_run0 :=
  box29512_5_gram41_run0_eq

def box29512_5_gram41 : Tree 12 := .close 1 0x8740
private theorem box29512_5_gram41_checked : box29512_5_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram41_run (by decide +kernel)

private def box29512_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram40_right.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_5_gram42_run0 : Option (Grid 12) := box29512_5_gram42_run0Rows.map Grid.ofRows
private theorem box29512_5_gram42_run0_eq : (box29512_5_gram40_right.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_5_gram42_run0 := by decide +kernel

private theorem box29512_5_gram42_run : box29512_5_gram40_right.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_5_gram42_run0 :=
  box29512_5_gram42_run0_eq

def box29512_5_gram42 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_5_gram42_checked : box29512_5_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram42_run (by decide +kernel)

def box29512_5_gram40 : Tree 12 := .split 5 0x87a4a740a082a2844280 0 8 (137568341385063) box29512_5_gram41 box29512_5_gram42
private theorem box29512_5_gram40_checked : box29512_5_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram40_run box29512_5_gram40_left_eq box29512_5_gram40_right_eq box29512_5_gram41_checked box29512_5_gram42_checked

def box29512_5_gram36 : Tree 12 := .split 0 0x0 4 8 (-89116408366095) box29512_5_gram37 box29512_5_gram40
private theorem box29512_5_gram36_checked : box29512_5_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram36_run box29512_5_gram36_left_eq box29512_5_gram36_right_eq box29512_5_gram37_checked box29512_5_gram40_checked

private theorem box29512_5_gram43_run : box29512_5_gram35_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram35_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram35_right

private def box29512_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram35_right 0 0 4 8 (-89116408366095) false).map Grid.toRows)
private def box29512_5_gram43_left : Option (Grid 12) := box29512_5_gram43_leftRows.map Grid.ofRows
private theorem box29512_5_gram43_left_eq : splitChild? row29512Orientation.signs box29512_5_gram35_right 0 0 4 8 (-89116408366095) false = box29512_5_gram43_left := by decide +kernel

private def box29512_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram35_right 0 0 4 8 (-89116408366095) true).map Grid.toRows)
private def box29512_5_gram43_right : Option (Grid 12) := box29512_5_gram43_rightRows.map Grid.ofRows
private theorem box29512_5_gram43_right_eq : splitChild? row29512Orientation.signs box29512_5_gram35_right 0 0 4 8 (-89116408366095) true = box29512_5_gram43_right := by decide +kernel

private def box29512_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram43_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_5_gram44_run0 : Option (Grid 12) := box29512_5_gram44_run0Rows.map Grid.ofRows
private theorem box29512_5_gram44_run0_eq : (box29512_5_gram43_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_5_gram44_run0 := by decide +kernel

private theorem box29512_5_gram44_run : box29512_5_gram43_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_5_gram44_run0 :=
  box29512_5_gram44_run0_eq

private def box29512_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram44_run0 0 0 0 8 (183192446181761) false).map Grid.toRows)
private def box29512_5_gram44_left : Option (Grid 12) := box29512_5_gram44_leftRows.map Grid.ofRows
private theorem box29512_5_gram44_left_eq : splitChild? row29512Orientation.signs box29512_5_gram44_run0 0 0 0 8 (183192446181761) false = box29512_5_gram44_left := by decide +kernel

private def box29512_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram44_run0 0 0 0 8 (183192446181761) true).map Grid.toRows)
private def box29512_5_gram44_right : Option (Grid 12) := box29512_5_gram44_rightRows.map Grid.ofRows
private theorem box29512_5_gram44_right_eq : splitChild? row29512Orientation.signs box29512_5_gram44_run0 0 0 0 8 (183192446181761) true = box29512_5_gram44_right := by decide +kernel

private def box29512_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram44_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_5_gram45_run0 : Option (Grid 12) := box29512_5_gram45_run0Rows.map Grid.ofRows
private theorem box29512_5_gram45_run0_eq : (box29512_5_gram44_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_5_gram45_run0 := by decide +kernel

private theorem box29512_5_gram45_run : box29512_5_gram44_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_5_gram45_run0 :=
  box29512_5_gram45_run0_eq

private def box29512_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram45_run0 0 0 4 8 (-100805217387497) false).map Grid.toRows)
private def box29512_5_gram45_left : Option (Grid 12) := box29512_5_gram45_leftRows.map Grid.ofRows
private theorem box29512_5_gram45_left_eq : splitChild? row29512Orientation.signs box29512_5_gram45_run0 0 0 4 8 (-100805217387497) false = box29512_5_gram45_left := by decide +kernel

private def box29512_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram45_run0 0 0 4 8 (-100805217387497) true).map Grid.toRows)
private def box29512_5_gram45_right : Option (Grid 12) := box29512_5_gram45_rightRows.map Grid.ofRows
private theorem box29512_5_gram45_right_eq : splitChild? row29512Orientation.signs box29512_5_gram45_run0 0 0 4 8 (-100805217387497) true = box29512_5_gram45_right := by decide +kernel

private def box29512_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram45_left.bind (run row29512Orientation.signs 18 0xa165a684648161a581a4a1846487a1876187a784647276818740a6858731428083408140))).map Grid.toRows)
private def box29512_5_gram46_run0 : Option (Grid 12) := box29512_5_gram46_run0Rows.map Grid.ofRows
private theorem box29512_5_gram46_run0_eq : (box29512_5_gram45_left.bind (run row29512Orientation.signs 18 0xa165a684648161a581a4a1846487a1876187a784647276818740a6858731428083408140)) = box29512_5_gram46_run0 := by decide +kernel

private theorem box29512_5_gram46_run : box29512_5_gram45_left.bind (run row29512Orientation.signs 18 0xa165a684648161a581a4a1846487a1876187a784647276818740a6858731428083408140) = box29512_5_gram46_run0 :=
  box29512_5_gram46_run0_eq

def box29512_5_gram46 : Tree 12 := .close 18 0xa165a684648161a581a4a1846487a1876187a784647276818740a6858731428083408140
private theorem box29512_5_gram46_checked : box29512_5_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram46_run (by decide +kernel)

private def box29512_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram45_right.bind (run row29512Orientation.signs 32 0xa06560a450a4a68450a364a154a153a1a651a341a041a1406487618761a5a16581a4a653768164816381a651a041a340a140a13061877184a0847682a08287406320a28487314280328083408140))).map Grid.toRows)
private def box29512_5_gram47_run0 : Option (Grid 12) := box29512_5_gram47_run0Rows.map Grid.ofRows
private theorem box29512_5_gram47_run0_eq : (box29512_5_gram45_right.bind (run row29512Orientation.signs 32 0xa06560a450a4a68450a364a154a153a1a651a341a041a1406487618761a5a16581a4a653768164816381a651a041a340a140a13061877184a0847682a08287406320a28487314280328083408140)) = box29512_5_gram47_run0 := by decide +kernel

private def box29512_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram47_run0.bind (run row29512Orientation.signs 7 0xa06560a450a4a68450a364a154a1))).map Grid.toRows)
private def box29512_5_gram47_run32 : Option (Grid 12) := box29512_5_gram47_run32Rows.map Grid.ofRows
private theorem box29512_5_gram47_run32_eq : (box29512_5_gram47_run0.bind (run row29512Orientation.signs 7 0xa06560a450a4a68450a364a154a1)) = box29512_5_gram47_run32 := by decide +kernel

private theorem box29512_5_gram47_run : box29512_5_gram45_right.bind (run row29512Orientation.signs 39 0xa06560a450a4a68450a364a154a153a1a651a341a041a1406487618761a5a16581a4a653768164816381a651a041a340a140a13061877184a0847682a08287406320a28487314280328083408140) = box29512_5_gram47_run32 :=
  run_from_eq row29512Orientation.signs 32 7 0xa06560a450a4a68450a364a154a153a1a651a341a041a1406487618761a5a16581a4a653768164816381a651a041a340a140a13061877184a0847682a08287406320a28487314280328083408140 box29512_5_gram47_run0_eq (box29512_5_gram47_run32_eq)

def box29512_5_gram47 : Tree 12 := .close 39 0xa06560a450a4a68450a364a154a153a1a651a341a041a1406487618761a5a16581a4a653768164816381a651a041a340a140a13061877184a0847682a08287406320a28487314280328083408140
private theorem box29512_5_gram47_checked : box29512_5_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram47_run (by decide +kernel)

def box29512_5_gram45 : Tree 12 := .split 1 0x8130 4 8 (-100805217387497) box29512_5_gram46 box29512_5_gram47
private theorem box29512_5_gram45_checked : box29512_5_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram45_run box29512_5_gram45_left_eq box29512_5_gram45_right_eq box29512_5_gram46_checked box29512_5_gram47_checked

private def box29512_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram44_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_5_gram48_run0 : Option (Grid 12) := box29512_5_gram48_run0Rows.map Grid.ofRows
private theorem box29512_5_gram48_run0_eq : (box29512_5_gram44_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_5_gram48_run0 := by decide +kernel

private theorem box29512_5_gram48_run : box29512_5_gram44_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_5_gram48_run0 :=
  box29512_5_gram48_run0_eq

private def box29512_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram48_run0 0 0 4 8 (-100805217387497) false).map Grid.toRows)
private def box29512_5_gram48_left : Option (Grid 12) := box29512_5_gram48_leftRows.map Grid.ofRows
private theorem box29512_5_gram48_left_eq : splitChild? row29512Orientation.signs box29512_5_gram48_run0 0 0 4 8 (-100805217387497) false = box29512_5_gram48_left := by decide +kernel

private def box29512_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram48_run0 0 0 4 8 (-100805217387497) true).map Grid.toRows)
private def box29512_5_gram48_right : Option (Grid 12) := box29512_5_gram48_rightRows.map Grid.ofRows
private theorem box29512_5_gram48_right_eq : splitChild? row29512Orientation.signs box29512_5_gram48_run0 0 0 4 8 (-100805217387497) true = box29512_5_gram48_right := by decide +kernel

private theorem box29512_5_gram49_run : box29512_5_gram48_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram48_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram48_left

private def box29512_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram48_left 0 0 0 8 (194598472380935) false).map Grid.toRows)
private def box29512_5_gram49_left : Option (Grid 12) := box29512_5_gram49_leftRows.map Grid.ofRows
private theorem box29512_5_gram49_left_eq : splitChild? row29512Orientation.signs box29512_5_gram48_left 0 0 0 8 (194598472380935) false = box29512_5_gram49_left := by decide +kernel

private def box29512_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram48_left 0 0 0 8 (194598472380935) true).map Grid.toRows)
private def box29512_5_gram49_right : Option (Grid 12) := box29512_5_gram49_rightRows.map Grid.ofRows
private theorem box29512_5_gram49_right_eq : splitChild? row29512Orientation.signs box29512_5_gram48_left 0 0 0 8 (194598472380935) true = box29512_5_gram49_right := by decide +kernel

private def box29512_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram49_left.bind (run row29512Orientation.signs 19 0x817661a5a165a68476816481618761a5a685a184647276818740a187a7848742428081408130))).map Grid.toRows)
private def box29512_5_gram50_run0 : Option (Grid 12) := box29512_5_gram50_run0Rows.map Grid.ofRows
private theorem box29512_5_gram50_run0_eq : (box29512_5_gram49_left.bind (run row29512Orientation.signs 19 0x817661a5a165a68476816481618761a5a685a184647276818740a187a7848742428081408130)) = box29512_5_gram50_run0 := by decide +kernel

private theorem box29512_5_gram50_run : box29512_5_gram49_left.bind (run row29512Orientation.signs 19 0x817661a5a165a68476816481618761a5a685a184647276818740a187a7848742428081408130) = box29512_5_gram50_run0 :=
  box29512_5_gram50_run0_eq

def box29512_5_gram50 : Tree 12 := .close 19 0x817661a5a165a68476816481618761a5a685a184647276818740a187a7848742428081408130
private theorem box29512_5_gram50_checked : box29512_5_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram50_run (by decide +kernel)

private def box29512_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram49_right.bind (run row29512Orientation.signs 14 0x6451618761a5a685a184a13287402130a28487424280328081408130))).map Grid.toRows)
private def box29512_5_gram51_run0 : Option (Grid 12) := box29512_5_gram51_run0Rows.map Grid.ofRows
private theorem box29512_5_gram51_run0_eq : (box29512_5_gram49_right.bind (run row29512Orientation.signs 14 0x6451618761a5a685a184a13287402130a28487424280328081408130)) = box29512_5_gram51_run0 := by decide +kernel

private theorem box29512_5_gram51_run : box29512_5_gram49_right.bind (run row29512Orientation.signs 14 0x6451618761a5a685a184a13287402130a28487424280328081408130) = box29512_5_gram51_run0 :=
  box29512_5_gram51_run0_eq

private def box29512_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram51_run0 0 0 4 8 (-106649621898198) false).map Grid.toRows)
private def box29512_5_gram51_left : Option (Grid 12) := box29512_5_gram51_leftRows.map Grid.ofRows
private theorem box29512_5_gram51_left_eq : splitChild? row29512Orientation.signs box29512_5_gram51_run0 0 0 4 8 (-106649621898198) false = box29512_5_gram51_left := by decide +kernel

private def box29512_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram51_run0 0 0 4 8 (-106649621898198) true).map Grid.toRows)
private def box29512_5_gram51_right : Option (Grid 12) := box29512_5_gram51_rightRows.map Grid.ofRows
private theorem box29512_5_gram51_right_eq : splitChild? row29512Orientation.signs box29512_5_gram51_run0 0 0 4 8 (-106649621898198) true = box29512_5_gram51_right := by decide +kernel

private def box29512_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram51_left.bind (run row29512Orientation.signs 11 0x87618741718661a5a165a68464727681648142808140))).map Grid.toRows)
private def box29512_5_gram52_run0 : Option (Grid 12) := box29512_5_gram52_run0Rows.map Grid.ofRows
private theorem box29512_5_gram52_run0_eq : (box29512_5_gram51_left.bind (run row29512Orientation.signs 11 0x87618741718661a5a165a68464727681648142808140)) = box29512_5_gram52_run0 := by decide +kernel

private theorem box29512_5_gram52_run : box29512_5_gram51_left.bind (run row29512Orientation.signs 11 0x87618741718661a5a165a68464727681648142808140) = box29512_5_gram52_run0 :=
  box29512_5_gram52_run0_eq

def box29512_5_gram52 : Tree 12 := .close 11 0x87618741718661a5a165a68464727681648142808140
private theorem box29512_5_gram52_checked : box29512_5_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram52_run (by decide +kernel)

private def box29512_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram51_right.bind (run row29512Orientation.signs 11 0x7041718661a5a165a684647276816481428087408140))).map Grid.toRows)
private def box29512_5_gram53_run0 : Option (Grid 12) := box29512_5_gram53_run0Rows.map Grid.ofRows
private theorem box29512_5_gram53_run0_eq : (box29512_5_gram51_right.bind (run row29512Orientation.signs 11 0x7041718661a5a165a684647276816481428087408140)) = box29512_5_gram53_run0 := by decide +kernel

private theorem box29512_5_gram53_run : box29512_5_gram51_right.bind (run row29512Orientation.signs 11 0x7041718661a5a165a684647276816481428087408140) = box29512_5_gram53_run0 :=
  box29512_5_gram53_run0_eq

def box29512_5_gram53 : Tree 12 := .close 11 0x7041718661a5a165a684647276816481428087408140
private theorem box29512_5_gram53_checked : box29512_5_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram53_run (by decide +kernel)

def box29512_5_gram51 : Tree 12 := .split 14 0x6451618761a5a685a184a13287402130a28487424280328081408130 4 8 (-106649621898198) box29512_5_gram52 box29512_5_gram53
private theorem box29512_5_gram51_checked : box29512_5_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram51_run box29512_5_gram51_left_eq box29512_5_gram51_right_eq box29512_5_gram52_checked box29512_5_gram53_checked

def box29512_5_gram49 : Tree 12 := .split 0 0x0 0 8 (194598472380935) box29512_5_gram50 box29512_5_gram51
private theorem box29512_5_gram49_checked : box29512_5_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram49_run box29512_5_gram49_left_eq box29512_5_gram49_right_eq box29512_5_gram50_checked box29512_5_gram51_checked

private theorem box29512_5_gram54_run : box29512_5_gram48_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram48_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram48_right

private def box29512_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram48_right 0 0 0 8 (194598472380935) false).map Grid.toRows)
private def box29512_5_gram54_left : Option (Grid 12) := box29512_5_gram54_leftRows.map Grid.ofRows
private theorem box29512_5_gram54_left_eq : splitChild? row29512Orientation.signs box29512_5_gram48_right 0 0 0 8 (194598472380935) false = box29512_5_gram54_left := by decide +kernel

private def box29512_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram48_right 0 0 0 8 (194598472380935) true).map Grid.toRows)
private def box29512_5_gram54_right : Option (Grid 12) := box29512_5_gram54_rightRows.map Grid.ofRows
private theorem box29512_5_gram54_right_eq : splitChild? row29512Orientation.signs box29512_5_gram48_right 0 0 0 8 (194598472380935) true = box29512_5_gram54_right := by decide +kernel

private def box29512_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram54_left.bind (run row29512Orientation.signs 20 0x817661a5a68476816481a6516487618761a5a184647276818740a187a685a7848742428081408130))).map Grid.toRows)
private def box29512_5_gram55_run0 : Option (Grid 12) := box29512_5_gram55_run0Rows.map Grid.ofRows
private theorem box29512_5_gram55_run0_eq : (box29512_5_gram54_left.bind (run row29512Orientation.signs 20 0x817661a5a68476816481a6516487618761a5a184647276818740a187a685a7848742428081408130)) = box29512_5_gram55_run0 := by decide +kernel

private theorem box29512_5_gram55_run : box29512_5_gram54_left.bind (run row29512Orientation.signs 20 0x817661a5a68476816481a6516487618761a5a184647276818740a187a685a7848742428081408130) = box29512_5_gram55_run0 :=
  box29512_5_gram55_run0_eq

def box29512_5_gram55 : Tree 12 := .close 20 0x817661a5a68476816481a6516487618761a5a184647276818740a187a685a7848742428081408130
private theorem box29512_5_gram55_checked : box29512_5_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram55_run (by decide +kernel)

private def box29512_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram54_right.bind (run row29512Orientation.signs 23 0x817661a5a6846472648176b996b7648797b696817681618761a5a685a184a17497818740a7848742428081408130))).map Grid.toRows)
private def box29512_5_gram56_run0 : Option (Grid 12) := box29512_5_gram56_run0Rows.map Grid.ofRows
private theorem box29512_5_gram56_run0_eq : (box29512_5_gram54_right.bind (run row29512Orientation.signs 23 0x817661a5a6846472648176b996b7648797b696817681618761a5a685a184a17497818740a7848742428081408130)) = box29512_5_gram56_run0 := by decide +kernel

private theorem box29512_5_gram56_run : box29512_5_gram54_right.bind (run row29512Orientation.signs 23 0x817661a5a6846472648176b996b7648797b696817681618761a5a685a184a17497818740a7848742428081408130) = box29512_5_gram56_run0 :=
  box29512_5_gram56_run0_eq

def box29512_5_gram56 : Tree 12 := .close 23 0x817661a5a6846472648176b996b7648797b696817681618761a5a685a184a17497818740a7848742428081408130
private theorem box29512_5_gram56_checked : box29512_5_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram56_run (by decide +kernel)

def box29512_5_gram54 : Tree 12 := .split 0 0x0 0 8 (194598472380935) box29512_5_gram55 box29512_5_gram56
private theorem box29512_5_gram54_checked : box29512_5_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram54_run box29512_5_gram54_left_eq box29512_5_gram54_right_eq box29512_5_gram55_checked box29512_5_gram56_checked

def box29512_5_gram48 : Tree 12 := .split 1 0x8320 4 8 (-100805217387497) box29512_5_gram49 box29512_5_gram54
private theorem box29512_5_gram48_checked : box29512_5_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram48_run box29512_5_gram48_left_eq box29512_5_gram48_right_eq box29512_5_gram49_checked box29512_5_gram54_checked

def box29512_5_gram44 : Tree 12 := .split 1 0x8374 0 8 (183192446181761) box29512_5_gram45 box29512_5_gram48
private theorem box29512_5_gram44_checked : box29512_5_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram44_run box29512_5_gram44_left_eq box29512_5_gram44_right_eq box29512_5_gram45_checked box29512_5_gram48_checked

private theorem box29512_5_gram57_run : box29512_5_gram43_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram43_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram43_right

private def box29512_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram43_right 0 0 0 8 (183192446181761) false).map Grid.toRows)
private def box29512_5_gram57_left : Option (Grid 12) := box29512_5_gram57_leftRows.map Grid.ofRows
private theorem box29512_5_gram57_left_eq : splitChild? row29512Orientation.signs box29512_5_gram43_right 0 0 0 8 (183192446181761) false = box29512_5_gram57_left := by decide +kernel

private def box29512_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram43_right 0 0 0 8 (183192446181761) true).map Grid.toRows)
private def box29512_5_gram57_right : Option (Grid 12) := box29512_5_gram57_rightRows.map Grid.ofRows
private theorem box29512_5_gram57_right_eq : splitChild? row29512Orientation.signs box29512_5_gram43_right 0 0 0 8 (183192446181761) true = box29512_5_gram57_right := by decide +kernel

private def box29512_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram57_left.bind (run row29512Orientation.signs 23 0x817661a581a47681a651a14081a761a5a165a184a084a651a041a1876187a7847184768187408731834081408130))).map Grid.toRows)
private def box29512_5_gram58_run0 : Option (Grid 12) := box29512_5_gram58_run0Rows.map Grid.ofRows
private theorem box29512_5_gram58_run0_eq : (box29512_5_gram57_left.bind (run row29512Orientation.signs 23 0x817661a581a47681a651a14081a761a5a165a184a084a651a041a1876187a7847184768187408731834081408130)) = box29512_5_gram58_run0 := by decide +kernel

private theorem box29512_5_gram58_run : box29512_5_gram57_left.bind (run row29512Orientation.signs 23 0x817661a581a47681a651a14081a761a5a165a184a084a651a041a1876187a7847184768187408731834081408130) = box29512_5_gram58_run0 :=
  box29512_5_gram58_run0_eq

def box29512_5_gram58 : Tree 12 := .close 23 0x817661a581a47681a651a14081a761a5a165a184a084a651a041a1876187a7847184768187408731834081408130
private theorem box29512_5_gram58_checked : box29512_5_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram58_run (by decide +kernel)

private def box29512_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram57_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_5_gram59_run0 : Option (Grid 12) := box29512_5_gram59_run0Rows.map Grid.ofRows
private theorem box29512_5_gram59_run0_eq : (box29512_5_gram57_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_5_gram59_run0 := by decide +kernel

private theorem box29512_5_gram59_run : box29512_5_gram57_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_5_gram59_run0 :=
  box29512_5_gram59_run0_eq

private def box29512_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram59_run0 0 0 4 8 (-77427599344694) false).map Grid.toRows)
private def box29512_5_gram59_left : Option (Grid 12) := box29512_5_gram59_leftRows.map Grid.ofRows
private theorem box29512_5_gram59_left_eq : splitChild? row29512Orientation.signs box29512_5_gram59_run0 0 0 4 8 (-77427599344694) false = box29512_5_gram59_left := by decide +kernel

private def box29512_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram59_run0 0 0 4 8 (-77427599344694) true).map Grid.toRows)
private def box29512_5_gram59_right : Option (Grid 12) := box29512_5_gram59_rightRows.map Grid.ofRows
private theorem box29512_5_gram59_right_eq : splitChild? row29512Orientation.signs box29512_5_gram59_run0 0 0 4 8 (-77427599344694) true = box29512_5_gram59_right := by decide +kernel

private def box29512_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram59_left.bind (run row29512Orientation.signs 3 0x873183408140))).map Grid.toRows)
private def box29512_5_gram60_run0 : Option (Grid 12) := box29512_5_gram60_run0Rows.map Grid.ofRows
private theorem box29512_5_gram60_run0_eq : (box29512_5_gram59_left.bind (run row29512Orientation.signs 3 0x873183408140)) = box29512_5_gram60_run0 := by decide +kernel

private theorem box29512_5_gram60_run : box29512_5_gram59_left.bind (run row29512Orientation.signs 3 0x873183408140) = box29512_5_gram60_run0 :=
  box29512_5_gram60_run0_eq

private def box29512_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram60_run0 0 0 0 8 (194598472380935) false).map Grid.toRows)
private def box29512_5_gram60_left : Option (Grid 12) := box29512_5_gram60_leftRows.map Grid.ofRows
private theorem box29512_5_gram60_left_eq : splitChild? row29512Orientation.signs box29512_5_gram60_run0 0 0 0 8 (194598472380935) false = box29512_5_gram60_left := by decide +kernel

private def box29512_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram60_run0 0 0 0 8 (194598472380935) true).map Grid.toRows)
private def box29512_5_gram60_right : Option (Grid 12) := box29512_5_gram60_rightRows.map Grid.ofRows
private theorem box29512_5_gram60_right_eq : splitChild? row29512Orientation.signs box29512_5_gram60_run0 0 0 0 8 (194598472380935) true = box29512_5_gram60_right := by decide +kernel

private def box29512_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram60_left.bind (run row29512Orientation.signs 15 0xa165a684648161a5a1846487a1876187a685a78464727681428087408140))).map Grid.toRows)
private def box29512_5_gram61_run0 : Option (Grid 12) := box29512_5_gram61_run0Rows.map Grid.ofRows
private theorem box29512_5_gram61_run0_eq : (box29512_5_gram60_left.bind (run row29512Orientation.signs 15 0xa165a684648161a5a1846487a1876187a685a78464727681428087408140)) = box29512_5_gram61_run0 := by decide +kernel

private theorem box29512_5_gram61_run : box29512_5_gram60_left.bind (run row29512Orientation.signs 15 0xa165a684648161a5a1846487a1876187a685a78464727681428087408140) = box29512_5_gram61_run0 :=
  box29512_5_gram61_run0_eq

def box29512_5_gram61 : Tree 12 := .close 15 0xa165a684648161a5a1846487a1876187a685a78464727681428087408140
private theorem box29512_5_gram61_checked : box29512_5_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram61_run (by decide +kernel)

private def box29512_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram60_right.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a1848740a187a685a784874242808140))).map Grid.toRows)
private def box29512_5_gram62_run0 : Option (Grid 12) := box29512_5_gram62_run0Rows.map Grid.ofRows
private theorem box29512_5_gram62_run0_eq : (box29512_5_gram60_right.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a1848740a187a685a784874242808140)) = box29512_5_gram62_run0 := by decide +kernel

private theorem box29512_5_gram62_run : box29512_5_gram60_right.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a1848740a187a685a784874242808140) = box29512_5_gram62_run0 :=
  box29512_5_gram62_run0_eq

def box29512_5_gram62 : Tree 12 := .close 15 0x76b996b797b697819681768161a5a1848740a187a685a784874242808140
private theorem box29512_5_gram62_checked : box29512_5_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram62_run (by decide +kernel)

def box29512_5_gram60 : Tree 12 := .split 3 0x873183408140 0 8 (194598472380935) box29512_5_gram61 box29512_5_gram62
private theorem box29512_5_gram60_checked : box29512_5_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram60_run box29512_5_gram60_left_eq box29512_5_gram60_right_eq box29512_5_gram61_checked box29512_5_gram62_checked

private def box29512_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram59_right.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a184a187a685a7848740873183408140))).map Grid.toRows)
private def box29512_5_gram63_run0 : Option (Grid 12) := box29512_5_gram63_run0Rows.map Grid.ofRows
private theorem box29512_5_gram63_run0_eq : (box29512_5_gram59_right.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a184a187a685a7848740873183408140)) = box29512_5_gram63_run0 := by decide +kernel

private theorem box29512_5_gram63_run : box29512_5_gram59_right.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a184a187a685a7848740873183408140) = box29512_5_gram63_run0 :=
  box29512_5_gram63_run0_eq

def box29512_5_gram63 : Tree 12 := .close 15 0x76b996b797b697819681768161a5a184a187a685a7848740873183408140
private theorem box29512_5_gram63_checked : box29512_5_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram63_run (by decide +kernel)

def box29512_5_gram59 : Tree 12 := .split 2 0x81308320 4 8 (-77427599344694) box29512_5_gram60 box29512_5_gram63
private theorem box29512_5_gram59_checked : box29512_5_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram59_run box29512_5_gram59_left_eq box29512_5_gram59_right_eq box29512_5_gram60_checked box29512_5_gram63_checked

def box29512_5_gram57 : Tree 12 := .split 0 0x0 0 8 (183192446181761) box29512_5_gram58 box29512_5_gram59
private theorem box29512_5_gram57_checked : box29512_5_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram57_run box29512_5_gram57_left_eq box29512_5_gram57_right_eq box29512_5_gram58_checked box29512_5_gram59_checked

def box29512_5_gram43 : Tree 12 := .split 0 0x0 4 8 (-89116408366095) box29512_5_gram44 box29512_5_gram57
private theorem box29512_5_gram43_checked : box29512_5_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram43_run box29512_5_gram43_left_eq box29512_5_gram43_right_eq box29512_5_gram44_checked box29512_5_gram57_checked

def box29512_5_gram35 : Tree 12 := .split 0 0x0 0 8 (160380393783412) box29512_5_gram36 box29512_5_gram43
private theorem box29512_5_gram35_checked : box29512_5_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram35_run box29512_5_gram35_left_eq box29512_5_gram35_right_eq box29512_5_gram36_checked box29512_5_gram43_checked

private theorem box29512_5_gram64_run : box29512_5_gram34_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram34_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram34_right

private def box29512_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram34_right 0 0 0 8 (160380393783412) false).map Grid.toRows)
private def box29512_5_gram64_left : Option (Grid 12) := box29512_5_gram64_leftRows.map Grid.ofRows
private theorem box29512_5_gram64_left_eq : splitChild? row29512Orientation.signs box29512_5_gram34_right 0 0 0 8 (160380393783412) false = box29512_5_gram64_left := by decide +kernel

private def box29512_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram34_right 0 0 0 8 (160380393783412) true).map Grid.toRows)
private def box29512_5_gram64_right : Option (Grid 12) := box29512_5_gram64_rightRows.map Grid.ofRows
private theorem box29512_5_gram64_right_eq : splitChild? row29512Orientation.signs box29512_5_gram34_right 0 0 0 8 (160380393783412) true = box29512_5_gram64_right := by decide +kernel

private def box29512_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram64_left.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_5_gram65_run0 : Option (Grid 12) := box29512_5_gram65_run0Rows.map Grid.ofRows
private theorem box29512_5_gram65_run0_eq : (box29512_5_gram64_left.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_5_gram65_run0 := by decide +kernel

private theorem box29512_5_gram65_run : box29512_5_gram64_left.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_5_gram65_run0 :=
  box29512_5_gram65_run0_eq

def box29512_5_gram65 : Tree 12 := .close 3 0x847242808740
private theorem box29512_5_gram65_checked : box29512_5_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram65_run (by decide +kernel)

private theorem box29512_5_gram66_run : box29512_5_gram64_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram64_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram64_right

private def box29512_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram64_right 0 0 4 8 (-42361172280489) false).map Grid.toRows)
private def box29512_5_gram66_left : Option (Grid 12) := box29512_5_gram66_leftRows.map Grid.ofRows
private theorem box29512_5_gram66_left_eq : splitChild? row29512Orientation.signs box29512_5_gram64_right 0 0 4 8 (-42361172280489) false = box29512_5_gram66_left := by decide +kernel

private def box29512_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram64_right 0 0 4 8 (-42361172280489) true).map Grid.toRows)
private def box29512_5_gram66_right : Option (Grid 12) := box29512_5_gram66_rightRows.map Grid.ofRows
private theorem box29512_5_gram66_right_eq : splitChild? row29512Orientation.signs box29512_5_gram64_right 0 0 4 8 (-42361172280489) true = box29512_5_gram66_right := by decide +kernel

private theorem box29512_5_gram67_run : box29512_5_gram66_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram66_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram66_left

private def box29512_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram66_left 0 0 0 8 (183192446181761) false).map Grid.toRows)
private def box29512_5_gram67_left : Option (Grid 12) := box29512_5_gram67_leftRows.map Grid.ofRows
private theorem box29512_5_gram67_left_eq : splitChild? row29512Orientation.signs box29512_5_gram66_left 0 0 0 8 (183192446181761) false = box29512_5_gram67_left := by decide +kernel

private def box29512_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram66_left 0 0 0 8 (183192446181761) true).map Grid.toRows)
private def box29512_5_gram67_right : Option (Grid 12) := box29512_5_gram67_rightRows.map Grid.ofRows
private theorem box29512_5_gram67_right_eq : splitChild? row29512Orientation.signs box29512_5_gram66_left 0 0 0 8 (183192446181761) true = box29512_5_gram67_right := by decide +kernel

private def box29512_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram67_left.bind (run row29512Orientation.signs 20 0xa165a184a6538470634064876387a18761876087a784718470848374768287408742428081408130))).map Grid.toRows)
private def box29512_5_gram68_run0 : Option (Grid 12) := box29512_5_gram68_run0Rows.map Grid.ofRows
private theorem box29512_5_gram68_run0_eq : (box29512_5_gram67_left.bind (run row29512Orientation.signs 20 0xa165a184a6538470634064876387a18761876087a784718470848374768287408742428081408130)) = box29512_5_gram68_run0 := by decide +kernel

private theorem box29512_5_gram68_run : box29512_5_gram67_left.bind (run row29512Orientation.signs 20 0xa165a184a6538470634064876387a18761876087a784718470848374768287408742428081408130) = box29512_5_gram68_run0 :=
  box29512_5_gram68_run0_eq

def box29512_5_gram68 : Tree 12 := .close 20 0xa165a184a6538470634064876387a18761876087a784718470848374768287408742428081408130
private theorem box29512_5_gram68_checked : box29512_5_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram67_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram68_run (by decide +kernel)

private def box29512_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram67_right.bind (run row29512Orientation.signs 26 0x867176b996b797b661a596817681a14096b761a5a165a184a0849781a1876187a087a78471847682874087424280814081308320))).map Grid.toRows)
private def box29512_5_gram69_run0 : Option (Grid 12) := box29512_5_gram69_run0Rows.map Grid.ofRows
private theorem box29512_5_gram69_run0_eq : (box29512_5_gram67_right.bind (run row29512Orientation.signs 26 0x867176b996b797b661a596817681a14096b761a5a165a184a0849781a1876187a087a78471847682874087424280814081308320)) = box29512_5_gram69_run0 := by decide +kernel

private theorem box29512_5_gram69_run : box29512_5_gram67_right.bind (run row29512Orientation.signs 26 0x867176b996b797b661a596817681a14096b761a5a165a184a0849781a1876187a087a78471847682874087424280814081308320) = box29512_5_gram69_run0 :=
  box29512_5_gram69_run0_eq

def box29512_5_gram69 : Tree 12 := .close 26 0x867176b996b797b661a596817681a14096b761a5a165a184a0849781a1876187a087a78471847682874087424280814081308320
private theorem box29512_5_gram69_checked : box29512_5_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram67_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram69_run (by decide +kernel)

def box29512_5_gram67 : Tree 12 := .split 0 0x0 0 8 (183192446181761) box29512_5_gram68 box29512_5_gram69
private theorem box29512_5_gram67_checked : box29512_5_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram66_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram67_run box29512_5_gram67_left_eq box29512_5_gram67_right_eq box29512_5_gram68_checked box29512_5_gram69_checked

private def box29512_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram66_right.bind (run row29512Orientation.signs 32 0xb196b18661a596b486b4b8949684b184a184b864b4739473b392b19264826472b16291329781948192813280847042702170734081407140b398a1876187b876b276a784718470848374807476828470874087919743948181408130837487424280))).map Grid.toRows)
private def box29512_5_gram70_run0 : Option (Grid 12) := box29512_5_gram70_run0Rows.map Grid.ofRows
private theorem box29512_5_gram70_run0_eq : (box29512_5_gram66_right.bind (run row29512Orientation.signs 32 0xb196b18661a596b486b4b8949684b184a184b864b4739473b392b19264826472b16291329781948192813280847042702170734081407140b398a1876187b876b276a784718470848374807476828470874087919743948181408130837487424280)) = box29512_5_gram70_run0 := by decide +kernel

private def box29512_5_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram70_run0.bind (run row29512Orientation.signs 17 0xb196b18661a596b486b4b8949684b184a184b864b4739473b392b19264826472b162))).map Grid.toRows)
private def box29512_5_gram70_run32 : Option (Grid 12) := box29512_5_gram70_run32Rows.map Grid.ofRows
private theorem box29512_5_gram70_run32_eq : (box29512_5_gram70_run0.bind (run row29512Orientation.signs 17 0xb196b18661a596b486b4b8949684b184a184b864b4739473b392b19264826472b162)) = box29512_5_gram70_run32 := by decide +kernel

private theorem box29512_5_gram70_run : box29512_5_gram66_right.bind (run row29512Orientation.signs 49 0xb196b18661a596b486b4b8949684b184a184b864b4739473b392b19264826472b16291329781948192813280847042702170734081407140b398a1876187b876b276a784718470848374807476828470874087919743948181408130837487424280) = box29512_5_gram70_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0xb196b18661a596b486b4b8949684b184a184b864b4739473b392b19264826472b16291329781948192813280847042702170734081407140b398a1876187b876b276a784718470848374807476828470874087919743948181408130837487424280 box29512_5_gram70_run0_eq (box29512_5_gram70_run32_eq)

def box29512_5_gram70 : Tree 12 := .close 49 0xb196b18661a596b486b4b8949684b184a184b864b4739473b392b19264826472b16291329781948192813280847042702170734081407140b398a1876187b876b276a784718470848374807476828470874087919743948181408130837487424280
private theorem box29512_5_gram70_checked : box29512_5_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram70_run (by decide +kernel)

def box29512_5_gram66 : Tree 12 := .split 0 0x0 4 8 (-42361172280489) box29512_5_gram67 box29512_5_gram70
private theorem box29512_5_gram66_checked : box29512_5_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram64_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram66_run box29512_5_gram66_left_eq box29512_5_gram66_right_eq box29512_5_gram67_checked box29512_5_gram70_checked

def box29512_5_gram64 : Tree 12 := .split 0 0x0 0 8 (160380393783412) box29512_5_gram65 box29512_5_gram66
private theorem box29512_5_gram64_checked : box29512_5_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram64_run box29512_5_gram64_left_eq box29512_5_gram64_right_eq box29512_5_gram65_checked box29512_5_gram66_checked

def box29512_5_gram34 : Tree 12 := .split 0 0x0 4 8 (-65738790323292) box29512_5_gram35 box29512_5_gram64
private theorem box29512_5_gram34_checked : box29512_5_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram34_run box29512_5_gram34_left_eq box29512_5_gram34_right_eq box29512_5_gram35_checked box29512_5_gram64_checked

def box29512_5_gram32 : Tree 12 := .split 0 0x0 0 8 (114756288986714) box29512_5_gram33 box29512_5_gram34
theorem box29512_5_gram32_checked : box29512_5_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram32_run box29512_5_gram32_left_eq box29512_5_gram32_right_eq box29512_5_gram33_checked box29512_5_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
