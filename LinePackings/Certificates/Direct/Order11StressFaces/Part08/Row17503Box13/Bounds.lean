module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (199805979788291, 200235844854287)))).map Grid.toRows)
def box17503_13_start : Option (Grid 11) := box17503_13_startRows.map Grid.ofRows
theorem box17503_13_start_eq : (some (angleStart row17503Pattern row17503Cuts (199805979788291, 200235844854287))) = box17503_13_start := by decide +kernel

def box17503_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_start.bind (run row17503Orientation.signs 8 0x61202130321021303210213032102130321021303210213032104031))).map Grid.toRows)
def box17503_13_gram0_run0 : Option (Grid 11) := box17503_13_gram0_run0Rows.map Grid.ofRows
theorem box17503_13_gram0_run0_eq : (box17503_13_start.bind (run row17503Orientation.signs 8 0x61202130321021303210213032102130321021303210213032104031)) = box17503_13_gram0_run0 := by decide +kernel

def box17503_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram0_run0.bind (run row17503Orientation.signs 6 0x612021303210213032102130))).map Grid.toRows)
def box17503_13_gram0_run8 : Option (Grid 11) := box17503_13_gram0_run8Rows.map Grid.ofRows
theorem box17503_13_gram0_run8_eq : (box17503_13_gram0_run0.bind (run row17503Orientation.signs 6 0x612021303210213032102130)) = box17503_13_gram0_run8 := by decide +kernel

theorem box17503_13_gram0_run : box17503_13_start.bind (run row17503Orientation.signs 14 0x61202130321021303210213032102130321021303210213032104031) = box17503_13_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x61202130321021303210213032102130321021303210213032104031 box17503_13_gram0_run0_eq (box17503_13_gram0_run8_eq)

def box17503_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram0_run8 0 0 1 10 (101213395657588) false).map Grid.toRows)
def box17503_13_gram0_left : Option (Grid 11) := box17503_13_gram0_leftRows.map Grid.ofRows
theorem box17503_13_gram0_left_eq : splitChild? row17503Orientation.signs box17503_13_gram0_run8 0 0 1 10 (101213395657588) false = box17503_13_gram0_left := by decide +kernel

def box17503_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram0_run8 0 0 1 10 (101213395657588) true).map Grid.toRows)
def box17503_13_gram0_right : Option (Grid 11) := box17503_13_gram0_rightRows.map Grid.ofRows
theorem box17503_13_gram0_right_eq : splitChild? row17503Orientation.signs box17503_13_gram0_run8 0 0 1 10 (101213395657588) true = box17503_13_gram0_right := by decide +kernel

theorem box17503_13_gram1_run : box17503_13_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram0_left

def box17503_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram0_left 0 0 8 10 (-101213395657589) false).map Grid.toRows)
def box17503_13_gram1_left : Option (Grid 11) := box17503_13_gram1_leftRows.map Grid.ofRows
theorem box17503_13_gram1_left_eq : splitChild? row17503Orientation.signs box17503_13_gram0_left 0 0 8 10 (-101213395657589) false = box17503_13_gram1_left := by decide +kernel

def box17503_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram0_left 0 0 8 10 (-101213395657589) true).map Grid.toRows)
def box17503_13_gram1_right : Option (Grid 11) := box17503_13_gram1_rightRows.map Grid.ofRows
theorem box17503_13_gram1_right_eq : splitChild? row17503Orientation.signs box17503_13_gram0_left 0 0 8 10 (-101213395657589) true = box17503_13_gram1_right := by decide +kernel

def box17503_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
def box17503_13_gram2_run0 : Option (Grid 11) := box17503_13_gram2_run0Rows.map Grid.ofRows
theorem box17503_13_gram2_run0_eq : (box17503_13_gram1_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_13_gram2_run0 := by decide +kernel

theorem box17503_13_gram2_run : box17503_13_gram1_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_13_gram2_run0 :=
  box17503_13_gram2_run0_eq

def box17503_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2_run0 0 0 1 8 (104058558131209) false).map Grid.toRows)
def box17503_13_gram2_left : Option (Grid 11) := box17503_13_gram2_leftRows.map Grid.ofRows
theorem box17503_13_gram2_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2_run0 0 0 1 8 (104058558131209) false = box17503_13_gram2_left := by decide +kernel

def box17503_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2_run0 0 0 1 8 (104058558131209) true).map Grid.toRows)
def box17503_13_gram2_right : Option (Grid 11) := box17503_13_gram2_rightRows.map Grid.ofRows
theorem box17503_13_gram2_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2_run0 0 0 1 8 (104058558131209) true = box17503_13_gram2_right := by decide +kernel

theorem box17503_13_gram44_run : box17503_13_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2_right

def box17503_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2_right 0 0 1 10 (51702171059239) false).map Grid.toRows)
def box17503_13_gram44_left : Option (Grid 11) := box17503_13_gram44_leftRows.map Grid.ofRows
theorem box17503_13_gram44_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2_right 0 0 1 10 (51702171059239) false = box17503_13_gram44_left := by decide +kernel

def box17503_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2_right 0 0 1 10 (51702171059239) true).map Grid.toRows)
def box17503_13_gram44_right : Option (Grid 11) := box17503_13_gram44_rightRows.map Grid.ofRows
theorem box17503_13_gram44_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2_right 0 0 1 10 (51702171059239) true = box17503_13_gram44_right := by decide +kernel

theorem box17503_13_gram45_run : box17503_13_gram44_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram44_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram44_left

def box17503_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram44_left 0 0 8 10 (-150724620255938) false).map Grid.toRows)
def box17503_13_gram45_left : Option (Grid 11) := box17503_13_gram45_leftRows.map Grid.ofRows
theorem box17503_13_gram45_left_eq : splitChild? row17503Orientation.signs box17503_13_gram44_left 0 0 8 10 (-150724620255938) false = box17503_13_gram45_left := by decide +kernel

def box17503_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram44_left 0 0 8 10 (-150724620255938) true).map Grid.toRows)
def box17503_13_gram45_right : Option (Grid 11) := box17503_13_gram45_rightRows.map Grid.ofRows
theorem box17503_13_gram45_right_eq : splitChild? row17503Orientation.signs box17503_13_gram44_left 0 0 8 10 (-150724620255938) true = box17503_13_gram45_right := by decide +kernel

def box17503_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram45_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28584a582a5a285))).map Grid.toRows)
def box17503_13_gram46_run0 : Option (Grid 11) := box17503_13_gram46_run0Rows.map Grid.ofRows
theorem box17503_13_gram46_run0_eq : (box17503_13_gram45_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28584a582a5a285)) = box17503_13_gram46_run0 := by decide +kernel

theorem box17503_13_gram46_run : box17503_13_gram45_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28584a582a5a285) = box17503_13_gram46_run0 :=
  box17503_13_gram46_run0_eq

def box17503_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram46_run0 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram46_left : Option (Grid 11) := box17503_13_gram46_leftRows.map Grid.ofRows
theorem box17503_13_gram46_left_eq : splitChild? row17503Orientation.signs box17503_13_gram46_run0 0 0 1 8 (152147201492748) false = box17503_13_gram46_left := by decide +kernel

def box17503_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram46_run0 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram46_right : Option (Grid 11) := box17503_13_gram46_rightRows.map Grid.ofRows
theorem box17503_13_gram46_right_eq : splitChild? row17503Orientation.signs box17503_13_gram46_run0 0 0 1 8 (152147201492748) true = box17503_13_gram46_right := by decide +kernel

def box17503_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram45_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
def box17503_13_gram107_run0 : Option (Grid 11) := box17503_13_gram107_run0Rows.map Grid.ofRows
theorem box17503_13_gram107_run0_eq : (box17503_13_gram45_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_13_gram107_run0 := by decide +kernel

theorem box17503_13_gram107_run : box17503_13_gram45_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_13_gram107_run0 :=
  box17503_13_gram107_run0_eq

def box17503_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram107_run0 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram107_left : Option (Grid 11) := box17503_13_gram107_leftRows.map Grid.ofRows
theorem box17503_13_gram107_left_eq : splitChild? row17503Orientation.signs box17503_13_gram107_run0 0 0 1 8 (152147201492748) false = box17503_13_gram107_left := by decide +kernel

def box17503_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram107_run0 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram107_right : Option (Grid 11) := box17503_13_gram107_rightRows.map Grid.ofRows
theorem box17503_13_gram107_right_eq : splitChild? row17503Orientation.signs box17503_13_gram107_run0 0 0 1 8 (152147201492748) true = box17503_13_gram107_right := by decide +kernel

theorem box17503_13_gram119_run : box17503_13_gram107_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram107_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram107_right

def box17503_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram107_right 0 0 1 10 (26946558760064) false).map Grid.toRows)
def box17503_13_gram119_left : Option (Grid 11) := box17503_13_gram119_leftRows.map Grid.ofRows
theorem box17503_13_gram119_left_eq : splitChild? row17503Orientation.signs box17503_13_gram107_right 0 0 1 10 (26946558760064) false = box17503_13_gram119_left := by decide +kernel

def box17503_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram107_right 0 0 1 10 (26946558760064) true).map Grid.toRows)
def box17503_13_gram119_right : Option (Grid 11) := box17503_13_gram119_rightRows.map Grid.ofRows
theorem box17503_13_gram119_right_eq : splitChild? row17503Orientation.signs box17503_13_gram107_right 0 0 1 10 (26946558760064) true = box17503_13_gram119_right := by decide +kernel

theorem box17503_13_gram162_run : box17503_13_gram44_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram44_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram44_right

def box17503_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram44_right 0 0 8 10 (-150724620255938) false).map Grid.toRows)
def box17503_13_gram162_left : Option (Grid 11) := box17503_13_gram162_leftRows.map Grid.ofRows
theorem box17503_13_gram162_left_eq : splitChild? row17503Orientation.signs box17503_13_gram44_right 0 0 8 10 (-150724620255938) false = box17503_13_gram162_left := by decide +kernel

def box17503_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram44_right 0 0 8 10 (-150724620255938) true).map Grid.toRows)
def box17503_13_gram162_right : Option (Grid 11) := box17503_13_gram162_rightRows.map Grid.ofRows
theorem box17503_13_gram162_right_eq : splitChild? row17503Orientation.signs box17503_13_gram44_right 0 0 8 10 (-150724620255938) true = box17503_13_gram162_right := by decide +kernel

def box17503_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram162_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_13_gram163_run0 : Option (Grid 11) := box17503_13_gram163_run0Rows.map Grid.ofRows
theorem box17503_13_gram163_run0_eq : (box17503_13_gram162_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285)) = box17503_13_gram163_run0 := by decide +kernel

def box17503_13_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram163_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_13_gram163_run8 : Option (Grid 11) := box17503_13_gram163_run8Rows.map Grid.ofRows
theorem box17503_13_gram163_run8_eq : (box17503_13_gram163_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram163_run8 := by decide +kernel

theorem box17503_13_gram163_run : box17503_13_gram162_left.bind (run row17503Orientation.signs 9 0xa28582a5a28582a5a28582a5a28582a5a285) = box17503_13_gram163_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a5a28582a5a28582a5a28582a5a285 box17503_13_gram163_run0_eq (box17503_13_gram163_run8_eq)

def box17503_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram163_run8 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram163_left : Option (Grid 11) := box17503_13_gram163_leftRows.map Grid.ofRows
theorem box17503_13_gram163_left_eq : splitChild? row17503Orientation.signs box17503_13_gram163_run8 0 0 1 8 (152147201492748) false = box17503_13_gram163_left := by decide +kernel

def box17503_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram163_run8 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram163_right : Option (Grid 11) := box17503_13_gram163_rightRows.map Grid.ofRows
theorem box17503_13_gram163_right_eq : splitChild? row17503Orientation.signs box17503_13_gram163_run8 0 0 1 8 (152147201492748) true = box17503_13_gram163_right := by decide +kernel

theorem box17503_13_gram164_run : box17503_13_gram163_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram163_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram163_left

def box17503_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram163_left 0 0 1 10 (76457783358413) false).map Grid.toRows)
def box17503_13_gram164_left : Option (Grid 11) := box17503_13_gram164_leftRows.map Grid.ofRows
theorem box17503_13_gram164_left_eq : splitChild? row17503Orientation.signs box17503_13_gram163_left 0 0 1 10 (76457783358413) false = box17503_13_gram164_left := by decide +kernel

def box17503_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram163_left 0 0 1 10 (76457783358413) true).map Grid.toRows)
def box17503_13_gram164_right : Option (Grid 11) := box17503_13_gram164_rightRows.map Grid.ofRows
theorem box17503_13_gram164_right_eq : splitChild? row17503Orientation.signs box17503_13_gram163_left 0 0 1 10 (76457783358413) true = box17503_13_gram164_right := by decide +kernel

def box17503_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram164_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
def box17503_13_gram200_run0 : Option (Grid 11) := box17503_13_gram200_run0Rows.map Grid.ofRows
theorem box17503_13_gram200_run0_eq : (box17503_13_gram164_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_13_gram200_run0 := by decide +kernel

theorem box17503_13_gram200_run : box17503_13_gram164_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_13_gram200_run0 :=
  box17503_13_gram200_run0_eq

def box17503_13_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram200_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
def box17503_13_gram200_left : Option (Grid 11) := box17503_13_gram200_leftRows.map Grid.ofRows
theorem box17503_13_gram200_left_eq : splitChild? row17503Orientation.signs box17503_13_gram200_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram200_left := by decide +kernel

def box17503_13_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram200_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
def box17503_13_gram200_right : Option (Grid 11) := box17503_13_gram200_rightRows.map Grid.ofRows
theorem box17503_13_gram200_right_eq : splitChild? row17503Orientation.signs box17503_13_gram200_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram200_right := by decide +kernel

theorem box17503_13_gram292_run : box17503_13_gram162_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram162_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram162_right

def box17503_13_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram162_right 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram292_left : Option (Grid 11) := box17503_13_gram292_leftRows.map Grid.ofRows
theorem box17503_13_gram292_left_eq : splitChild? row17503Orientation.signs box17503_13_gram162_right 0 0 1 8 (152147201492748) false = box17503_13_gram292_left := by decide +kernel

def box17503_13_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram162_right 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram292_right : Option (Grid 11) := box17503_13_gram292_rightRows.map Grid.ofRows
theorem box17503_13_gram292_right_eq : splitChild? row17503Orientation.signs box17503_13_gram162_right 0 0 1 8 (152147201492748) true = box17503_13_gram292_right := by decide +kernel

theorem box17503_13_gram293_run : box17503_13_gram292_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram292_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram292_left

def box17503_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram292_left 0 0 1 10 (76457783358413) false).map Grid.toRows)
def box17503_13_gram293_left : Option (Grid 11) := box17503_13_gram293_leftRows.map Grid.ofRows
theorem box17503_13_gram293_left_eq : splitChild? row17503Orientation.signs box17503_13_gram292_left 0 0 1 10 (76457783358413) false = box17503_13_gram293_left := by decide +kernel

def box17503_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram292_left 0 0 1 10 (76457783358413) true).map Grid.toRows)
def box17503_13_gram293_right : Option (Grid 11) := box17503_13_gram293_rightRows.map Grid.ofRows
theorem box17503_13_gram293_right_eq : splitChild? row17503Orientation.signs box17503_13_gram292_left 0 0 1 10 (76457783358413) true = box17503_13_gram293_right := by decide +kernel

def box17503_13_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram292_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram342_run0 : Option (Grid 11) := box17503_13_gram342_run0Rows.map Grid.ofRows
theorem box17503_13_gram342_run0_eq : (box17503_13_gram292_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram342_run0 := by decide +kernel

theorem box17503_13_gram342_run : box17503_13_gram292_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram342_run0 :=
  box17503_13_gram342_run0_eq

def box17503_13_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram342_run0 0 0 1 10 (76457783358413) false).map Grid.toRows)
def box17503_13_gram342_left : Option (Grid 11) := box17503_13_gram342_leftRows.map Grid.ofRows
theorem box17503_13_gram342_left_eq : splitChild? row17503Orientation.signs box17503_13_gram342_run0 0 0 1 10 (76457783358413) false = box17503_13_gram342_left := by decide +kernel

def box17503_13_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram342_run0 0 0 1 10 (76457783358413) true).map Grid.toRows)
def box17503_13_gram342_right : Option (Grid 11) := box17503_13_gram342_rightRows.map Grid.ofRows
theorem box17503_13_gram342_right_eq : splitChild? row17503Orientation.signs box17503_13_gram342_run0 0 0 1 10 (76457783358413) true = box17503_13_gram342_right := by decide +kernel

theorem box17503_13_gram343_run : box17503_13_gram342_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram342_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram342_left

def box17503_13_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram342_left 0 0 8 10 (-125969007956764) false).map Grid.toRows)
def box17503_13_gram343_left : Option (Grid 11) := box17503_13_gram343_leftRows.map Grid.ofRows
theorem box17503_13_gram343_left_eq : splitChild? row17503Orientation.signs box17503_13_gram342_left 0 0 8 10 (-125969007956764) false = box17503_13_gram343_left := by decide +kernel

def box17503_13_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram342_left 0 0 8 10 (-125969007956764) true).map Grid.toRows)
def box17503_13_gram343_right : Option (Grid 11) := box17503_13_gram343_rightRows.map Grid.ofRows
theorem box17503_13_gram343_right_eq : splitChild? row17503Orientation.signs box17503_13_gram342_left 0 0 8 10 (-125969007956764) true = box17503_13_gram343_right := by decide +kernel

theorem box17503_13_gram396_run : box17503_13_gram342_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram342_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram342_right

def box17503_13_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram342_right 0 0 8 10 (-125969007956764) false).map Grid.toRows)
def box17503_13_gram396_left : Option (Grid 11) := box17503_13_gram396_leftRows.map Grid.ofRows
theorem box17503_13_gram396_left_eq : splitChild? row17503Orientation.signs box17503_13_gram342_right 0 0 8 10 (-125969007956764) false = box17503_13_gram396_left := by decide +kernel

def box17503_13_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram342_right 0 0 8 10 (-125969007956764) true).map Grid.toRows)
def box17503_13_gram396_right : Option (Grid 11) := box17503_13_gram396_rightRows.map Grid.ofRows
theorem box17503_13_gram396_right_eq : splitChild? row17503Orientation.signs box17503_13_gram342_right 0 0 8 10 (-125969007956764) true = box17503_13_gram396_right := by decide +kernel

def box17503_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram396_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_13_gram397_run0 : Option (Grid 11) := box17503_13_gram397_run0Rows.map Grid.ofRows
theorem box17503_13_gram397_run0_eq : (box17503_13_gram396_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram397_run0 := by decide +kernel

theorem box17503_13_gram397_run : box17503_13_gram396_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram397_run0 :=
  box17503_13_gram397_run0_eq

def box17503_13_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram397_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram397_left : Option (Grid 11) := box17503_13_gram397_leftRows.map Grid.ofRows
theorem box17503_13_gram397_left_eq : splitChild? row17503Orientation.signs box17503_13_gram397_run0 0 0 1 8 (176191523173517) false = box17503_13_gram397_left := by decide +kernel

def box17503_13_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram397_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram397_right : Option (Grid 11) := box17503_13_gram397_rightRows.map Grid.ofRows
theorem box17503_13_gram397_right_eq : splitChild? row17503Orientation.signs box17503_13_gram397_run0 0 0 1 8 (176191523173517) true = box17503_13_gram397_right := by decide +kernel

theorem box17503_13_gram436_run : box17503_13_gram396_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram396_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram396_right

def box17503_13_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram396_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram436_left : Option (Grid 11) := box17503_13_gram436_leftRows.map Grid.ofRows
theorem box17503_13_gram436_left_eq : splitChild? row17503Orientation.signs box17503_13_gram396_right 0 0 1 8 (176191523173517) false = box17503_13_gram436_left := by decide +kernel

def box17503_13_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram396_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram436_right : Option (Grid 11) := box17503_13_gram436_rightRows.map Grid.ofRows
theorem box17503_13_gram436_right_eq : splitChild? row17503Orientation.signs box17503_13_gram396_right 0 0 1 8 (176191523173517) true = box17503_13_gram436_right := by decide +kernel

def box17503_13_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram436_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram454_run0 : Option (Grid 11) := box17503_13_gram454_run0Rows.map Grid.ofRows
theorem box17503_13_gram454_run0_eq : (box17503_13_gram436_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram454_run0 := by decide +kernel

theorem box17503_13_gram454_run : box17503_13_gram436_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram454_run0 :=
  box17503_13_gram454_run0_eq

def box17503_13_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram454_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
def box17503_13_gram454_left : Option (Grid 11) := box17503_13_gram454_leftRows.map Grid.ofRows
theorem box17503_13_gram454_left_eq : splitChild? row17503Orientation.signs box17503_13_gram454_run0 0 0 1 10 (88835589508000) false = box17503_13_gram454_left := by decide +kernel

def box17503_13_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram454_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
def box17503_13_gram454_right : Option (Grid 11) := box17503_13_gram454_rightRows.map Grid.ofRows
theorem box17503_13_gram454_right_eq : splitChild? row17503Orientation.signs box17503_13_gram454_run0 0 0 1 10 (88835589508000) true = box17503_13_gram454_right := by decide +kernel

theorem box17503_13_gram489_run : box17503_13_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1_right

def box17503_13_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1_right 0 0 1 8 (104058558131209) false).map Grid.toRows)
def box17503_13_gram489_left : Option (Grid 11) := box17503_13_gram489_leftRows.map Grid.ofRows
theorem box17503_13_gram489_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1_right 0 0 1 8 (104058558131209) false = box17503_13_gram489_left := by decide +kernel

def box17503_13_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1_right 0 0 1 8 (104058558131209) true).map Grid.toRows)
def box17503_13_gram489_right : Option (Grid 11) := box17503_13_gram489_rightRows.map Grid.ofRows
theorem box17503_13_gram489_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1_right 0 0 1 8 (104058558131209) true = box17503_13_gram489_right := by decide +kernel

theorem box17503_13_gram495_run : box17503_13_gram489_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram489_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram489_right

def box17503_13_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram489_right 0 0 8 10 (-51702171059240) false).map Grid.toRows)
def box17503_13_gram495_left : Option (Grid 11) := box17503_13_gram495_leftRows.map Grid.ofRows
theorem box17503_13_gram495_left_eq : splitChild? row17503Orientation.signs box17503_13_gram489_right 0 0 8 10 (-51702171059240) false = box17503_13_gram495_left := by decide +kernel

def box17503_13_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram489_right 0 0 8 10 (-51702171059240) true).map Grid.toRows)
def box17503_13_gram495_right : Option (Grid 11) := box17503_13_gram495_rightRows.map Grid.ofRows
theorem box17503_13_gram495_right_eq : splitChild? row17503Orientation.signs box17503_13_gram489_right 0 0 8 10 (-51702171059240) true = box17503_13_gram495_right := by decide +kernel

theorem box17503_13_gram496_run : box17503_13_gram495_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram495_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram495_left

def box17503_13_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram495_left 0 0 1 10 (51702171059239) false).map Grid.toRows)
def box17503_13_gram496_left : Option (Grid 11) := box17503_13_gram496_leftRows.map Grid.ofRows
theorem box17503_13_gram496_left_eq : splitChild? row17503Orientation.signs box17503_13_gram495_left 0 0 1 10 (51702171059239) false = box17503_13_gram496_left := by decide +kernel

def box17503_13_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram495_left 0 0 1 10 (51702171059239) true).map Grid.toRows)
def box17503_13_gram496_right : Option (Grid 11) := box17503_13_gram496_rightRows.map Grid.ofRows
theorem box17503_13_gram496_right_eq : splitChild? row17503Orientation.signs box17503_13_gram495_left 0 0 1 10 (51702171059239) true = box17503_13_gram496_right := by decide +kernel

theorem box17503_13_gram512_run : box17503_13_gram496_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram496_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram496_right

def box17503_13_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram496_right 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram512_left : Option (Grid 11) := box17503_13_gram512_leftRows.map Grid.ofRows
theorem box17503_13_gram512_left_eq : splitChild? row17503Orientation.signs box17503_13_gram496_right 0 0 1 8 (152147201492748) false = box17503_13_gram512_left := by decide +kernel

def box17503_13_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram496_right 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram512_right : Option (Grid 11) := box17503_13_gram512_rightRows.map Grid.ofRows
theorem box17503_13_gram512_right_eq : splitChild? row17503Orientation.signs box17503_13_gram496_right 0 0 1 8 (152147201492748) true = box17503_13_gram512_right := by decide +kernel

def box17503_13_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram512_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram532_run0 : Option (Grid 11) := box17503_13_gram532_run0Rows.map Grid.ofRows
theorem box17503_13_gram532_run0_eq : (box17503_13_gram512_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram532_run0 := by decide +kernel

theorem box17503_13_gram532_run : box17503_13_gram512_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram532_run0 :=
  box17503_13_gram532_run0_eq

def box17503_13_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram532_run0 0 0 1 10 (76457783358413) false).map Grid.toRows)
def box17503_13_gram532_left : Option (Grid 11) := box17503_13_gram532_leftRows.map Grid.ofRows
theorem box17503_13_gram532_left_eq : splitChild? row17503Orientation.signs box17503_13_gram532_run0 0 0 1 10 (76457783358413) false = box17503_13_gram532_left := by decide +kernel

def box17503_13_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram532_run0 0 0 1 10 (76457783358413) true).map Grid.toRows)
def box17503_13_gram532_right : Option (Grid 11) := box17503_13_gram532_rightRows.map Grid.ofRows
theorem box17503_13_gram532_right_eq : splitChild? row17503Orientation.signs box17503_13_gram532_run0 0 0 1 10 (76457783358413) true = box17503_13_gram532_right := by decide +kernel

def box17503_13_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram532_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
def box17503_13_gram562_run0 : Option (Grid 11) := box17503_13_gram562_run0Rows.map Grid.ofRows
theorem box17503_13_gram562_run0_eq : (box17503_13_gram532_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_13_gram562_run0 := by decide +kernel

theorem box17503_13_gram562_run : box17503_13_gram532_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_13_gram562_run0 :=
  box17503_13_gram562_run0_eq

def box17503_13_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram562_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
def box17503_13_gram562_left : Option (Grid 11) := box17503_13_gram562_leftRows.map Grid.ofRows
theorem box17503_13_gram562_left_eq : splitChild? row17503Orientation.signs box17503_13_gram562_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram562_left := by decide +kernel

def box17503_13_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram562_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
def box17503_13_gram562_right : Option (Grid 11) := box17503_13_gram562_rightRows.map Grid.ofRows
theorem box17503_13_gram562_right_eq : splitChild? row17503Orientation.signs box17503_13_gram562_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram562_right := by decide +kernel

theorem box17503_13_gram563_run : box17503_13_gram562_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram562_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram562_left

def box17503_13_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram562_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram563_left : Option (Grid 11) := box17503_13_gram563_leftRows.map Grid.ofRows
theorem box17503_13_gram563_left_eq : splitChild? row17503Orientation.signs box17503_13_gram562_left 0 0 1 8 (176191523173517) false = box17503_13_gram563_left := by decide +kernel

def box17503_13_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram562_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram563_right : Option (Grid 11) := box17503_13_gram563_rightRows.map Grid.ofRows
theorem box17503_13_gram563_right_eq : splitChild? row17503Orientation.signs box17503_13_gram562_left 0 0 1 8 (176191523173517) true = box17503_13_gram563_right := by decide +kernel

theorem box17503_13_gram637_run : box17503_13_gram495_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram495_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram495_right

def box17503_13_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram495_right 0 0 1 10 (51702171059239) false).map Grid.toRows)
def box17503_13_gram637_left : Option (Grid 11) := box17503_13_gram637_leftRows.map Grid.ofRows
theorem box17503_13_gram637_left_eq : splitChild? row17503Orientation.signs box17503_13_gram495_right 0 0 1 10 (51702171059239) false = box17503_13_gram637_left := by decide +kernel

def box17503_13_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram495_right 0 0 1 10 (51702171059239) true).map Grid.toRows)
def box17503_13_gram637_right : Option (Grid 11) := box17503_13_gram637_rightRows.map Grid.ofRows
theorem box17503_13_gram637_right_eq : splitChild? row17503Orientation.signs box17503_13_gram495_right 0 0 1 10 (51702171059239) true = box17503_13_gram637_right := by decide +kernel

theorem box17503_13_gram639_run : box17503_13_gram637_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram637_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram637_right

def box17503_13_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram637_right 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram639_left : Option (Grid 11) := box17503_13_gram639_leftRows.map Grid.ofRows
theorem box17503_13_gram639_left_eq : splitChild? row17503Orientation.signs box17503_13_gram637_right 0 0 1 8 (152147201492748) false = box17503_13_gram639_left := by decide +kernel

def box17503_13_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram637_right 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram639_right : Option (Grid 11) := box17503_13_gram639_rightRows.map Grid.ofRows
theorem box17503_13_gram639_right_eq : splitChild? row17503Orientation.signs box17503_13_gram637_right 0 0 1 8 (152147201492748) true = box17503_13_gram639_right := by decide +kernel

theorem box17503_13_gram647_run : box17503_13_gram639_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram639_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram639_right

def box17503_13_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram639_right 0 0 8 10 (-26946558760065) false).map Grid.toRows)
def box17503_13_gram647_left : Option (Grid 11) := box17503_13_gram647_leftRows.map Grid.ofRows
theorem box17503_13_gram647_left_eq : splitChild? row17503Orientation.signs box17503_13_gram639_right 0 0 8 10 (-26946558760065) false = box17503_13_gram647_left := by decide +kernel

def box17503_13_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram639_right 0 0 8 10 (-26946558760065) true).map Grid.toRows)
def box17503_13_gram647_right : Option (Grid 11) := box17503_13_gram647_rightRows.map Grid.ofRows
theorem box17503_13_gram647_right_eq : splitChild? row17503Orientation.signs box17503_13_gram639_right 0 0 8 10 (-26946558760065) true = box17503_13_gram647_right := by decide +kernel

def box17503_13_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_13_gram682_run0 : Option (Grid 11) := box17503_13_gram682_run0Rows.map Grid.ofRows
theorem box17503_13_gram682_run0_eq : (box17503_13_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_13_gram682_run0 := by decide +kernel

theorem box17503_13_gram682_run : box17503_13_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_13_gram682_run0 :=
  box17503_13_gram682_run0_eq

def box17503_13_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram682_run0 0 0 8 10 (-101213395657589) false).map Grid.toRows)
def box17503_13_gram682_left : Option (Grid 11) := box17503_13_gram682_leftRows.map Grid.ofRows
theorem box17503_13_gram682_left_eq : splitChild? row17503Orientation.signs box17503_13_gram682_run0 0 0 8 10 (-101213395657589) false = box17503_13_gram682_left := by decide +kernel

def box17503_13_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram682_run0 0 0 8 10 (-101213395657589) true).map Grid.toRows)
def box17503_13_gram682_right : Option (Grid 11) := box17503_13_gram682_rightRows.map Grid.ofRows
theorem box17503_13_gram682_right_eq : splitChild? row17503Orientation.signs box17503_13_gram682_run0 0 0 8 10 (-101213395657589) true = box17503_13_gram682_right := by decide +kernel

def box17503_13_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram682_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_13_gram683_run0 : Option (Grid 11) := box17503_13_gram683_run0Rows.map Grid.ofRows
theorem box17503_13_gram683_run0_eq : (box17503_13_gram682_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_13_gram683_run0 := by decide +kernel

theorem box17503_13_gram683_run : box17503_13_gram682_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_13_gram683_run0 :=
  box17503_13_gram683_run0_eq

def box17503_13_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram683_run0 0 0 1 8 (104058558131209) false).map Grid.toRows)
def box17503_13_gram683_left : Option (Grid 11) := box17503_13_gram683_leftRows.map Grid.ofRows
theorem box17503_13_gram683_left_eq : splitChild? row17503Orientation.signs box17503_13_gram683_run0 0 0 1 8 (104058558131209) false = box17503_13_gram683_left := by decide +kernel

def box17503_13_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram683_run0 0 0 1 8 (104058558131209) true).map Grid.toRows)
def box17503_13_gram683_right : Option (Grid 11) := box17503_13_gram683_rightRows.map Grid.ofRows
theorem box17503_13_gram683_right_eq : splitChild? row17503Orientation.signs box17503_13_gram683_run0 0 0 1 8 (104058558131209) true = box17503_13_gram683_right := by decide +kernel

theorem box17503_13_gram684_run : box17503_13_gram683_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram683_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram683_left

def box17503_13_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram683_left 0 0 1 10 (150724620255937) false).map Grid.toRows)
def box17503_13_gram684_left : Option (Grid 11) := box17503_13_gram684_leftRows.map Grid.ofRows
theorem box17503_13_gram684_left_eq : splitChild? row17503Orientation.signs box17503_13_gram683_left 0 0 1 10 (150724620255937) false = box17503_13_gram684_left := by decide +kernel

def box17503_13_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram683_left 0 0 1 10 (150724620255937) true).map Grid.toRows)
def box17503_13_gram684_right : Option (Grid 11) := box17503_13_gram684_rightRows.map Grid.ofRows
theorem box17503_13_gram684_right_eq : splitChild? row17503Orientation.signs box17503_13_gram683_left 0 0 1 10 (150724620255937) true = box17503_13_gram684_right := by decide +kernel

theorem box17503_13_gram685_run : box17503_13_gram684_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram684_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram684_left

def box17503_13_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram684_left 0 0 8 10 (-150724620255938) false).map Grid.toRows)
def box17503_13_gram685_left : Option (Grid 11) := box17503_13_gram685_leftRows.map Grid.ofRows
theorem box17503_13_gram685_left_eq : splitChild? row17503Orientation.signs box17503_13_gram684_left 0 0 8 10 (-150724620255938) false = box17503_13_gram685_left := by decide +kernel

def box17503_13_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram684_left 0 0 8 10 (-150724620255938) true).map Grid.toRows)
def box17503_13_gram685_right : Option (Grid 11) := box17503_13_gram685_rightRows.map Grid.ofRows
theorem box17503_13_gram685_right_eq : splitChild? row17503Orientation.signs box17503_13_gram684_left 0 0 8 10 (-150724620255938) true = box17503_13_gram685_right := by decide +kernel

theorem box17503_13_gram715_run : box17503_13_gram685_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram685_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram685_right

def box17503_13_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram685_right 0 0 1 8 (55969914769670) false).map Grid.toRows)
def box17503_13_gram715_left : Option (Grid 11) := box17503_13_gram715_leftRows.map Grid.ofRows
theorem box17503_13_gram715_left_eq : splitChild? row17503Orientation.signs box17503_13_gram685_right 0 0 1 8 (55969914769670) false = box17503_13_gram715_left := by decide +kernel

def box17503_13_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram685_right 0 0 1 8 (55969914769670) true).map Grid.toRows)
def box17503_13_gram715_right : Option (Grid 11) := box17503_13_gram715_rightRows.map Grid.ofRows
theorem box17503_13_gram715_right_eq : splitChild? row17503Orientation.signs box17503_13_gram685_right 0 0 1 8 (55969914769670) true = box17503_13_gram715_right := by decide +kernel

def box17503_13_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram684_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_13_gram770_run0 : Option (Grid 11) := box17503_13_gram770_run0Rows.map Grid.ofRows
theorem box17503_13_gram770_run0_eq : (box17503_13_gram684_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram770_run0 := by decide +kernel

theorem box17503_13_gram770_run : box17503_13_gram684_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram770_run0 :=
  box17503_13_gram770_run0_eq

def box17503_13_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram770_run0 0 0 8 10 (-150724620255938) false).map Grid.toRows)
def box17503_13_gram770_left : Option (Grid 11) := box17503_13_gram770_leftRows.map Grid.ofRows
theorem box17503_13_gram770_left_eq : splitChild? row17503Orientation.signs box17503_13_gram770_run0 0 0 8 10 (-150724620255938) false = box17503_13_gram770_left := by decide +kernel

def box17503_13_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram770_run0 0 0 8 10 (-150724620255938) true).map Grid.toRows)
def box17503_13_gram770_right : Option (Grid 11) := box17503_13_gram770_rightRows.map Grid.ofRows
theorem box17503_13_gram770_right_eq : splitChild? row17503Orientation.signs box17503_13_gram770_run0 0 0 8 10 (-150724620255938) true = box17503_13_gram770_right := by decide +kernel

theorem box17503_13_gram786_run : box17503_13_gram770_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram770_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram770_right

def box17503_13_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram770_right 0 0 1 8 (55969914769670) false).map Grid.toRows)
def box17503_13_gram786_left : Option (Grid 11) := box17503_13_gram786_leftRows.map Grid.ofRows
theorem box17503_13_gram786_left_eq : splitChild? row17503Orientation.signs box17503_13_gram770_right 0 0 1 8 (55969914769670) false = box17503_13_gram786_left := by decide +kernel

def box17503_13_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram770_right 0 0 1 8 (55969914769670) true).map Grid.toRows)
def box17503_13_gram786_right : Option (Grid 11) := box17503_13_gram786_rightRows.map Grid.ofRows
theorem box17503_13_gram786_right_eq : splitChild? row17503Orientation.signs box17503_13_gram770_right 0 0 1 8 (55969914769670) true = box17503_13_gram786_right := by decide +kernel

theorem box17503_13_gram800_run : box17503_13_gram786_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram786_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram786_right

def box17503_13_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram786_right 0 0 1 10 (175480232555112) false).map Grid.toRows)
def box17503_13_gram800_left : Option (Grid 11) := box17503_13_gram800_leftRows.map Grid.ofRows
theorem box17503_13_gram800_left_eq : splitChild? row17503Orientation.signs box17503_13_gram786_right 0 0 1 10 (175480232555112) false = box17503_13_gram800_left := by decide +kernel

def box17503_13_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram786_right 0 0 1 10 (175480232555112) true).map Grid.toRows)
def box17503_13_gram800_right : Option (Grid 11) := box17503_13_gram800_rightRows.map Grid.ofRows
theorem box17503_13_gram800_right_eq : splitChild? row17503Orientation.signs box17503_13_gram786_right 0 0 1 10 (175480232555112) true = box17503_13_gram800_right := by decide +kernel

theorem box17503_13_gram853_run : box17503_13_gram683_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram683_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram683_right

def box17503_13_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram683_right 0 0 1 10 (150724620255937) false).map Grid.toRows)
def box17503_13_gram853_left : Option (Grid 11) := box17503_13_gram853_leftRows.map Grid.ofRows
theorem box17503_13_gram853_left_eq : splitChild? row17503Orientation.signs box17503_13_gram683_right 0 0 1 10 (150724620255937) false = box17503_13_gram853_left := by decide +kernel

def box17503_13_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram683_right 0 0 1 10 (150724620255937) true).map Grid.toRows)
def box17503_13_gram853_right : Option (Grid 11) := box17503_13_gram853_rightRows.map Grid.ofRows
theorem box17503_13_gram853_right_eq : splitChild? row17503Orientation.signs box17503_13_gram683_right 0 0 1 10 (150724620255937) true = box17503_13_gram853_right := by decide +kernel

theorem box17503_13_gram854_run : box17503_13_gram853_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram853_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram853_left

def box17503_13_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram853_left 0 0 8 10 (-150724620255938) false).map Grid.toRows)
def box17503_13_gram854_left : Option (Grid 11) := box17503_13_gram854_leftRows.map Grid.ofRows
theorem box17503_13_gram854_left_eq : splitChild? row17503Orientation.signs box17503_13_gram853_left 0 0 8 10 (-150724620255938) false = box17503_13_gram854_left := by decide +kernel

def box17503_13_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram853_left 0 0 8 10 (-150724620255938) true).map Grid.toRows)
def box17503_13_gram854_right : Option (Grid 11) := box17503_13_gram854_rightRows.map Grid.ofRows
theorem box17503_13_gram854_right_eq : splitChild? row17503Orientation.signs box17503_13_gram853_left 0 0 8 10 (-150724620255938) true = box17503_13_gram854_right := by decide +kernel

def box17503_13_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram854_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5))).map Grid.toRows)
def box17503_13_gram855_run0 : Option (Grid 11) := box17503_13_gram855_run0Rows.map Grid.ofRows
theorem box17503_13_gram855_run0_eq : (box17503_13_gram854_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5)) = box17503_13_gram855_run0 := by decide +kernel

theorem box17503_13_gram855_run : box17503_13_gram854_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5) = box17503_13_gram855_run0 :=
  box17503_13_gram855_run0_eq

def box17503_13_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram855_run0 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram855_left : Option (Grid 11) := box17503_13_gram855_leftRows.map Grid.ofRows
theorem box17503_13_gram855_left_eq : splitChild? row17503Orientation.signs box17503_13_gram855_run0 0 0 1 8 (152147201492748) false = box17503_13_gram855_left := by decide +kernel

def box17503_13_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram855_run0 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram855_right : Option (Grid 11) := box17503_13_gram855_rightRows.map Grid.ofRows
theorem box17503_13_gram855_right_eq : splitChild? row17503Orientation.signs box17503_13_gram855_run0 0 0 1 8 (152147201492748) true = box17503_13_gram855_right := by decide +kernel

theorem box17503_13_gram856_run : box17503_13_gram855_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram855_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram855_left

def box17503_13_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram855_left 0 0 1 10 (125969007956762) false).map Grid.toRows)
def box17503_13_gram856_left : Option (Grid 11) := box17503_13_gram856_leftRows.map Grid.ofRows
theorem box17503_13_gram856_left_eq : splitChild? row17503Orientation.signs box17503_13_gram855_left 0 0 1 10 (125969007956762) false = box17503_13_gram856_left := by decide +kernel

def box17503_13_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram855_left 0 0 1 10 (125969007956762) true).map Grid.toRows)
def box17503_13_gram856_right : Option (Grid 11) := box17503_13_gram856_rightRows.map Grid.ofRows
theorem box17503_13_gram856_right_eq : splitChild? row17503Orientation.signs box17503_13_gram855_left 0 0 1 10 (125969007956762) true = box17503_13_gram856_right := by decide +kernel

theorem box17503_13_gram910_run : box17503_13_gram854_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram854_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram854_right

def box17503_13_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram854_right 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram910_left : Option (Grid 11) := box17503_13_gram910_leftRows.map Grid.ofRows
theorem box17503_13_gram910_left_eq : splitChild? row17503Orientation.signs box17503_13_gram854_right 0 0 1 8 (152147201492748) false = box17503_13_gram910_left := by decide +kernel

def box17503_13_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram854_right 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram910_right : Option (Grid 11) := box17503_13_gram910_rightRows.map Grid.ofRows
theorem box17503_13_gram910_right_eq : splitChild? row17503Orientation.signs box17503_13_gram854_right 0 0 1 8 (152147201492748) true = box17503_13_gram910_right := by decide +kernel

theorem box17503_13_gram911_run : box17503_13_gram910_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram910_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram910_left

def box17503_13_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram910_left 0 0 1 10 (125969007956762) false).map Grid.toRows)
def box17503_13_gram911_left : Option (Grid 11) := box17503_13_gram911_leftRows.map Grid.ofRows
theorem box17503_13_gram911_left_eq : splitChild? row17503Orientation.signs box17503_13_gram910_left 0 0 1 10 (125969007956762) false = box17503_13_gram911_left := by decide +kernel

def box17503_13_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram910_left 0 0 1 10 (125969007956762) true).map Grid.toRows)
def box17503_13_gram911_right : Option (Grid 11) := box17503_13_gram911_rightRows.map Grid.ofRows
theorem box17503_13_gram911_right_eq : splitChild? row17503Orientation.signs box17503_13_gram910_left 0 0 1 10 (125969007956762) true = box17503_13_gram911_right := by decide +kernel

theorem box17503_13_gram912_run : box17503_13_gram911_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram911_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram911_left

def box17503_13_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram911_left 0 0 8 10 (-125969007956764) false).map Grid.toRows)
def box17503_13_gram912_left : Option (Grid 11) := box17503_13_gram912_leftRows.map Grid.ofRows
theorem box17503_13_gram912_left_eq : splitChild? row17503Orientation.signs box17503_13_gram911_left 0 0 8 10 (-125969007956764) false = box17503_13_gram912_left := by decide +kernel

def box17503_13_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram911_left 0 0 8 10 (-125969007956764) true).map Grid.toRows)
def box17503_13_gram912_right : Option (Grid 11) := box17503_13_gram912_rightRows.map Grid.ofRows
theorem box17503_13_gram912_right_eq : splitChild? row17503Orientation.signs box17503_13_gram911_left 0 0 8 10 (-125969007956764) true = box17503_13_gram912_right := by decide +kernel

def box17503_13_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram911_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_13_gram971_run0 : Option (Grid 11) := box17503_13_gram971_run0Rows.map Grid.ofRows
theorem box17503_13_gram971_run0_eq : (box17503_13_gram911_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram971_run0 := by decide +kernel

theorem box17503_13_gram971_run : box17503_13_gram911_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram971_run0 :=
  box17503_13_gram971_run0_eq

def box17503_13_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram971_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
def box17503_13_gram971_left : Option (Grid 11) := box17503_13_gram971_leftRows.map Grid.ofRows
theorem box17503_13_gram971_left_eq : splitChild? row17503Orientation.signs box17503_13_gram971_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram971_left := by decide +kernel

def box17503_13_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram971_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
def box17503_13_gram971_right : Option (Grid 11) := box17503_13_gram971_rightRows.map Grid.ofRows
theorem box17503_13_gram971_right_eq : splitChild? row17503Orientation.signs box17503_13_gram971_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram971_right := by decide +kernel

def box17503_13_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram910_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1036_run0 : Option (Grid 11) := box17503_13_gram1036_run0Rows.map Grid.ofRows
theorem box17503_13_gram1036_run0_eq : (box17503_13_gram910_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1036_run0 := by decide +kernel

theorem box17503_13_gram1036_run : box17503_13_gram910_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1036_run0 :=
  box17503_13_gram1036_run0_eq

def box17503_13_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1036_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
def box17503_13_gram1036_left : Option (Grid 11) := box17503_13_gram1036_leftRows.map Grid.ofRows
theorem box17503_13_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1036_run0 0 0 1 10 (125969007956762) false = box17503_13_gram1036_left := by decide +kernel

def box17503_13_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1036_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
def box17503_13_gram1036_right : Option (Grid 11) := box17503_13_gram1036_rightRows.map Grid.ofRows
theorem box17503_13_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1036_run0 0 0 1 10 (125969007956762) true = box17503_13_gram1036_right := by decide +kernel

theorem box17503_13_gram1037_run : box17503_13_gram1036_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1036_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1036_left

def box17503_13_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1036_left 0 0 8 10 (-125969007956764) false).map Grid.toRows)
def box17503_13_gram1037_left : Option (Grid 11) := box17503_13_gram1037_leftRows.map Grid.ofRows
theorem box17503_13_gram1037_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1036_left 0 0 8 10 (-125969007956764) false = box17503_13_gram1037_left := by decide +kernel

def box17503_13_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1036_left 0 0 8 10 (-125969007956764) true).map Grid.toRows)
def box17503_13_gram1037_right : Option (Grid 11) := box17503_13_gram1037_rightRows.map Grid.ofRows
theorem box17503_13_gram1037_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1036_left 0 0 8 10 (-125969007956764) true = box17503_13_gram1037_right := by decide +kernel

theorem box17503_13_gram1061_run : box17503_13_gram1037_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1037_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1037_right

def box17503_13_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1037_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1061_left : Option (Grid 11) := box17503_13_gram1061_leftRows.map Grid.ofRows
theorem box17503_13_gram1061_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1037_right 0 0 1 8 (176191523173517) false = box17503_13_gram1061_left := by decide +kernel

def box17503_13_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1037_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1061_right : Option (Grid 11) := box17503_13_gram1061_rightRows.map Grid.ofRows
theorem box17503_13_gram1061_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1037_right 0 0 1 8 (176191523173517) true = box17503_13_gram1061_right := by decide +kernel

theorem box17503_13_gram1062_run : box17503_13_gram1061_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1061_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1061_left

def box17503_13_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1061_left 0 0 8 10 (-113591201807177) false).map Grid.toRows)
def box17503_13_gram1062_left : Option (Grid 11) := box17503_13_gram1062_leftRows.map Grid.ofRows
theorem box17503_13_gram1062_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1061_left 0 0 8 10 (-113591201807177) false = box17503_13_gram1062_left := by decide +kernel

def box17503_13_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1061_left 0 0 8 10 (-113591201807177) true).map Grid.toRows)
def box17503_13_gram1062_right : Option (Grid 11) := box17503_13_gram1062_rightRows.map Grid.ofRows
theorem box17503_13_gram1062_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1061_left 0 0 8 10 (-113591201807177) true = box17503_13_gram1062_right := by decide +kernel

def box17503_13_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1061_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1103_run0 : Option (Grid 11) := box17503_13_gram1103_run0Rows.map Grid.ofRows
theorem box17503_13_gram1103_run0_eq : (box17503_13_gram1061_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1103_run0 := by decide +kernel

theorem box17503_13_gram1103_run : box17503_13_gram1061_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1103_run0 :=
  box17503_13_gram1103_run0_eq

def box17503_13_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1103_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
def box17503_13_gram1103_left : Option (Grid 11) := box17503_13_gram1103_leftRows.map Grid.ofRows
theorem box17503_13_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1103_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram1103_left := by decide +kernel

def box17503_13_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1103_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
def box17503_13_gram1103_right : Option (Grid 11) := box17503_13_gram1103_rightRows.map Grid.ofRows
theorem box17503_13_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1103_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram1103_right := by decide +kernel

theorem box17503_13_gram1165_run : box17503_13_gram853_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram853_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram853_right

def box17503_13_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram853_right 0 0 8 10 (-150724620255938) false).map Grid.toRows)
def box17503_13_gram1165_left : Option (Grid 11) := box17503_13_gram1165_leftRows.map Grid.ofRows
theorem box17503_13_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_13_gram853_right 0 0 8 10 (-150724620255938) false = box17503_13_gram1165_left := by decide +kernel

def box17503_13_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram853_right 0 0 8 10 (-150724620255938) true).map Grid.toRows)
def box17503_13_gram1165_right : Option (Grid 11) := box17503_13_gram1165_rightRows.map Grid.ofRows
theorem box17503_13_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_13_gram853_right 0 0 8 10 (-150724620255938) true = box17503_13_gram1165_right := by decide +kernel

theorem box17503_13_gram1167_run : box17503_13_gram1165_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1165_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1165_right

def box17503_13_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1165_right 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram1167_left : Option (Grid 11) := box17503_13_gram1167_leftRows.map Grid.ofRows
theorem box17503_13_gram1167_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1165_right 0 0 1 8 (152147201492748) false = box17503_13_gram1167_left := by decide +kernel

def box17503_13_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1165_right 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram1167_right : Option (Grid 11) := box17503_13_gram1167_rightRows.map Grid.ofRows
theorem box17503_13_gram1167_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1165_right 0 0 1 8 (152147201492748) true = box17503_13_gram1167_right := by decide +kernel

theorem box17503_13_gram1168_run : box17503_13_gram1167_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1167_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1167_left

def box17503_13_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1167_left 0 0 1 10 (175480232555112) false).map Grid.toRows)
def box17503_13_gram1168_left : Option (Grid 11) := box17503_13_gram1168_leftRows.map Grid.ofRows
theorem box17503_13_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1167_left 0 0 1 10 (175480232555112) false = box17503_13_gram1168_left := by decide +kernel

def box17503_13_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1167_left 0 0 1 10 (175480232555112) true).map Grid.toRows)
def box17503_13_gram1168_right : Option (Grid 11) := box17503_13_gram1168_rightRows.map Grid.ofRows
theorem box17503_13_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1167_left 0 0 1 10 (175480232555112) true = box17503_13_gram1168_right := by decide +kernel

def box17503_13_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1168_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_13_gram1169_run0 : Option (Grid 11) := box17503_13_gram1169_run0Rows.map Grid.ofRows
theorem box17503_13_gram1169_run0_eq : (box17503_13_gram1168_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_13_gram1169_run0 := by decide +kernel

theorem box17503_13_gram1169_run : box17503_13_gram1168_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_13_gram1169_run0 :=
  box17503_13_gram1169_run0_eq

def box17503_13_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1169_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
def box17503_13_gram1169_left : Option (Grid 11) := box17503_13_gram1169_leftRows.map Grid.ofRows
theorem box17503_13_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1169_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram1169_left := by decide +kernel

def box17503_13_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1169_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
def box17503_13_gram1169_right : Option (Grid 11) := box17503_13_gram1169_rightRows.map Grid.ofRows
theorem box17503_13_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1169_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram1169_right := by decide +kernel

theorem box17503_13_gram1216_run : box17503_13_gram682_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram682_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram682_right

def box17503_13_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram682_right 0 0 1 8 (104058558131209) false).map Grid.toRows)
def box17503_13_gram1216_left : Option (Grid 11) := box17503_13_gram1216_leftRows.map Grid.ofRows
theorem box17503_13_gram1216_left_eq : splitChild? row17503Orientation.signs box17503_13_gram682_right 0 0 1 8 (104058558131209) false = box17503_13_gram1216_left := by decide +kernel

def box17503_13_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram682_right 0 0 1 8 (104058558131209) true).map Grid.toRows)
def box17503_13_gram1216_right : Option (Grid 11) := box17503_13_gram1216_rightRows.map Grid.ofRows
theorem box17503_13_gram1216_right_eq : splitChild? row17503Orientation.signs box17503_13_gram682_right 0 0 1 8 (104058558131209) true = box17503_13_gram1216_right := by decide +kernel

theorem box17503_13_gram1217_run : box17503_13_gram1216_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1216_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1216_left

def box17503_13_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1216_left 0 0 1 10 (150724620255937) false).map Grid.toRows)
def box17503_13_gram1217_left : Option (Grid 11) := box17503_13_gram1217_leftRows.map Grid.ofRows
theorem box17503_13_gram1217_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1216_left 0 0 1 10 (150724620255937) false = box17503_13_gram1217_left := by decide +kernel

def box17503_13_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1216_left 0 0 1 10 (150724620255937) true).map Grid.toRows)
def box17503_13_gram1217_right : Option (Grid 11) := box17503_13_gram1217_rightRows.map Grid.ofRows
theorem box17503_13_gram1217_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1216_left 0 0 1 10 (150724620255937) true = box17503_13_gram1217_right := by decide +kernel

theorem box17503_13_gram1282_run : box17503_13_gram1216_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1216_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1216_right

def box17503_13_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1216_right 0 0 1 10 (150724620255937) false).map Grid.toRows)
def box17503_13_gram1282_left : Option (Grid 11) := box17503_13_gram1282_leftRows.map Grid.ofRows
theorem box17503_13_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1216_right 0 0 1 10 (150724620255937) false = box17503_13_gram1282_left := by decide +kernel

def box17503_13_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1216_right 0 0 1 10 (150724620255937) true).map Grid.toRows)
def box17503_13_gram1282_right : Option (Grid 11) := box17503_13_gram1282_rightRows.map Grid.ofRows
theorem box17503_13_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1216_right 0 0 1 10 (150724620255937) true = box17503_13_gram1282_right := by decide +kernel

theorem box17503_13_gram1283_run : box17503_13_gram1282_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1282_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1282_left

def box17503_13_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1282_left 0 0 8 10 (-51702171059240) false).map Grid.toRows)
def box17503_13_gram1283_left : Option (Grid 11) := box17503_13_gram1283_leftRows.map Grid.ofRows
theorem box17503_13_gram1283_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1282_left 0 0 8 10 (-51702171059240) false = box17503_13_gram1283_left := by decide +kernel

def box17503_13_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1282_left 0 0 8 10 (-51702171059240) true).map Grid.toRows)
def box17503_13_gram1283_right : Option (Grid 11) := box17503_13_gram1283_rightRows.map Grid.ofRows
theorem box17503_13_gram1283_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1282_left 0 0 8 10 (-51702171059240) true = box17503_13_gram1283_right := by decide +kernel

theorem box17503_13_gram1284_run : box17503_13_gram1283_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1283_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1283_left

def box17503_13_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1283_left 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram1284_left : Option (Grid 11) := box17503_13_gram1284_leftRows.map Grid.ofRows
theorem box17503_13_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1283_left 0 0 1 8 (152147201492748) false = box17503_13_gram1284_left := by decide +kernel

def box17503_13_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1283_left 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram1284_right : Option (Grid 11) := box17503_13_gram1284_rightRows.map Grid.ofRows
theorem box17503_13_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1283_left 0 0 1 8 (152147201492748) true = box17503_13_gram1284_right := by decide +kernel

def box17503_13_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1284_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
def box17503_13_gram1285_run0 : Option (Grid 11) := box17503_13_gram1285_run0Rows.map Grid.ofRows
theorem box17503_13_gram1285_run0_eq : (box17503_13_gram1284_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_13_gram1285_run0 := by decide +kernel

theorem box17503_13_gram1285_run : box17503_13_gram1284_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_13_gram1285_run0 :=
  box17503_13_gram1285_run0_eq

def box17503_13_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1285_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
def box17503_13_gram1285_left : Option (Grid 11) := box17503_13_gram1285_leftRows.map Grid.ofRows
theorem box17503_13_gram1285_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1285_run0 0 0 1 10 (125969007956762) false = box17503_13_gram1285_left := by decide +kernel

def box17503_13_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1285_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
def box17503_13_gram1285_right : Option (Grid 11) := box17503_13_gram1285_rightRows.map Grid.ofRows
theorem box17503_13_gram1285_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1285_run0 0 0 1 10 (125969007956762) true = box17503_13_gram1285_right := by decide +kernel

def box17503_13_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1284_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1364_run0 : Option (Grid 11) := box17503_13_gram1364_run0Rows.map Grid.ofRows
theorem box17503_13_gram1364_run0_eq : (box17503_13_gram1284_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1364_run0 := by decide +kernel

theorem box17503_13_gram1364_run : box17503_13_gram1284_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1364_run0 :=
  box17503_13_gram1364_run0_eq

def box17503_13_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1364_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
def box17503_13_gram1364_left : Option (Grid 11) := box17503_13_gram1364_leftRows.map Grid.ofRows
theorem box17503_13_gram1364_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1364_run0 0 0 1 10 (125969007956762) false = box17503_13_gram1364_left := by decide +kernel

def box17503_13_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1364_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
def box17503_13_gram1364_right : Option (Grid 11) := box17503_13_gram1364_rightRows.map Grid.ofRows
theorem box17503_13_gram1364_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1364_run0 0 0 1 10 (125969007956762) true = box17503_13_gram1364_right := by decide +kernel

theorem box17503_13_gram1365_run : box17503_13_gram1364_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1364_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1364_left

def box17503_13_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1364_left 0 0 8 10 (-76457783358415) false).map Grid.toRows)
def box17503_13_gram1365_left : Option (Grid 11) := box17503_13_gram1365_leftRows.map Grid.ofRows
theorem box17503_13_gram1365_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1364_left 0 0 8 10 (-76457783358415) false = box17503_13_gram1365_left := by decide +kernel

def box17503_13_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1364_left 0 0 8 10 (-76457783358415) true).map Grid.toRows)
def box17503_13_gram1365_right : Option (Grid 11) := box17503_13_gram1365_rightRows.map Grid.ofRows
theorem box17503_13_gram1365_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1364_left 0 0 8 10 (-76457783358415) true = box17503_13_gram1365_right := by decide +kernel

theorem box17503_13_gram1366_run : box17503_13_gram1365_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1365_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1365_left

def box17503_13_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1365_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1366_left : Option (Grid 11) := box17503_13_gram1366_leftRows.map Grid.ofRows
theorem box17503_13_gram1366_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1365_left 0 0 1 8 (176191523173517) false = box17503_13_gram1366_left := by decide +kernel

def box17503_13_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1365_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1366_right : Option (Grid 11) := box17503_13_gram1366_rightRows.map Grid.ofRows
theorem box17503_13_gram1366_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1365_left 0 0 1 8 (176191523173517) true = box17503_13_gram1366_right := by decide +kernel

def box17503_13_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1366_right.bind (run row17503Orientation.signs 3 0x938191a88431))).map Grid.toRows)
def box17503_13_gram1394_run0 : Option (Grid 11) := box17503_13_gram1394_run0Rows.map Grid.ofRows
theorem box17503_13_gram1394_run0_eq : (box17503_13_gram1366_right.bind (run row17503Orientation.signs 3 0x938191a88431)) = box17503_13_gram1394_run0 := by decide +kernel

theorem box17503_13_gram1394_run : box17503_13_gram1366_right.bind (run row17503Orientation.signs 3 0x938191a88431) = box17503_13_gram1394_run0 :=
  box17503_13_gram1394_run0_eq

def box17503_13_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1394_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
def box17503_13_gram1394_left : Option (Grid 11) := box17503_13_gram1394_leftRows.map Grid.ofRows
theorem box17503_13_gram1394_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1394_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1394_left := by decide +kernel

def box17503_13_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1394_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
def box17503_13_gram1394_right : Option (Grid 11) := box17503_13_gram1394_rightRows.map Grid.ofRows
theorem box17503_13_gram1394_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1394_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1394_right := by decide +kernel

theorem box17503_13_gram1395_run : box17503_13_gram1394_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1394_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1394_left

def box17503_13_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1394_left 0 0 8 10 (-88835589508002) false).map Grid.toRows)
def box17503_13_gram1395_left : Option (Grid 11) := box17503_13_gram1395_leftRows.map Grid.ofRows
theorem box17503_13_gram1395_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1394_left 0 0 8 10 (-88835589508002) false = box17503_13_gram1395_left := by decide +kernel

def box17503_13_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1394_left 0 0 8 10 (-88835589508002) true).map Grid.toRows)
def box17503_13_gram1395_right : Option (Grid 11) := box17503_13_gram1395_rightRows.map Grid.ofRows
theorem box17503_13_gram1395_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1394_left 0 0 8 10 (-88835589508002) true = box17503_13_gram1395_right := by decide +kernel

def box17503_13_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1394_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_13_gram1424_run0 : Option (Grid 11) := box17503_13_gram1424_run0Rows.map Grid.ofRows
theorem box17503_13_gram1424_run0_eq : (box17503_13_gram1394_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram1424_run0 := by decide +kernel

theorem box17503_13_gram1424_run : box17503_13_gram1394_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram1424_run0 :=
  box17503_13_gram1424_run0_eq

def box17503_13_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1424_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
def box17503_13_gram1424_left : Option (Grid 11) := box17503_13_gram1424_leftRows.map Grid.ofRows
theorem box17503_13_gram1424_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1424_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1424_left := by decide +kernel

def box17503_13_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1424_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
def box17503_13_gram1424_right : Option (Grid 11) := box17503_13_gram1424_rightRows.map Grid.ofRows
theorem box17503_13_gram1424_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1424_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1424_right := by decide +kernel

theorem box17503_13_gram1459_run : box17503_13_gram1365_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1365_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1365_right

def box17503_13_gram1459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1365_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1459_left : Option (Grid 11) := box17503_13_gram1459_leftRows.map Grid.ofRows
theorem box17503_13_gram1459_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1365_right 0 0 1 8 (176191523173517) false = box17503_13_gram1459_left := by decide +kernel

def box17503_13_gram1459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1365_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1459_right : Option (Grid 11) := box17503_13_gram1459_rightRows.map Grid.ofRows
theorem box17503_13_gram1459_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1365_right 0 0 1 8 (176191523173517) true = box17503_13_gram1459_right := by decide +kernel

def box17503_13_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1459_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1479_run0 : Option (Grid 11) := box17503_13_gram1479_run0Rows.map Grid.ofRows
theorem box17503_13_gram1479_run0_eq : (box17503_13_gram1459_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1479_run0 := by decide +kernel

theorem box17503_13_gram1479_run : box17503_13_gram1459_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1479_run0 :=
  box17503_13_gram1479_run0_eq

def box17503_13_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1479_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
def box17503_13_gram1479_left : Option (Grid 11) := box17503_13_gram1479_leftRows.map Grid.ofRows
theorem box17503_13_gram1479_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1479_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram1479_left := by decide +kernel

def box17503_13_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1479_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
def box17503_13_gram1479_right : Option (Grid 11) := box17503_13_gram1479_rightRows.map Grid.ofRows
theorem box17503_13_gram1479_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1479_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram1479_right := by decide +kernel

def box17503_13_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1364_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_13_gram1530_run0 : Option (Grid 11) := box17503_13_gram1530_run0Rows.map Grid.ofRows
theorem box17503_13_gram1530_run0_eq : (box17503_13_gram1364_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram1530_run0 := by decide +kernel

theorem box17503_13_gram1530_run : box17503_13_gram1364_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram1530_run0 :=
  box17503_13_gram1530_run0_eq

def box17503_13_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1530_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
def box17503_13_gram1530_left : Option (Grid 11) := box17503_13_gram1530_leftRows.map Grid.ofRows
theorem box17503_13_gram1530_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1530_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram1530_left := by decide +kernel

def box17503_13_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1530_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
def box17503_13_gram1530_right : Option (Grid 11) := box17503_13_gram1530_rightRows.map Grid.ofRows
theorem box17503_13_gram1530_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1530_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram1530_right := by decide +kernel

theorem box17503_13_gram1531_run : box17503_13_gram1530_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1530_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1530_left

def box17503_13_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1530_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1531_left : Option (Grid 11) := box17503_13_gram1531_leftRows.map Grid.ofRows
theorem box17503_13_gram1531_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1530_left 0 0 1 8 (176191523173517) false = box17503_13_gram1531_left := by decide +kernel

def box17503_13_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1530_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1531_right : Option (Grid 11) := box17503_13_gram1531_rightRows.map Grid.ofRows
theorem box17503_13_gram1531_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1530_left 0 0 1 8 (176191523173517) true = box17503_13_gram1531_right := by decide +kernel

theorem box17503_13_gram1532_run : box17503_13_gram1531_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1531_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1531_left

def box17503_13_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1531_left 0 0 1 10 (138346814106349) false).map Grid.toRows)
def box17503_13_gram1532_left : Option (Grid 11) := box17503_13_gram1532_leftRows.map Grid.ofRows
theorem box17503_13_gram1532_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1531_left 0 0 1 10 (138346814106349) false = box17503_13_gram1532_left := by decide +kernel

def box17503_13_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1531_left 0 0 1 10 (138346814106349) true).map Grid.toRows)
def box17503_13_gram1532_right : Option (Grid 11) := box17503_13_gram1532_rightRows.map Grid.ofRows
theorem box17503_13_gram1532_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1531_left 0 0 1 10 (138346814106349) true = box17503_13_gram1532_right := by decide +kernel

def box17503_13_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1531_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431))).map Grid.toRows)
def box17503_13_gram1579_run0 : Option (Grid 11) := box17503_13_gram1579_run0Rows.map Grid.ofRows
theorem box17503_13_gram1579_run0_eq : (box17503_13_gram1531_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431)) = box17503_13_gram1579_run0 := by decide +kernel

theorem box17503_13_gram1579_run : box17503_13_gram1531_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431) = box17503_13_gram1579_run0 :=
  box17503_13_gram1579_run0_eq

def box17503_13_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1579_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
def box17503_13_gram1579_left : Option (Grid 11) := box17503_13_gram1579_leftRows.map Grid.ofRows
theorem box17503_13_gram1579_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1579_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1579_left := by decide +kernel

def box17503_13_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1579_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
def box17503_13_gram1579_right : Option (Grid 11) := box17503_13_gram1579_rightRows.map Grid.ofRows
theorem box17503_13_gram1579_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1579_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1579_right := by decide +kernel

theorem box17503_13_gram1604_run : box17503_13_gram1530_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1530_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1530_right

def box17503_13_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1530_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1604_left : Option (Grid 11) := box17503_13_gram1604_leftRows.map Grid.ofRows
theorem box17503_13_gram1604_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1530_right 0 0 1 8 (176191523173517) false = box17503_13_gram1604_left := by decide +kernel

def box17503_13_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1530_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1604_right : Option (Grid 11) := box17503_13_gram1604_rightRows.map Grid.ofRows
theorem box17503_13_gram1604_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1530_right 0 0 1 8 (176191523173517) true = box17503_13_gram1604_right := by decide +kernel

def box17503_13_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1604_right.bind (run row17503Orientation.signs 3 0x938191a88431))).map Grid.toRows)
def box17503_13_gram1630_run0 : Option (Grid 11) := box17503_13_gram1630_run0Rows.map Grid.ofRows
theorem box17503_13_gram1630_run0_eq : (box17503_13_gram1604_right.bind (run row17503Orientation.signs 3 0x938191a88431)) = box17503_13_gram1630_run0 := by decide +kernel

theorem box17503_13_gram1630_run : box17503_13_gram1604_right.bind (run row17503Orientation.signs 3 0x938191a88431) = box17503_13_gram1630_run0 :=
  box17503_13_gram1630_run0_eq

def box17503_13_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1630_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
def box17503_13_gram1630_left : Option (Grid 11) := box17503_13_gram1630_leftRows.map Grid.ofRows
theorem box17503_13_gram1630_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1630_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1630_left := by decide +kernel

def box17503_13_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1630_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
def box17503_13_gram1630_right : Option (Grid 11) := box17503_13_gram1630_rightRows.map Grid.ofRows
theorem box17503_13_gram1630_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1630_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1630_right := by decide +kernel

theorem box17503_13_gram1631_run : box17503_13_gram1630_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1630_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1630_left

def box17503_13_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1630_left 0 0 8 10 (-64079977208828) false).map Grid.toRows)
def box17503_13_gram1631_left : Option (Grid 11) := box17503_13_gram1631_leftRows.map Grid.ofRows
theorem box17503_13_gram1631_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1630_left 0 0 8 10 (-64079977208828) false = box17503_13_gram1631_left := by decide +kernel

def box17503_13_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1630_left 0 0 8 10 (-64079977208828) true).map Grid.toRows)
def box17503_13_gram1631_right : Option (Grid 11) := box17503_13_gram1631_rightRows.map Grid.ofRows
theorem box17503_13_gram1631_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1630_left 0 0 8 10 (-64079977208828) true = box17503_13_gram1631_right := by decide +kernel

theorem box17503_13_gram1681_run : box17503_13_gram1283_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1283_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1283_right

def box17503_13_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1283_right 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram1681_left : Option (Grid 11) := box17503_13_gram1681_leftRows.map Grid.ofRows
theorem box17503_13_gram1681_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1283_right 0 0 1 8 (152147201492748) false = box17503_13_gram1681_left := by decide +kernel

def box17503_13_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1283_right 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram1681_right : Option (Grid 11) := box17503_13_gram1681_rightRows.map Grid.ofRows
theorem box17503_13_gram1681_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1283_right 0 0 1 8 (152147201492748) true = box17503_13_gram1681_right := by decide +kernel

def box17503_13_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1681_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_13_gram1682_run0 : Option (Grid 11) := box17503_13_gram1682_run0Rows.map Grid.ofRows
theorem box17503_13_gram1682_run0_eq : (box17503_13_gram1681_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1682_run0 := by decide +kernel

theorem box17503_13_gram1682_run : box17503_13_gram1681_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1682_run0 :=
  box17503_13_gram1682_run0_eq

def box17503_13_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1682_run0 0 0 8 10 (-26946558760065) false).map Grid.toRows)
def box17503_13_gram1682_left : Option (Grid 11) := box17503_13_gram1682_leftRows.map Grid.ofRows
theorem box17503_13_gram1682_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1682_run0 0 0 8 10 (-26946558760065) false = box17503_13_gram1682_left := by decide +kernel

def box17503_13_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1682_run0 0 0 8 10 (-26946558760065) true).map Grid.toRows)
def box17503_13_gram1682_right : Option (Grid 11) := box17503_13_gram1682_rightRows.map Grid.ofRows
theorem box17503_13_gram1682_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1682_run0 0 0 8 10 (-26946558760065) true = box17503_13_gram1682_right := by decide +kernel

def box17503_13_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1681_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1739_run0 : Option (Grid 11) := box17503_13_gram1739_run0Rows.map Grid.ofRows
theorem box17503_13_gram1739_run0_eq : (box17503_13_gram1681_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1739_run0 := by decide +kernel

theorem box17503_13_gram1739_run : box17503_13_gram1681_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1739_run0 :=
  box17503_13_gram1739_run0_eq

def box17503_13_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1739_run0 0 0 8 10 (-26946558760065) false).map Grid.toRows)
def box17503_13_gram1739_left : Option (Grid 11) := box17503_13_gram1739_leftRows.map Grid.ofRows
theorem box17503_13_gram1739_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1739_run0 0 0 8 10 (-26946558760065) false = box17503_13_gram1739_left := by decide +kernel

def box17503_13_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1739_run0 0 0 8 10 (-26946558760065) true).map Grid.toRows)
def box17503_13_gram1739_right : Option (Grid 11) := box17503_13_gram1739_rightRows.map Grid.ofRows
theorem box17503_13_gram1739_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1739_run0 0 0 8 10 (-26946558760065) true = box17503_13_gram1739_right := by decide +kernel

theorem box17503_13_gram1740_run : box17503_13_gram1739_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1739_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1739_left

def box17503_13_gram1740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1739_left 0 0 1 10 (125969007956762) false).map Grid.toRows)
def box17503_13_gram1740_left : Option (Grid 11) := box17503_13_gram1740_leftRows.map Grid.ofRows
theorem box17503_13_gram1740_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1739_left 0 0 1 10 (125969007956762) false = box17503_13_gram1740_left := by decide +kernel

def box17503_13_gram1740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1739_left 0 0 1 10 (125969007956762) true).map Grid.toRows)
def box17503_13_gram1740_right : Option (Grid 11) := box17503_13_gram1740_rightRows.map Grid.ofRows
theorem box17503_13_gram1740_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1739_left 0 0 1 10 (125969007956762) true = box17503_13_gram1740_right := by decide +kernel

theorem box17503_13_gram1741_run : box17503_13_gram1740_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1740_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1740_left

def box17503_13_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1740_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1741_left : Option (Grid 11) := box17503_13_gram1741_leftRows.map Grid.ofRows
theorem box17503_13_gram1741_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1740_left 0 0 1 8 (176191523173517) false = box17503_13_gram1741_left := by decide +kernel

def box17503_13_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1740_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1741_right : Option (Grid 11) := box17503_13_gram1741_rightRows.map Grid.ofRows
theorem box17503_13_gram1741_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1740_left 0 0 1 8 (176191523173517) true = box17503_13_gram1741_right := by decide +kernel

def box17503_13_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1741_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1755_run0 : Option (Grid 11) := box17503_13_gram1755_run0Rows.map Grid.ofRows
theorem box17503_13_gram1755_run0_eq : (box17503_13_gram1741_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1755_run0 := by decide +kernel

theorem box17503_13_gram1755_run : box17503_13_gram1741_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1755_run0 :=
  box17503_13_gram1755_run0_eq

def box17503_13_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1755_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
def box17503_13_gram1755_left : Option (Grid 11) := box17503_13_gram1755_leftRows.map Grid.ofRows
theorem box17503_13_gram1755_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1755_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1755_left := by decide +kernel

def box17503_13_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1755_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
def box17503_13_gram1755_right : Option (Grid 11) := box17503_13_gram1755_rightRows.map Grid.ofRows
theorem box17503_13_gram1755_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1755_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1755_right := by decide +kernel

def box17503_13_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1740_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_13_gram1802_run0 : Option (Grid 11) := box17503_13_gram1802_run0Rows.map Grid.ofRows
theorem box17503_13_gram1802_run0_eq : (box17503_13_gram1740_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_13_gram1802_run0 := by decide +kernel

theorem box17503_13_gram1802_run : box17503_13_gram1740_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_13_gram1802_run0 :=
  box17503_13_gram1802_run0_eq

def box17503_13_gram1802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1802_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1802_left : Option (Grid 11) := box17503_13_gram1802_leftRows.map Grid.ofRows
theorem box17503_13_gram1802_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1802_run0 0 0 1 8 (176191523173517) false = box17503_13_gram1802_left := by decide +kernel

def box17503_13_gram1802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1802_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1802_right : Option (Grid 11) := box17503_13_gram1802_rightRows.map Grid.ofRows
theorem box17503_13_gram1802_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1802_run0 0 0 1 8 (176191523173517) true = box17503_13_gram1802_right := by decide +kernel

def box17503_13_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1802_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
def box17503_13_gram1803_run0 : Option (Grid 11) := box17503_13_gram1803_run0Rows.map Grid.ofRows
theorem box17503_13_gram1803_run0_eq : (box17503_13_gram1802_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_13_gram1803_run0 := by decide +kernel

theorem box17503_13_gram1803_run : box17503_13_gram1802_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_13_gram1803_run0 :=
  box17503_13_gram1803_run0_eq

def box17503_13_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1803_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
def box17503_13_gram1803_left : Option (Grid 11) := box17503_13_gram1803_leftRows.map Grid.ofRows
theorem box17503_13_gram1803_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1803_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1803_left := by decide +kernel

def box17503_13_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1803_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
def box17503_13_gram1803_right : Option (Grid 11) := box17503_13_gram1803_rightRows.map Grid.ofRows
theorem box17503_13_gram1803_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1803_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1803_right := by decide +kernel

def box17503_13_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1802_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1832_run0 : Option (Grid 11) := box17503_13_gram1832_run0Rows.map Grid.ofRows
theorem box17503_13_gram1832_run0_eq : (box17503_13_gram1802_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1832_run0 := by decide +kernel

theorem box17503_13_gram1832_run : box17503_13_gram1802_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1832_run0 :=
  box17503_13_gram1832_run0_eq

def box17503_13_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1832_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
def box17503_13_gram1832_left : Option (Grid 11) := box17503_13_gram1832_leftRows.map Grid.ofRows
theorem box17503_13_gram1832_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1832_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1832_left := by decide +kernel

def box17503_13_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1832_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
def box17503_13_gram1832_right : Option (Grid 11) := box17503_13_gram1832_rightRows.map Grid.ofRows
theorem box17503_13_gram1832_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1832_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1832_right := by decide +kernel

def box17503_13_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1739_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
def box17503_13_gram1879_run0 : Option (Grid 11) := box17503_13_gram1879_run0Rows.map Grid.ofRows
theorem box17503_13_gram1879_run0_eq : (box17503_13_gram1739_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_13_gram1879_run0 := by decide +kernel

theorem box17503_13_gram1879_run : box17503_13_gram1739_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_13_gram1879_run0 :=
  box17503_13_gram1879_run0_eq

def box17503_13_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1879_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
def box17503_13_gram1879_left : Option (Grid 11) := box17503_13_gram1879_leftRows.map Grid.ofRows
theorem box17503_13_gram1879_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1879_run0 0 0 1 10 (125969007956762) false = box17503_13_gram1879_left := by decide +kernel

def box17503_13_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1879_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
def box17503_13_gram1879_right : Option (Grid 11) := box17503_13_gram1879_rightRows.map Grid.ofRows
theorem box17503_13_gram1879_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1879_run0 0 0 1 10 (125969007956762) true = box17503_13_gram1879_right := by decide +kernel

theorem box17503_13_gram1880_run : box17503_13_gram1879_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1879_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1879_left

def box17503_13_gram1880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1879_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1880_left : Option (Grid 11) := box17503_13_gram1880_leftRows.map Grid.ofRows
theorem box17503_13_gram1880_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1879_left 0 0 1 8 (176191523173517) false = box17503_13_gram1880_left := by decide +kernel

def box17503_13_gram1880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1879_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1880_right : Option (Grid 11) := box17503_13_gram1880_rightRows.map Grid.ofRows
theorem box17503_13_gram1880_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1879_left 0 0 1 8 (176191523173517) true = box17503_13_gram1880_right := by decide +kernel

def box17503_13_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1880_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
def box17503_13_gram1890_run0 : Option (Grid 11) := box17503_13_gram1890_run0Rows.map Grid.ofRows
theorem box17503_13_gram1890_run0_eq : (box17503_13_gram1880_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_13_gram1890_run0 := by decide +kernel

theorem box17503_13_gram1890_run : box17503_13_gram1880_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_13_gram1890_run0 :=
  box17503_13_gram1890_run0_eq

def box17503_13_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1890_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
def box17503_13_gram1890_left : Option (Grid 11) := box17503_13_gram1890_leftRows.map Grid.ofRows
theorem box17503_13_gram1890_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1890_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1890_left := by decide +kernel

def box17503_13_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1890_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
def box17503_13_gram1890_right : Option (Grid 11) := box17503_13_gram1890_rightRows.map Grid.ofRows
theorem box17503_13_gram1890_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1890_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1890_right := by decide +kernel

def box17503_13_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1890_left.bind (run row17503Orientation.signs 2 0x51a8a285))).map Grid.toRows)
def box17503_13_gram1891_run0 : Option (Grid 11) := box17503_13_gram1891_run0Rows.map Grid.ofRows
theorem box17503_13_gram1891_run0_eq : (box17503_13_gram1890_left.bind (run row17503Orientation.signs 2 0x51a8a285)) = box17503_13_gram1891_run0 := by decide +kernel

theorem box17503_13_gram1891_run : box17503_13_gram1890_left.bind (run row17503Orientation.signs 2 0x51a8a285) = box17503_13_gram1891_run0 :=
  box17503_13_gram1891_run0_eq

def box17503_13_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1891_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
def box17503_13_gram1891_left : Option (Grid 11) := box17503_13_gram1891_leftRows.map Grid.ofRows
theorem box17503_13_gram1891_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1891_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1891_left := by decide +kernel

def box17503_13_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1891_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
def box17503_13_gram1891_right : Option (Grid 11) := box17503_13_gram1891_rightRows.map Grid.ofRows
theorem box17503_13_gram1891_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1891_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1891_right := by decide +kernel

def box17503_13_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1879_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_13_gram1917_run0 : Option (Grid 11) := box17503_13_gram1917_run0Rows.map Grid.ofRows
theorem box17503_13_gram1917_run0_eq : (box17503_13_gram1879_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_13_gram1917_run0 := by decide +kernel

theorem box17503_13_gram1917_run : box17503_13_gram1879_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_13_gram1917_run0 :=
  box17503_13_gram1917_run0_eq

def box17503_13_gram1917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1917_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram1917_left : Option (Grid 11) := box17503_13_gram1917_leftRows.map Grid.ofRows
theorem box17503_13_gram1917_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1917_run0 0 0 1 8 (176191523173517) false = box17503_13_gram1917_left := by decide +kernel

def box17503_13_gram1917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1917_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram1917_right : Option (Grid 11) := box17503_13_gram1917_rightRows.map Grid.ofRows
theorem box17503_13_gram1917_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1917_run0 0 0 1 8 (176191523173517) true = box17503_13_gram1917_right := by decide +kernel

def box17503_13_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1917_left.bind (run row17503Orientation.signs 2 0x904140a1))).map Grid.toRows)
def box17503_13_gram1918_run0 : Option (Grid 11) := box17503_13_gram1918_run0Rows.map Grid.ofRows
theorem box17503_13_gram1918_run0_eq : (box17503_13_gram1917_left.bind (run row17503Orientation.signs 2 0x904140a1)) = box17503_13_gram1918_run0 := by decide +kernel

theorem box17503_13_gram1918_run : box17503_13_gram1917_left.bind (run row17503Orientation.signs 2 0x904140a1) = box17503_13_gram1918_run0 :=
  box17503_13_gram1918_run0_eq

def box17503_13_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1918_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
def box17503_13_gram1918_left : Option (Grid 11) := box17503_13_gram1918_leftRows.map Grid.ofRows
theorem box17503_13_gram1918_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1918_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1918_left := by decide +kernel

def box17503_13_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1918_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
def box17503_13_gram1918_right : Option (Grid 11) := box17503_13_gram1918_rightRows.map Grid.ofRows
theorem box17503_13_gram1918_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1918_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1918_right := by decide +kernel

def box17503_13_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1917_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_13_gram1949_run0 : Option (Grid 11) := box17503_13_gram1949_run0Rows.map Grid.ofRows
theorem box17503_13_gram1949_run0_eq : (box17503_13_gram1917_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram1949_run0 := by decide +kernel

theorem box17503_13_gram1949_run : box17503_13_gram1917_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram1949_run0 :=
  box17503_13_gram1949_run0_eq

def box17503_13_gram1949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1949_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
def box17503_13_gram1949_left : Option (Grid 11) := box17503_13_gram1949_leftRows.map Grid.ofRows
theorem box17503_13_gram1949_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1949_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1949_left := by decide +kernel

def box17503_13_gram1949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1949_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
def box17503_13_gram1949_right : Option (Grid 11) := box17503_13_gram1949_rightRows.map Grid.ofRows
theorem box17503_13_gram1949_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1949_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1949_right := by decide +kernel

def box17503_13_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1282_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_13_gram1984_run0 : Option (Grid 11) := box17503_13_gram1984_run0Rows.map Grid.ofRows
theorem box17503_13_gram1984_run0_eq : (box17503_13_gram1282_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram1984_run0 := by decide +kernel

theorem box17503_13_gram1984_run : box17503_13_gram1282_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram1984_run0 :=
  box17503_13_gram1984_run0_eq

def box17503_13_gram1984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1984_run0 0 0 8 10 (-51702171059240) false).map Grid.toRows)
def box17503_13_gram1984_left : Option (Grid 11) := box17503_13_gram1984_leftRows.map Grid.ofRows
theorem box17503_13_gram1984_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1984_run0 0 0 8 10 (-51702171059240) false = box17503_13_gram1984_left := by decide +kernel

def box17503_13_gram1984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1984_run0 0 0 8 10 (-51702171059240) true).map Grid.toRows)
def box17503_13_gram1984_right : Option (Grid 11) := box17503_13_gram1984_rightRows.map Grid.ofRows
theorem box17503_13_gram1984_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1984_run0 0 0 8 10 (-51702171059240) true = box17503_13_gram1984_right := by decide +kernel

theorem box17503_13_gram1985_run : box17503_13_gram1984_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1984_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1984_left

def box17503_13_gram1985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1984_left 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram1985_left : Option (Grid 11) := box17503_13_gram1985_leftRows.map Grid.ofRows
theorem box17503_13_gram1985_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1984_left 0 0 1 8 (152147201492748) false = box17503_13_gram1985_left := by decide +kernel

def box17503_13_gram1985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1984_left 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram1985_right : Option (Grid 11) := box17503_13_gram1985_rightRows.map Grid.ofRows
theorem box17503_13_gram1985_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1984_left 0 0 1 8 (152147201492748) true = box17503_13_gram1985_right := by decide +kernel

theorem box17503_13_gram1986_run : box17503_13_gram1985_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1985_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1985_left

def box17503_13_gram1986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1985_left 0 0 1 10 (175480232555112) false).map Grid.toRows)
def box17503_13_gram1986_left : Option (Grid 11) := box17503_13_gram1986_leftRows.map Grid.ofRows
theorem box17503_13_gram1986_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1985_left 0 0 1 10 (175480232555112) false = box17503_13_gram1986_left := by decide +kernel

def box17503_13_gram1986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1985_left 0 0 1 10 (175480232555112) true).map Grid.toRows)
def box17503_13_gram1986_right : Option (Grid 11) := box17503_13_gram1986_rightRows.map Grid.ofRows
theorem box17503_13_gram1986_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1985_left 0 0 1 10 (175480232555112) true = box17503_13_gram1986_right := by decide +kernel

theorem box17503_13_gram1987_run : box17503_13_gram1986_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1986_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1986_left

def box17503_13_gram1987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1986_left 0 0 8 10 (-76457783358415) false).map Grid.toRows)
def box17503_13_gram1987_left : Option (Grid 11) := box17503_13_gram1987_leftRows.map Grid.ofRows
theorem box17503_13_gram1987_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1986_left 0 0 8 10 (-76457783358415) false = box17503_13_gram1987_left := by decide +kernel

def box17503_13_gram1987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1986_left 0 0 8 10 (-76457783358415) true).map Grid.toRows)
def box17503_13_gram1987_right : Option (Grid 11) := box17503_13_gram1987_rightRows.map Grid.ofRows
theorem box17503_13_gram1987_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1986_left 0 0 8 10 (-76457783358415) true = box17503_13_gram1987_right := by decide +kernel

theorem box17503_13_gram1988_run : box17503_13_gram1987_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1987_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1987_left

def box17503_13_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1987_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
def box17503_13_gram1988_left : Option (Grid 11) := box17503_13_gram1988_leftRows.map Grid.ofRows
theorem box17503_13_gram1988_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1987_left 0 0 1 8 (128102879811978) false = box17503_13_gram1988_left := by decide +kernel

def box17503_13_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1987_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
def box17503_13_gram1988_right : Option (Grid 11) := box17503_13_gram1988_rightRows.map Grid.ofRows
theorem box17503_13_gram1988_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1987_left 0 0 1 8 (128102879811978) true = box17503_13_gram1988_right := by decide +kernel

def box17503_13_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1986_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
def box17503_13_gram2050_run0 : Option (Grid 11) := box17503_13_gram2050_run0Rows.map Grid.ofRows
theorem box17503_13_gram2050_run0_eq : (box17503_13_gram1986_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_13_gram2050_run0 := by decide +kernel

theorem box17503_13_gram2050_run : box17503_13_gram1986_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_13_gram2050_run0 :=
  box17503_13_gram2050_run0_eq

def box17503_13_gram2050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2050_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
def box17503_13_gram2050_left : Option (Grid 11) := box17503_13_gram2050_leftRows.map Grid.ofRows
theorem box17503_13_gram2050_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2050_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram2050_left := by decide +kernel

def box17503_13_gram2050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2050_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
def box17503_13_gram2050_right : Option (Grid 11) := box17503_13_gram2050_rightRows.map Grid.ofRows
theorem box17503_13_gram2050_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2050_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram2050_right := by decide +kernel

theorem box17503_13_gram2087_run : box17503_13_gram1985_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1985_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1985_right

def box17503_13_gram2087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1985_right 0 0 1 10 (175480232555112) false).map Grid.toRows)
def box17503_13_gram2087_left : Option (Grid 11) := box17503_13_gram2087_leftRows.map Grid.ofRows
theorem box17503_13_gram2087_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1985_right 0 0 1 10 (175480232555112) false = box17503_13_gram2087_left := by decide +kernel

def box17503_13_gram2087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1985_right 0 0 1 10 (175480232555112) true).map Grid.toRows)
def box17503_13_gram2087_right : Option (Grid 11) := box17503_13_gram2087_rightRows.map Grid.ofRows
theorem box17503_13_gram2087_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1985_right 0 0 1 10 (175480232555112) true = box17503_13_gram2087_right := by decide +kernel

theorem box17503_13_gram2088_run : box17503_13_gram2087_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2087_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2087_left

def box17503_13_gram2088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2087_left 0 0 8 10 (-76457783358415) false).map Grid.toRows)
def box17503_13_gram2088_left : Option (Grid 11) := box17503_13_gram2088_leftRows.map Grid.ofRows
theorem box17503_13_gram2088_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2087_left 0 0 8 10 (-76457783358415) false = box17503_13_gram2088_left := by decide +kernel

def box17503_13_gram2088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2087_left 0 0 8 10 (-76457783358415) true).map Grid.toRows)
def box17503_13_gram2088_right : Option (Grid 11) := box17503_13_gram2088_rightRows.map Grid.ofRows
theorem box17503_13_gram2088_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2087_left 0 0 8 10 (-76457783358415) true = box17503_13_gram2088_right := by decide +kernel

theorem box17503_13_gram2102_run : box17503_13_gram2088_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2088_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2088_right

def box17503_13_gram2102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2088_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram2102_left : Option (Grid 11) := box17503_13_gram2102_leftRows.map Grid.ofRows
theorem box17503_13_gram2102_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2088_right 0 0 1 8 (176191523173517) false = box17503_13_gram2102_left := by decide +kernel

def box17503_13_gram2102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2088_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram2102_right : Option (Grid 11) := box17503_13_gram2102_rightRows.map Grid.ofRows
theorem box17503_13_gram2102_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2088_right 0 0 1 8 (176191523173517) true = box17503_13_gram2102_right := by decide +kernel

theorem box17503_13_gram2103_run : box17503_13_gram2102_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2102_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2102_left

def box17503_13_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2102_left 0 0 1 10 (163102426405524) false).map Grid.toRows)
def box17503_13_gram2103_left : Option (Grid 11) := box17503_13_gram2103_leftRows.map Grid.ofRows
theorem box17503_13_gram2103_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2102_left 0 0 1 10 (163102426405524) false = box17503_13_gram2103_left := by decide +kernel

def box17503_13_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2102_left 0 0 1 10 (163102426405524) true).map Grid.toRows)
def box17503_13_gram2103_right : Option (Grid 11) := box17503_13_gram2103_rightRows.map Grid.ofRows
theorem box17503_13_gram2103_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2102_left 0 0 1 10 (163102426405524) true = box17503_13_gram2103_right := by decide +kernel

theorem box17503_13_gram2144_run : box17503_13_gram1984_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1984_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1984_right

def box17503_13_gram2144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1984_right 0 0 1 8 (152147201492748) false).map Grid.toRows)
def box17503_13_gram2144_left : Option (Grid 11) := box17503_13_gram2144_leftRows.map Grid.ofRows
theorem box17503_13_gram2144_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1984_right 0 0 1 8 (152147201492748) false = box17503_13_gram2144_left := by decide +kernel

def box17503_13_gram2144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1984_right 0 0 1 8 (152147201492748) true).map Grid.toRows)
def box17503_13_gram2144_right : Option (Grid 11) := box17503_13_gram2144_rightRows.map Grid.ofRows
theorem box17503_13_gram2144_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1984_right 0 0 1 8 (152147201492748) true = box17503_13_gram2144_right := by decide +kernel

def box17503_13_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2144_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_13_gram2145_run0 : Option (Grid 11) := box17503_13_gram2145_run0Rows.map Grid.ofRows
theorem box17503_13_gram2145_run0_eq : (box17503_13_gram2144_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram2145_run0 := by decide +kernel

theorem box17503_13_gram2145_run : box17503_13_gram2144_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram2145_run0 :=
  box17503_13_gram2145_run0_eq

def box17503_13_gram2145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2145_run0 0 0 1 10 (175480232555112) false).map Grid.toRows)
def box17503_13_gram2145_left : Option (Grid 11) := box17503_13_gram2145_leftRows.map Grid.ofRows
theorem box17503_13_gram2145_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2145_run0 0 0 1 10 (175480232555112) false = box17503_13_gram2145_left := by decide +kernel

def box17503_13_gram2145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2145_run0 0 0 1 10 (175480232555112) true).map Grid.toRows)
def box17503_13_gram2145_right : Option (Grid 11) := box17503_13_gram2145_rightRows.map Grid.ofRows
theorem box17503_13_gram2145_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2145_run0 0 0 1 10 (175480232555112) true = box17503_13_gram2145_right := by decide +kernel

theorem box17503_13_gram2146_run : box17503_13_gram2145_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2145_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2145_left

def box17503_13_gram2146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2145_left 0 0 8 10 (-26946558760065) false).map Grid.toRows)
def box17503_13_gram2146_left : Option (Grid 11) := box17503_13_gram2146_leftRows.map Grid.ofRows
theorem box17503_13_gram2146_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2145_left 0 0 8 10 (-26946558760065) false = box17503_13_gram2146_left := by decide +kernel

def box17503_13_gram2146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2145_left 0 0 8 10 (-26946558760065) true).map Grid.toRows)
def box17503_13_gram2146_right : Option (Grid 11) := box17503_13_gram2146_rightRows.map Grid.ofRows
theorem box17503_13_gram2146_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2145_left 0 0 8 10 (-26946558760065) true = box17503_13_gram2146_right := by decide +kernel

def box17503_13_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2145_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_13_gram2189_run0 : Option (Grid 11) := box17503_13_gram2189_run0Rows.map Grid.ofRows
theorem box17503_13_gram2189_run0_eq : (box17503_13_gram2145_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram2189_run0 := by decide +kernel

theorem box17503_13_gram2189_run : box17503_13_gram2145_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram2189_run0 :=
  box17503_13_gram2189_run0_eq

def box17503_13_gram2189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2189_run0 0 0 8 10 (-26946558760065) false).map Grid.toRows)
def box17503_13_gram2189_left : Option (Grid 11) := box17503_13_gram2189_leftRows.map Grid.ofRows
theorem box17503_13_gram2189_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2189_run0 0 0 8 10 (-26946558760065) false = box17503_13_gram2189_left := by decide +kernel

def box17503_13_gram2189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2189_run0 0 0 8 10 (-26946558760065) true).map Grid.toRows)
def box17503_13_gram2189_right : Option (Grid 11) := box17503_13_gram2189_rightRows.map Grid.ofRows
theorem box17503_13_gram2189_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2189_run0 0 0 8 10 (-26946558760065) true = box17503_13_gram2189_right := by decide +kernel

theorem box17503_13_gram2236_run : box17503_13_gram2144_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2144_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2144_right

def box17503_13_gram2236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2144_right 0 0 1 10 (175480232555112) false).map Grid.toRows)
def box17503_13_gram2236_left : Option (Grid 11) := box17503_13_gram2236_leftRows.map Grid.ofRows
theorem box17503_13_gram2236_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2144_right 0 0 1 10 (175480232555112) false = box17503_13_gram2236_left := by decide +kernel

def box17503_13_gram2236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2144_right 0 0 1 10 (175480232555112) true).map Grid.toRows)
def box17503_13_gram2236_right : Option (Grid 11) := box17503_13_gram2236_rightRows.map Grid.ofRows
theorem box17503_13_gram2236_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2144_right 0 0 1 10 (175480232555112) true = box17503_13_gram2236_right := by decide +kernel

theorem box17503_13_gram2237_run : box17503_13_gram2236_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2236_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2236_left

def box17503_13_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2236_left 0 0 8 10 (-26946558760065) false).map Grid.toRows)
def box17503_13_gram2237_left : Option (Grid 11) := box17503_13_gram2237_leftRows.map Grid.ofRows
theorem box17503_13_gram2237_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2236_left 0 0 8 10 (-26946558760065) false = box17503_13_gram2237_left := by decide +kernel

def box17503_13_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2236_left 0 0 8 10 (-26946558760065) true).map Grid.toRows)
def box17503_13_gram2237_right : Option (Grid 11) := box17503_13_gram2237_rightRows.map Grid.ofRows
theorem box17503_13_gram2237_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2236_left 0 0 8 10 (-26946558760065) true = box17503_13_gram2237_right := by decide +kernel

theorem box17503_13_gram2238_run : box17503_13_gram2237_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2237_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2237_left

def box17503_13_gram2238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2237_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram2238_left : Option (Grid 11) := box17503_13_gram2238_leftRows.map Grid.ofRows
theorem box17503_13_gram2238_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2237_left 0 0 1 8 (176191523173517) false = box17503_13_gram2238_left := by decide +kernel

def box17503_13_gram2238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2237_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram2238_right : Option (Grid 11) := box17503_13_gram2238_rightRows.map Grid.ofRows
theorem box17503_13_gram2238_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2237_left 0 0 1 8 (176191523173517) true = box17503_13_gram2238_right := by decide +kernel

def box17503_13_gram2275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2237_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
def box17503_13_gram2275_run0 : Option (Grid 11) := box17503_13_gram2275_run0Rows.map Grid.ofRows
theorem box17503_13_gram2275_run0_eq : (box17503_13_gram2237_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_13_gram2275_run0 := by decide +kernel

theorem box17503_13_gram2275_run : box17503_13_gram2237_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_13_gram2275_run0 :=
  box17503_13_gram2275_run0_eq

def box17503_13_gram2275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2275_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
def box17503_13_gram2275_left : Option (Grid 11) := box17503_13_gram2275_leftRows.map Grid.ofRows
theorem box17503_13_gram2275_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2275_run0 0 0 1 8 (176191523173517) false = box17503_13_gram2275_left := by decide +kernel

def box17503_13_gram2275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2275_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
def box17503_13_gram2275_right : Option (Grid 11) := box17503_13_gram2275_rightRows.map Grid.ofRows
theorem box17503_13_gram2275_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2275_run0 0 0 1 8 (176191523173517) true = box17503_13_gram2275_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
