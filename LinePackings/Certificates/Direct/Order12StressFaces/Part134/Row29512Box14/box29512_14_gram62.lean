module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_14_gram62_run : box29512_14_gram61_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram61_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram61_left

private def box29512_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram61_left 0 0 4 8 (-96485009565134) false).map Grid.toRows)
private def box29512_14_gram62_left : Option (Grid 12) := box29512_14_gram62_leftRows.map Grid.ofRows
private theorem box29512_14_gram62_left_eq : splitChild? row29512Orientation.signs box29512_14_gram61_left 0 0 4 8 (-96485009565134) false = box29512_14_gram62_left := by decide +kernel

private def box29512_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram61_left 0 0 4 8 (-96485009565134) true).map Grid.toRows)
private def box29512_14_gram62_right : Option (Grid 12) := box29512_14_gram62_rightRows.map Grid.ofRows
private theorem box29512_14_gram62_right_eq : splitChild? row29512Orientation.signs box29512_14_gram61_left 0 0 4 8 (-96485009565134) true = box29512_14_gram62_right := by decide +kernel

private def box29512_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram62_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_14_gram63_run0 : Option (Grid 12) := box29512_14_gram63_run0Rows.map Grid.ofRows
private theorem box29512_14_gram63_run0_eq : (box29512_14_gram62_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_14_gram63_run0 := by decide +kernel

private theorem box29512_14_gram63_run : box29512_14_gram62_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_14_gram63_run0 :=
  box29512_14_gram63_run0_eq

private def box29512_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram63_run0 0 0 0 8 (143099958150569) false).map Grid.toRows)
private def box29512_14_gram63_left : Option (Grid 12) := box29512_14_gram63_leftRows.map Grid.ofRows
private theorem box29512_14_gram63_left_eq : splitChild? row29512Orientation.signs box29512_14_gram63_run0 0 0 0 8 (143099958150569) false = box29512_14_gram63_left := by decide +kernel

private def box29512_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram63_run0 0 0 0 8 (143099958150569) true).map Grid.toRows)
private def box29512_14_gram63_right : Option (Grid 12) := box29512_14_gram63_rightRows.map Grid.ofRows
private theorem box29512_14_gram63_right_eq : splitChild? row29512Orientation.signs box29512_14_gram63_run0 0 0 0 8 (143099958150569) true = box29512_14_gram63_right := by decide +kernel

private def box29512_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram63_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280))).map Grid.toRows)
private def box29512_14_gram64_run0 : Option (Grid 12) := box29512_14_gram64_run0Rows.map Grid.ofRows
private theorem box29512_14_gram64_run0_eq : (box29512_14_gram63_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280)) = box29512_14_gram64_run0 := by decide +kernel

private theorem box29512_14_gram64_run : box29512_14_gram63_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280) = box29512_14_gram64_run0 :=
  box29512_14_gram64_run0_eq

def box29512_14_gram64 : Tree 12 := .close 6 0x40a8a087a784874087424280
private theorem box29512_14_gram64_checked : box29512_14_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram64_run (by decide +kernel)

private def box29512_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram63_right.bind (run row29512Orientation.signs 3 0x879181408130))).map Grid.toRows)
private def box29512_14_gram65_run0 : Option (Grid 12) := box29512_14_gram65_run0Rows.map Grid.ofRows
private theorem box29512_14_gram65_run0_eq : (box29512_14_gram63_right.bind (run row29512Orientation.signs 3 0x879181408130)) = box29512_14_gram65_run0 := by decide +kernel

private theorem box29512_14_gram65_run : box29512_14_gram63_right.bind (run row29512Orientation.signs 3 0x879181408130) = box29512_14_gram65_run0 :=
  box29512_14_gram65_run0_eq

private def box29512_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram65_run0 0 0 4 8 (-107769450782871) false).map Grid.toRows)
private def box29512_14_gram65_left : Option (Grid 12) := box29512_14_gram65_leftRows.map Grid.ofRows
private theorem box29512_14_gram65_left_eq : splitChild? row29512Orientation.signs box29512_14_gram65_run0 0 0 4 8 (-107769450782871) false = box29512_14_gram65_left := by decide +kernel

private def box29512_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram65_run0 0 0 4 8 (-107769450782871) true).map Grid.toRows)
private def box29512_14_gram65_right : Option (Grid 12) := box29512_14_gram65_rightRows.map Grid.ofRows
private theorem box29512_14_gram65_right_eq : splitChild? row29512Orientation.signs box29512_14_gram65_run0 0 0 4 8 (-107769450782871) true = box29512_14_gram65_right := by decide +kernel

private def box29512_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram65_left.bind (run row29512Orientation.signs 32 0x618761a585a354a350a3a6515341504154a3647254a153a1768187214280a3408340a140618761a5a68581a480a4a184a0848532a041a187a78476803280874083408140))).map Grid.toRows)
private def box29512_14_gram66_run0 : Option (Grid 12) := box29512_14_gram66_run0Rows.map Grid.ofRows
private theorem box29512_14_gram66_run0_eq : (box29512_14_gram65_left.bind (run row29512Orientation.signs 32 0x618761a585a354a350a3a6515341504154a3647254a153a1768187214280a3408340a140618761a5a68581a480a4a184a0848532a041a187a78476803280874083408140)) = box29512_14_gram66_run0 := by decide +kernel

private def box29512_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram66_run0.bind (run row29512Orientation.signs 2 0x618761a5))).map Grid.toRows)
private def box29512_14_gram66_run32 : Option (Grid 12) := box29512_14_gram66_run32Rows.map Grid.ofRows
private theorem box29512_14_gram66_run32_eq : (box29512_14_gram66_run0.bind (run row29512Orientation.signs 2 0x618761a5)) = box29512_14_gram66_run32 := by decide +kernel

private theorem box29512_14_gram66_run : box29512_14_gram65_left.bind (run row29512Orientation.signs 34 0x618761a585a354a350a3a6515341504154a3647254a153a1768187214280a3408340a140618761a5a68581a480a4a184a0848532a041a187a78476803280874083408140) = box29512_14_gram66_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x618761a585a354a350a3a6515341504154a3647254a153a1768187214280a3408340a140618761a5a68581a480a4a184a0848532a041a187a78476803280874083408140 box29512_14_gram66_run0_eq (box29512_14_gram66_run32_eq)

private def box29512_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram66_run32 0 0 0 8 (157295618678135) false).map Grid.toRows)
private def box29512_14_gram66_left : Option (Grid 12) := box29512_14_gram66_leftRows.map Grid.ofRows
private theorem box29512_14_gram66_left_eq : splitChild? row29512Orientation.signs box29512_14_gram66_run32 0 0 0 8 (157295618678135) false = box29512_14_gram66_left := by decide +kernel

private def box29512_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram66_run32 0 0 0 8 (157295618678135) true).map Grid.toRows)
private def box29512_14_gram66_right : Option (Grid 12) := box29512_14_gram66_rightRows.map Grid.ofRows
private theorem box29512_14_gram66_right_eq : splitChild? row29512Orientation.signs box29512_14_gram66_run32 0 0 0 8 (157295618678135) true = box29512_14_gram66_right := by decide +kernel

private def box29512_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram66_left.bind (run row29512Orientation.signs 16 0xa065a684a0846084865485a36472864264815481a65184a083a0428083408140))).map Grid.toRows)
private def box29512_14_gram67_run0 : Option (Grid 12) := box29512_14_gram67_run0Rows.map Grid.ofRows
private theorem box29512_14_gram67_run0_eq : (box29512_14_gram66_left.bind (run row29512Orientation.signs 16 0xa065a684a0846084865485a36472864264815481a65184a083a0428083408140)) = box29512_14_gram67_run0 := by decide +kernel

private theorem box29512_14_gram67_run : box29512_14_gram66_left.bind (run row29512Orientation.signs 16 0xa065a684a0846084865485a36472864264815481a65184a083a0428083408140) = box29512_14_gram67_run0 :=
  box29512_14_gram67_run0_eq

def box29512_14_gram67 : Tree 12 := .close 16 0xa065a684a0846084865485a36472864264815481a65184a083a0428083408140
private theorem box29512_14_gram67_checked : box29512_14_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram67_run (by decide +kernel)

private def box29512_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram66_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_14_gram68_run0 : Option (Grid 12) := box29512_14_gram68_run0Rows.map Grid.ofRows
private theorem box29512_14_gram68_run0_eq : (box29512_14_gram66_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_14_gram68_run0 := by decide +kernel

private theorem box29512_14_gram68_run : box29512_14_gram66_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_14_gram68_run0 :=
  box29512_14_gram68_run0_eq

def box29512_14_gram68 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_14_gram68_checked : box29512_14_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram68_run (by decide +kernel)

def box29512_14_gram66 : Tree 12 := .split 34 0x618761a585a354a350a3a6515341504154a3647254a153a1768187214280a3408340a140618761a5a68581a480a4a184a0848532a041a187a78476803280874083408140 0 8 (157295618678135) box29512_14_gram67 box29512_14_gram68
private theorem box29512_14_gram66_checked : box29512_14_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram66_run box29512_14_gram66_left_eq box29512_14_gram66_right_eq box29512_14_gram67_checked box29512_14_gram68_checked

private def box29512_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram65_right.bind (run row29512Orientation.signs 28 0x8671876161a5a651618761a571847681a651a1408140618761a581a4a130a68580a47184a0847682a0828740a28487318721428083408140))).map Grid.toRows)
private def box29512_14_gram69_run0 : Option (Grid 12) := box29512_14_gram69_run0Rows.map Grid.ofRows
private theorem box29512_14_gram69_run0_eq : (box29512_14_gram65_right.bind (run row29512Orientation.signs 28 0x8671876161a5a651618761a571847681a651a1408140618761a581a4a130a68580a47184a0847682a0828740a28487318721428083408140)) = box29512_14_gram69_run0 := by decide +kernel

private theorem box29512_14_gram69_run : box29512_14_gram65_right.bind (run row29512Orientation.signs 28 0x8671876161a5a651618761a571847681a651a1408140618761a581a4a130a68580a47184a0847682a0828740a28487318721428083408140) = box29512_14_gram69_run0 :=
  box29512_14_gram69_run0_eq

def box29512_14_gram69 : Tree 12 := .close 28 0x8671876161a5a651618761a571847681a651a1408140618761a581a4a130a68580a47184a0847682a0828740a28487318721428083408140
private theorem box29512_14_gram69_checked : box29512_14_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram69_run (by decide +kernel)

def box29512_14_gram65 : Tree 12 := .split 3 0x879181408130 4 8 (-107769450782871) box29512_14_gram66 box29512_14_gram69
private theorem box29512_14_gram65_checked : box29512_14_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram65_run box29512_14_gram65_left_eq box29512_14_gram65_right_eq box29512_14_gram66_checked box29512_14_gram69_checked

def box29512_14_gram63 : Tree 12 := .split 1 0x8340 0 8 (143099958150569) box29512_14_gram64 box29512_14_gram65
private theorem box29512_14_gram63_checked : box29512_14_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram63_run box29512_14_gram63_left_eq box29512_14_gram63_right_eq box29512_14_gram64_checked box29512_14_gram65_checked

private theorem box29512_14_gram70_run : box29512_14_gram62_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram62_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram62_right

private def box29512_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram62_right 0 0 0 8 (143099958150569) false).map Grid.toRows)
private def box29512_14_gram70_left : Option (Grid 12) := box29512_14_gram70_leftRows.map Grid.ofRows
private theorem box29512_14_gram70_left_eq : splitChild? row29512Orientation.signs box29512_14_gram62_right 0 0 0 8 (143099958150569) false = box29512_14_gram70_left := by decide +kernel

private def box29512_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram62_right 0 0 0 8 (143099958150569) true).map Grid.toRows)
private def box29512_14_gram70_right : Option (Grid 12) := box29512_14_gram70_rightRows.map Grid.ofRows
private theorem box29512_14_gram70_right_eq : splitChild? row29512Orientation.signs box29512_14_gram62_right 0 0 0 8 (143099958150569) true = box29512_14_gram70_right := by decide +kernel

private def box29512_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram70_left.bind (run row29512Orientation.signs 12 0xa780a7408720a087a7847082807287408731834081408130))).map Grid.toRows)
private def box29512_14_gram71_run0 : Option (Grid 12) := box29512_14_gram71_run0Rows.map Grid.ofRows
private theorem box29512_14_gram71_run0_eq : (box29512_14_gram70_left.bind (run row29512Orientation.signs 12 0xa780a7408720a087a7847082807287408731834081408130)) = box29512_14_gram71_run0 := by decide +kernel

private theorem box29512_14_gram71_run : box29512_14_gram70_left.bind (run row29512Orientation.signs 12 0xa780a7408720a087a7847082807287408731834081408130) = box29512_14_gram71_run0 :=
  box29512_14_gram71_run0_eq

def box29512_14_gram71 : Tree 12 := .close 12 0xa780a7408720a087a7847082807287408731834081408130
private theorem box29512_14_gram71_checked : box29512_14_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram71_run (by decide +kernel)

private def box29512_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram70_right.bind (run row29512Orientation.signs 32 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a041618761a5a1657681a651618761a571847681a6518740a140618761a5a68587a481a47681a041a740a140a130a084a0828742a284a253872142803280834081408130))).map Grid.toRows)
private def box29512_14_gram72_run0 : Option (Grid 12) := box29512_14_gram72_run0Rows.map Grid.ofRows
private theorem box29512_14_gram72_run0_eq : (box29512_14_gram70_right.bind (run row29512Orientation.signs 32 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a041618761a5a1657681a651618761a571847681a6518740a140618761a5a68587a481a47681a041a740a140a130a084a0828742a284a253872142803280834081408130)) = box29512_14_gram72_run0 := by decide +kernel

private def box29512_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram72_run0.bind (run row29512Orientation.signs 32 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a0416187))).map Grid.toRows)
private def box29512_14_gram72_run32 : Option (Grid 12) := box29512_14_gram72_run32Rows.map Grid.ofRows
private theorem box29512_14_gram72_run32_eq : (box29512_14_gram72_run0.bind (run row29512Orientation.signs 32 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a0416187)) = box29512_14_gram72_run32 := by decide +kernel

private def box29512_14_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram72_run32.bind (run row29512Orientation.signs 10 0x618761a581a480a471847681a65187a084a0a140))).map Grid.toRows)
private def box29512_14_gram72_run64 : Option (Grid 12) := box29512_14_gram72_run64Rows.map Grid.ofRows
private theorem box29512_14_gram72_run64_eq : (box29512_14_gram72_run32.bind (run row29512Orientation.signs 10 0x618761a581a480a471847681a65187a084a0a140)) = box29512_14_gram72_run64 := by decide +kernel

private theorem box29512_14_gram72_run : box29512_14_gram70_right.bind (run row29512Orientation.signs 74 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a041618761a5a1657681a651618761a571847681a6518740a140618761a5a68587a481a47681a041a740a140a130a084a0828742a284a253872142803280834081408130) = box29512_14_gram72_run64 :=
  run_from_eq row29512Orientation.signs 32 42 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a041618761a5a1657681a651618761a571847681a6518740a140618761a5a68587a481a47681a041a740a140a130a084a0828742a284a253872142803280834081408130 box29512_14_gram72_run0_eq (run_from_eq row29512Orientation.signs 32 10 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a0416187 box29512_14_gram72_run32_eq (box29512_14_gram72_run64_eq))

private def box29512_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram72_run64 0 0 4 8 (-83313698625496) false).map Grid.toRows)
private def box29512_14_gram72_left : Option (Grid 12) := box29512_14_gram72_leftRows.map Grid.ofRows
private theorem box29512_14_gram72_left_eq : splitChild? row29512Orientation.signs box29512_14_gram72_run64 0 0 4 8 (-83313698625496) false = box29512_14_gram72_left := by decide +kernel

private def box29512_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram72_run64 0 0 4 8 (-83313698625496) true).map Grid.toRows)
private def box29512_14_gram72_right : Option (Grid 12) := box29512_14_gram72_rightRows.map Grid.ofRows
private theorem box29512_14_gram72_right_eq : splitChild? row29512Orientation.signs box29512_14_gram72_run64 0 0 4 8 (-83313698625496) true = box29512_14_gram72_right := by decide +kernel

private def box29512_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram72_left.bind (run row29512Orientation.signs 4 0x8062867187218140))).map Grid.toRows)
private def box29512_14_gram73_run0 : Option (Grid 12) := box29512_14_gram73_run0Rows.map Grid.ofRows
private theorem box29512_14_gram73_run0_eq : (box29512_14_gram72_left.bind (run row29512Orientation.signs 4 0x8062867187218140)) = box29512_14_gram73_run0 := by decide +kernel

private theorem box29512_14_gram73_run : box29512_14_gram72_left.bind (run row29512Orientation.signs 4 0x8062867187218140) = box29512_14_gram73_run0 :=
  box29512_14_gram73_run0_eq

def box29512_14_gram73 : Tree 12 := .close 4 0x8062867187218140
private theorem box29512_14_gram73_checked : box29512_14_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram73_run (by decide +kernel)

private def box29512_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram72_right.bind (run row29512Orientation.signs 5 0x80628671872187408140))).map Grid.toRows)
private def box29512_14_gram74_run0 : Option (Grid 12) := box29512_14_gram74_run0Rows.map Grid.ofRows
private theorem box29512_14_gram74_run0_eq : (box29512_14_gram72_right.bind (run row29512Orientation.signs 5 0x80628671872187408140)) = box29512_14_gram74_run0 := by decide +kernel

private theorem box29512_14_gram74_run : box29512_14_gram72_right.bind (run row29512Orientation.signs 5 0x80628671872187408140) = box29512_14_gram74_run0 :=
  box29512_14_gram74_run0_eq

def box29512_14_gram74 : Tree 12 := .close 5 0x80628671872187408140
private theorem box29512_14_gram74_checked : box29512_14_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram74_run (by decide +kernel)

def box29512_14_gram72 : Tree 12 := .split 74 0x618761a581a480a471847681a65187a084a0a140a041618761a5a16581a460846187a16581a47681a651a1406487618761a5a16581a47681a651a041618761a5a16581a4a1406187a16581a47681a651a041618761a5a1657681a651618761a571847681a6518740a140618761a5a68587a481a47681a041a740a140a130a084a0828742a284a253872142803280834081408130 4 8 (-83313698625496) box29512_14_gram73 box29512_14_gram74
private theorem box29512_14_gram72_checked : box29512_14_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram72_run box29512_14_gram72_left_eq box29512_14_gram72_right_eq box29512_14_gram73_checked box29512_14_gram74_checked

def box29512_14_gram70 : Tree 12 := .split 0 0x0 0 8 (143099958150569) box29512_14_gram71 box29512_14_gram72
private theorem box29512_14_gram70_checked : box29512_14_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram70_run box29512_14_gram70_left_eq box29512_14_gram70_right_eq box29512_14_gram71_checked box29512_14_gram72_checked

def box29512_14_gram62 : Tree 12 := .split 0 0x0 4 8 (-96485009565134) box29512_14_gram63 box29512_14_gram70
theorem box29512_14_gram62_checked : box29512_14_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram62_run box29512_14_gram62_left_eq box29512_14_gram62_right_eq box29512_14_gram63_checked box29512_14_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
