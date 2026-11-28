module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2045_left.bind (run row27686Orientation.signs 10 0x2130321021303210713021303210217332717531))).map Grid.toRows)
private def box27686_29_gram2046_run0 : Option (Grid 12) := box27686_29_gram2046_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2046_run0_eq : (box27686_29_gram2045_left.bind (run row27686Orientation.signs 10 0x2130321021303210713021303210217332717531)) = box27686_29_gram2046_run0 := by decide +kernel

private theorem box27686_29_gram2046_run : box27686_29_gram2045_left.bind (run row27686Orientation.signs 10 0x2130321021303210713021303210217332717531) = box27686_29_gram2046_run0 :=
  box27686_29_gram2046_run0_eq

private def box27686_29_gram2046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2046_run0 0 0 1 10 (164328847472839) false).map Grid.toRows)
private def box27686_29_gram2046_left : Option (Grid 12) := box27686_29_gram2046_leftRows.map Grid.ofRows
private theorem box27686_29_gram2046_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2046_run0 0 0 1 10 (164328847472839) false = box27686_29_gram2046_left := by decide +kernel

private def box27686_29_gram2046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2046_run0 0 0 1 10 (164328847472839) true).map Grid.toRows)
private def box27686_29_gram2046_right : Option (Grid 12) := box27686_29_gram2046_rightRows.map Grid.ofRows
private theorem box27686_29_gram2046_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2046_run0 0 0 1 10 (164328847472839) true = box27686_29_gram2046_right := by decide +kernel

private theorem box27686_29_gram2047_run : box27686_29_gram2046_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2046_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2046_left

private def box27686_29_gram2047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2046_left 0 0 3 7 (60613507040107) false).map Grid.toRows)
private def box27686_29_gram2047_left : Option (Grid 12) := box27686_29_gram2047_leftRows.map Grid.ofRows
private theorem box27686_29_gram2047_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2046_left 0 0 3 7 (60613507040107) false = box27686_29_gram2047_left := by decide +kernel

private def box27686_29_gram2047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2046_left 0 0 3 7 (60613507040107) true).map Grid.toRows)
private def box27686_29_gram2047_right : Option (Grid 12) := box27686_29_gram2047_rightRows.map Grid.ofRows
private theorem box27686_29_gram2047_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2046_left 0 0 3 7 (60613507040107) true = box27686_29_gram2047_right := by decide +kernel

private def box27686_29_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2047_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_29_gram2048_run0 : Option (Grid 12) := box27686_29_gram2048_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2048_run0_eq : (box27686_29_gram2047_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_29_gram2048_run0 := by decide +kernel

private theorem box27686_29_gram2048_run : box27686_29_gram2047_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_29_gram2048_run0 :=
  box27686_29_gram2048_run0_eq

private def box27686_29_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2048_run0 0 0 1 7 (-146591000922511) false).map Grid.toRows)
private def box27686_29_gram2048_left : Option (Grid 12) := box27686_29_gram2048_leftRows.map Grid.ofRows
private theorem box27686_29_gram2048_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2048_run0 0 0 1 7 (-146591000922511) false = box27686_29_gram2048_left := by decide +kernel

private def box27686_29_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2048_run0 0 0 1 7 (-146591000922511) true).map Grid.toRows)
private def box27686_29_gram2048_right : Option (Grid 12) := box27686_29_gram2048_rightRows.map Grid.ofRows
private theorem box27686_29_gram2048_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2048_run0 0 0 1 7 (-146591000922511) true = box27686_29_gram2048_right := by decide +kernel

private def box27686_29_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2048_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram2049_run0 : Option (Grid 12) := box27686_29_gram2049_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2049_run0_eq : (box27686_29_gram2048_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram2049_run0 := by decide +kernel

private theorem box27686_29_gram2049_run : box27686_29_gram2048_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram2049_run0 :=
  box27686_29_gram2049_run0_eq

def box27686_29_gram2049 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram2049_checked : box27686_29_gram2049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2048_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2049_run (by decide +kernel)

private def box27686_29_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2048_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031))).map Grid.toRows)
private def box27686_29_gram2050_run0 : Option (Grid 12) := box27686_29_gram2050_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2050_run0_eq : (box27686_29_gram2048_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031)) = box27686_29_gram2050_run0 := by decide +kernel

private theorem box27686_29_gram2050_run : box27686_29_gram2048_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031) = box27686_29_gram2050_run0 :=
  box27686_29_gram2050_run0_eq

private def box27686_29_gram2050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2050_run0 0 0 1 10 (141828560338006) false).map Grid.toRows)
private def box27686_29_gram2050_left : Option (Grid 12) := box27686_29_gram2050_leftRows.map Grid.ofRows
private theorem box27686_29_gram2050_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2050_run0 0 0 1 10 (141828560338006) false = box27686_29_gram2050_left := by decide +kernel

private def box27686_29_gram2050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2050_run0 0 0 1 10 (141828560338006) true).map Grid.toRows)
private def box27686_29_gram2050_right : Option (Grid 12) := box27686_29_gram2050_rightRows.map Grid.ofRows
private theorem box27686_29_gram2050_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2050_run0 0 0 1 10 (141828560338006) true = box27686_29_gram2050_right := by decide +kernel

private def box27686_29_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2050_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471))).map Grid.toRows)
private def box27686_29_gram2051_run0 : Option (Grid 12) := box27686_29_gram2051_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2051_run0_eq : (box27686_29_gram2050_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471)) = box27686_29_gram2051_run0 := by decide +kernel

private theorem box27686_29_gram2051_run : box27686_29_gram2050_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471) = box27686_29_gram2051_run0 :=
  box27686_29_gram2051_run0_eq

private def box27686_29_gram2051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2051_run0 0 0 3 7 (40997537540558) false).map Grid.toRows)
private def box27686_29_gram2051_left : Option (Grid 12) := box27686_29_gram2051_leftRows.map Grid.ofRows
private theorem box27686_29_gram2051_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2051_run0 0 0 3 7 (40997537540558) false = box27686_29_gram2051_left := by decide +kernel

private def box27686_29_gram2051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2051_run0 0 0 3 7 (40997537540558) true).map Grid.toRows)
private def box27686_29_gram2051_right : Option (Grid 12) := box27686_29_gram2051_rightRows.map Grid.ofRows
private theorem box27686_29_gram2051_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2051_run0 0 0 3 7 (40997537540558) true = box27686_29_gram2051_right := by decide +kernel

private def box27686_29_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2051_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_29_gram2052_run0 : Option (Grid 12) := box27686_29_gram2052_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2052_run0_eq : (box27686_29_gram2051_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_29_gram2052_run0 := by decide +kernel

private theorem box27686_29_gram2052_run : box27686_29_gram2051_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_29_gram2052_run0 :=
  box27686_29_gram2052_run0_eq

private def box27686_29_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2052_run0 0 0 1 7 (-132082048295854) false).map Grid.toRows)
private def box27686_29_gram2052_left : Option (Grid 12) := box27686_29_gram2052_leftRows.map Grid.ofRows
private theorem box27686_29_gram2052_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2052_run0 0 0 1 7 (-132082048295854) false = box27686_29_gram2052_left := by decide +kernel

private def box27686_29_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2052_run0 0 0 1 7 (-132082048295854) true).map Grid.toRows)
private def box27686_29_gram2052_right : Option (Grid 12) := box27686_29_gram2052_rightRows.map Grid.ofRows
private theorem box27686_29_gram2052_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2052_run0 0 0 1 7 (-132082048295854) true = box27686_29_gram2052_right := by decide +kernel

private def box27686_29_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2052_left.bind (run row27686Orientation.signs 29 0x40a9a9839073a34198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_29_gram2053_run0 : Option (Grid 12) := box27686_29_gram2053_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2053_run0_eq : (box27686_29_gram2052_left.bind (run row27686Orientation.signs 29 0x40a9a9839073a34198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031)) = box27686_29_gram2053_run0 := by decide +kernel

private theorem box27686_29_gram2053_run : box27686_29_gram2052_left.bind (run row27686Orientation.signs 29 0x40a9a9839073a34198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031) = box27686_29_gram2053_run0 :=
  box27686_29_gram2053_run0_eq

def box27686_29_gram2053 : Tree 12 := .close 29 0x40a9a9839073a34198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031
private theorem box27686_29_gram2053_checked : box27686_29_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2052_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2053_run (by decide +kernel)

private def box27686_29_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2052_right.bind (run row27686Orientation.signs 20 0x84a787938493984084a787938493974098a39073a940974087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_29_gram2054_run0 : Option (Grid 12) := box27686_29_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2054_run0_eq : (box27686_29_gram2052_right.bind (run row27686Orientation.signs 20 0x84a787938493984084a787938493974098a39073a940974087a380a3a073a3414031a47143717031)) = box27686_29_gram2054_run0 := by decide +kernel

private theorem box27686_29_gram2054_run : box27686_29_gram2052_right.bind (run row27686Orientation.signs 20 0x84a787938493984084a787938493974098a39073a940974087a380a3a073a3414031a47143717031) = box27686_29_gram2054_run0 :=
  box27686_29_gram2054_run0_eq

private def box27686_29_gram2054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2054_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2054_left : Option (Grid 12) := box27686_29_gram2054_leftRows.map Grid.ofRows
private theorem box27686_29_gram2054_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2054_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2054_left := by decide +kernel

private def box27686_29_gram2054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2054_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2054_right : Option (Grid 12) := box27686_29_gram2054_rightRows.map Grid.ofRows
private theorem box27686_29_gram2054_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2054_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2054_right := by decide +kernel

private def box27686_29_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2054_left.bind (run row27686Orientation.signs 6 0xa094a983a471a051a3419840))).map Grid.toRows)
private def box27686_29_gram2055_run0 : Option (Grid 12) := box27686_29_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2055_run0_eq : (box27686_29_gram2054_left.bind (run row27686Orientation.signs 6 0xa094a983a471a051a3419840)) = box27686_29_gram2055_run0 := by decide +kernel

private theorem box27686_29_gram2055_run : box27686_29_gram2054_left.bind (run row27686Orientation.signs 6 0xa094a983a471a051a3419840) = box27686_29_gram2055_run0 :=
  box27686_29_gram2055_run0_eq

def box27686_29_gram2055 : Tree 12 := .close 6 0xa094a983a471a051a3419840
private theorem box27686_29_gram2055_checked : box27686_29_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2054_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2055_run (by decide +kernel)

private def box27686_29_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2054_right.bind (run row27686Orientation.signs 16 0xa09490a3a983a341a490a983a073a341984084a787a38793a471a051a3419840))).map Grid.toRows)
private def box27686_29_gram2056_run0 : Option (Grid 12) := box27686_29_gram2056_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2056_run0_eq : (box27686_29_gram2054_right.bind (run row27686Orientation.signs 16 0xa09490a3a983a341a490a983a073a341984084a787a38793a471a051a3419840)) = box27686_29_gram2056_run0 := by decide +kernel

private theorem box27686_29_gram2056_run : box27686_29_gram2054_right.bind (run row27686Orientation.signs 16 0xa09490a3a983a341a490a983a073a341984084a787a38793a471a051a3419840) = box27686_29_gram2056_run0 :=
  box27686_29_gram2056_run0_eq

def box27686_29_gram2056 : Tree 12 := .close 16 0xa09490a3a983a341a490a983a073a341984084a787a38793a471a051a3419840
private theorem box27686_29_gram2056_checked : box27686_29_gram2056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2054_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2056_run (by decide +kernel)

def box27686_29_gram2054 : Tree 12 := .split 20 0x84a787938493984084a787938493974098a39073a940974087a380a3a073a3414031a47143717031 1 10 (130578416770589) box27686_29_gram2055 box27686_29_gram2056
private theorem box27686_29_gram2054_checked : box27686_29_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2052_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2054_run box27686_29_gram2054_left_eq box27686_29_gram2054_right_eq box27686_29_gram2055_checked box27686_29_gram2056_checked

def box27686_29_gram2052 : Tree 12 := .split 1 0x87a3 1 7 (-132082048295854) box27686_29_gram2053 box27686_29_gram2054
private theorem box27686_29_gram2052_checked : box27686_29_gram2052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2051_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2052_run box27686_29_gram2052_left_eq box27686_29_gram2052_right_eq box27686_29_gram2053_checked box27686_29_gram2054_checked

private def box27686_29_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2051_right.bind (run row27686Orientation.signs 32 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210a37575a3713252a1a4715471a341532121303210a375a273713252a14351a341532121303210a2732130321021303210a3755273217354715371437132717531))).map Grid.toRows)
private def box27686_29_gram2057_run0 : Option (Grid 12) := box27686_29_gram2057_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2057_run0_eq : (box27686_29_gram2051_right.bind (run row27686Orientation.signs 32 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210a37575a3713252a1a4715471a341532121303210a375a273713252a14351a341532121303210a2732130321021303210a3755273217354715371437132717531)) = box27686_29_gram2057_run0 := by decide +kernel

private def box27686_29_gram2057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2057_run0.bind (run row27686Orientation.signs 32 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210))).map Grid.toRows)
private def box27686_29_gram2057_run32 : Option (Grid 12) := box27686_29_gram2057_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2057_run32_eq : (box27686_29_gram2057_run0.bind (run row27686Orientation.signs 32 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210)) = box27686_29_gram2057_run32 := by decide +kernel

private def box27686_29_gram2057_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2057_run32.bind (run row27686Orientation.signs 10 0x75a3547143714351a341a37575a354714351a341))).map Grid.toRows)
private def box27686_29_gram2057_run64 : Option (Grid 12) := box27686_29_gram2057_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2057_run64_eq : (box27686_29_gram2057_run32.bind (run row27686Orientation.signs 10 0x75a3547143714351a341a37575a354714351a341)) = box27686_29_gram2057_run64 := by decide +kernel

private theorem box27686_29_gram2057_run : box27686_29_gram2051_right.bind (run row27686Orientation.signs 74 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210a37575a3713252a1a4715471a341532121303210a375a273713252a14351a341532121303210a2732130321021303210a3755273217354715371437132717531) = box27686_29_gram2057_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210a37575a3713252a1a4715471a341532121303210a375a273713252a14351a341532121303210a2732130321021303210a3755273217354715371437132717531 box27686_29_gram2057_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210 box27686_29_gram2057_run32_eq (box27686_29_gram2057_run64_eq))

private def box27686_29_gram2057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2057_run64 0 0 1 7 (-131428998189635) false).map Grid.toRows)
private def box27686_29_gram2057_left : Option (Grid 12) := box27686_29_gram2057_leftRows.map Grid.ofRows
private theorem box27686_29_gram2057_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2057_run64 0 0 1 7 (-131428998189635) false = box27686_29_gram2057_left := by decide +kernel

private def box27686_29_gram2057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2057_run64 0 0 1 7 (-131428998189635) true).map Grid.toRows)
private def box27686_29_gram2057_right : Option (Grid 12) := box27686_29_gram2057_rightRows.map Grid.ofRows
private theorem box27686_29_gram2057_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2057_run64 0 0 1 7 (-131428998189635) true = box27686_29_gram2057_right := by decide +kernel

private def box27686_29_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2057_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_29_gram2058_run0 : Option (Grid 12) := box27686_29_gram2058_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2058_run0_eq : (box27686_29_gram2057_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_29_gram2058_run0 := by decide +kernel

private theorem box27686_29_gram2058_run : box27686_29_gram2057_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_29_gram2058_run0 :=
  box27686_29_gram2058_run0_eq

def box27686_29_gram2058 : Tree 12 := .close 2 0xa7517531
private theorem box27686_29_gram2058_checked : box27686_29_gram2058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2057_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2058_run (by decide +kernel)

private def box27686_29_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2057_right.bind (run row27686Orientation.signs 32 0x90a890a4a094a493a983907380734351a34140319870a9409740a37587a380a3a073907354715371a45143517051a341543140319740a37575a1a471547153714371435170314031))).map Grid.toRows)
private def box27686_29_gram2059_run0 : Option (Grid 12) := box27686_29_gram2059_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2059_run0_eq : (box27686_29_gram2057_right.bind (run row27686Orientation.signs 32 0x90a890a4a094a493a983907380734351a34140319870a9409740a37587a380a3a073907354715371a45143517051a341543140319740a37575a1a471547153714371435170314031)) = box27686_29_gram2059_run0 := by decide +kernel

private def box27686_29_gram2059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2059_run0.bind (run row27686Orientation.signs 4 0x90a890a4a094a493))).map Grid.toRows)
private def box27686_29_gram2059_run32 : Option (Grid 12) := box27686_29_gram2059_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2059_run32_eq : (box27686_29_gram2059_run0.bind (run row27686Orientation.signs 4 0x90a890a4a094a493)) = box27686_29_gram2059_run32 := by decide +kernel

private theorem box27686_29_gram2059_run : box27686_29_gram2057_right.bind (run row27686Orientation.signs 36 0x90a890a4a094a493a983907380734351a34140319870a9409740a37587a380a3a073907354715371a45143517051a341543140319740a37575a1a471547153714371435170314031) = box27686_29_gram2059_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x90a890a4a094a493a983907380734351a34140319870a9409740a37587a380a3a073907354715371a45143517051a341543140319740a37575a1a471547153714371435170314031 box27686_29_gram2059_run0_eq (box27686_29_gram2059_run32_eq)

def box27686_29_gram2059 : Tree 12 := .close 36 0x90a890a4a094a493a983907380734351a34140319870a9409740a37587a380a3a073907354715371a45143517051a341543140319740a37575a1a471547153714371435170314031
private theorem box27686_29_gram2059_checked : box27686_29_gram2059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2057_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2059_run (by decide +kernel)

def box27686_29_gram2057 : Tree 12 := .split 74 0x75a3547143714351a341a37575a354714351a3415321a37575a352a1a47154714351a3415321a37575a3a2737132703252a1a47154714351a34121303210a37575a3a2737132a47154714351a341532121303210a37575a3713252a1a4715471a341532121303210a375a273713252a14351a341532121303210a2732130321021303210a3755273217354715371437132717531 1 7 (-131428998189635) box27686_29_gram2058 box27686_29_gram2059
private theorem box27686_29_gram2057_checked : box27686_29_gram2057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2051_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2057_run box27686_29_gram2057_left_eq box27686_29_gram2057_right_eq box27686_29_gram2058_checked box27686_29_gram2059_checked

def box27686_29_gram2051 : Tree 12 := .split 8 0x40314351a051a341507375a154a1a471 3 7 (40997537540558) box27686_29_gram2052 box27686_29_gram2057
private theorem box27686_29_gram2051_checked : box27686_29_gram2051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2050_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2051_run box27686_29_gram2051_left_eq box27686_29_gram2051_right_eq box27686_29_gram2052_checked box27686_29_gram2057_checked

private def box27686_29_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2050_right.bind (run row27686Orientation.signs 4 0x735175a3a341a471))).map Grid.toRows)
private def box27686_29_gram2060_run0 : Option (Grid 12) := box27686_29_gram2060_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2060_run0_eq : (box27686_29_gram2050_right.bind (run row27686Orientation.signs 4 0x735175a3a341a471)) = box27686_29_gram2060_run0 := by decide +kernel

private theorem box27686_29_gram2060_run : box27686_29_gram2050_right.bind (run row27686Orientation.signs 4 0x735175a3a341a471) = box27686_29_gram2060_run0 :=
  box27686_29_gram2060_run0_eq

private def box27686_29_gram2060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2060_run0 0 0 3 7 (38452306202723) false).map Grid.toRows)
private def box27686_29_gram2060_left : Option (Grid 12) := box27686_29_gram2060_leftRows.map Grid.ofRows
private theorem box27686_29_gram2060_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2060_run0 0 0 3 7 (38452306202723) false = box27686_29_gram2060_left := by decide +kernel

private def box27686_29_gram2060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2060_run0 0 0 3 7 (38452306202723) true).map Grid.toRows)
private def box27686_29_gram2060_right : Option (Grid 12) := box27686_29_gram2060_rightRows.map Grid.ofRows
private theorem box27686_29_gram2060_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2060_run0 0 0 3 7 (38452306202723) true = box27686_29_gram2060_right := by decide +kernel

private theorem box27686_29_gram2061_run : box27686_29_gram2060_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2060_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2060_left

private def box27686_29_gram2061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2060_left 0 0 1 7 (-132082048295854) false).map Grid.toRows)
private def box27686_29_gram2061_left : Option (Grid 12) := box27686_29_gram2061_leftRows.map Grid.ofRows
private theorem box27686_29_gram2061_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2060_left 0 0 1 7 (-132082048295854) false = box27686_29_gram2061_left := by decide +kernel

private def box27686_29_gram2061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2060_left 0 0 1 7 (-132082048295854) true).map Grid.toRows)
private def box27686_29_gram2061_right : Option (Grid 12) := box27686_29_gram2061_rightRows.map Grid.ofRows
private theorem box27686_29_gram2061_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2060_left 0 0 1 7 (-132082048295854) true = box27686_29_gram2061_right := by decide +kernel

private def box27686_29_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2061_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_29_gram2062_run0 : Option (Grid 12) := box27686_29_gram2062_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2062_run0_eq : (box27686_29_gram2061_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_29_gram2062_run0 := by decide +kernel

private theorem box27686_29_gram2062_run : box27686_29_gram2061_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_29_gram2062_run0 :=
  box27686_29_gram2062_run0_eq

def box27686_29_gram2062 : Tree 12 := .close 2 0x71a57531
private theorem box27686_29_gram2062_checked : box27686_29_gram2062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2061_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2062_run (by decide +kernel)

private def box27686_29_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2061_right.bind (run row27686Orientation.signs 17 0x5371984084a775a38493807398a387a3a3414031a940a0735073a471537143717031))).map Grid.toRows)
private def box27686_29_gram2063_run0 : Option (Grid 12) := box27686_29_gram2063_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2063_run0_eq : (box27686_29_gram2061_right.bind (run row27686Orientation.signs 17 0x5371984084a775a38493807398a387a3a3414031a940a0735073a471537143717031)) = box27686_29_gram2063_run0 := by decide +kernel

private theorem box27686_29_gram2063_run : box27686_29_gram2061_right.bind (run row27686Orientation.signs 17 0x5371984084a775a38493807398a387a3a3414031a940a0735073a471537143717031) = box27686_29_gram2063_run0 :=
  box27686_29_gram2063_run0_eq

private def box27686_29_gram2063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2063_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2063_left : Option (Grid 12) := box27686_29_gram2063_leftRows.map Grid.ofRows
private theorem box27686_29_gram2063_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2063_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2063_left := by decide +kernel

private def box27686_29_gram2063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2063_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2063_right : Option (Grid 12) := box27686_29_gram2063_rightRows.map Grid.ofRows
private theorem box27686_29_gram2063_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2063_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2063_right := by decide +kernel

private def box27686_29_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2063_left.bind (run row27686Orientation.signs 17 0xa273403132a097404351a27390735471a34132a0974075a370a3a273a471a051a341))).map Grid.toRows)
private def box27686_29_gram2064_run0 : Option (Grid 12) := box27686_29_gram2064_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2064_run0_eq : (box27686_29_gram2063_left.bind (run row27686Orientation.signs 17 0xa273403132a097404351a27390735471a34132a0974075a370a3a273a471a051a341)) = box27686_29_gram2064_run0 := by decide +kernel

private theorem box27686_29_gram2064_run : box27686_29_gram2063_left.bind (run row27686Orientation.signs 17 0xa273403132a097404351a27390735471a34132a0974075a370a3a273a471a051a341) = box27686_29_gram2064_run0 :=
  box27686_29_gram2064_run0_eq

private def box27686_29_gram2064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2064_run0 0 0 3 7 (29916937121866) false).map Grid.toRows)
private def box27686_29_gram2064_left : Option (Grid 12) := box27686_29_gram2064_leftRows.map Grid.ofRows
private theorem box27686_29_gram2064_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2064_run0 0 0 3 7 (29916937121866) false = box27686_29_gram2064_left := by decide +kernel

private def box27686_29_gram2064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2064_run0 0 0 3 7 (29916937121866) true).map Grid.toRows)
private def box27686_29_gram2064_right : Option (Grid 12) := box27686_29_gram2064_rightRows.map Grid.ofRows
private theorem box27686_29_gram2064_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2064_run0 0 0 3 7 (29916937121866) true = box27686_29_gram2064_right := by decide +kernel

private def box27686_29_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2064_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a2735273537132a0a940b3a9b7a875a38793ba83b783a2739073537132a0a9409740b3a9b39887a370a38793a9839873a2739073a341403132a0a940974087a38793a273a07390734371703132a0))).map Grid.toRows)
private def box27686_29_gram2065_run0 : Option (Grid 12) := box27686_29_gram2065_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2065_run0_eq : (box27686_29_gram2064_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a2735273537132a0a940b3a9b7a875a38793ba83b783a2739073537132a0a9409740b3a9b39887a370a38793a9839873a2739073a341403132a0a940974087a38793a273a07390734371703132a0)) = box27686_29_gram2065_run0 := by decide +kernel

private def box27686_29_gram2065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2065_run0.bind (run row27686Orientation.signs 25 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a2735273537132a0a940b3a9b7a8))).map Grid.toRows)
private def box27686_29_gram2065_run32 : Option (Grid 12) := box27686_29_gram2065_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2065_run32_eq : (box27686_29_gram2065_run0.bind (run row27686Orientation.signs 25 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a2735273537132a0a940b3a9b7a8)) = box27686_29_gram2065_run32 := by decide +kernel

private theorem box27686_29_gram2065_run : box27686_29_gram2064_left.bind (run row27686Orientation.signs 57 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a2735273537132a0a940b3a9b7a875a38793ba83b783a2739073537132a0a9409740b3a9b39887a370a38793a9839873a2739073a341403132a0a940974087a38793a273a07390734371703132a0) = box27686_29_gram2065_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a2735273537132a0a940b3a9b7a875a38793ba83b783a2739073537132a0a9409740b3a9b39887a370a38793a9839873a2739073a341403132a0a940974087a38793a273a07390734371703132a0 box27686_29_gram2065_run0_eq (box27686_29_gram2065_run32_eq)

def box27686_29_gram2065 : Tree 12 := .close 57 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a2735273537132a0a940b3a9b7a875a38793ba83b783a2739073537132a0a9409740b3a9b39887a370a38793a9839873a2739073a341403132a0a940974087a38793a273a07390734371703132a0
private theorem box27686_29_gram2065_checked : box27686_29_gram2065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2064_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2065_run (by decide +kernel)

private def box27686_29_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2064_right.bind (run row27686Orientation.signs 14 0xa983987387a0a9409740a37587a375a3a07390738073537175317031))).map Grid.toRows)
private def box27686_29_gram2066_run0 : Option (Grid 12) := box27686_29_gram2066_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2066_run0_eq : (box27686_29_gram2064_right.bind (run row27686Orientation.signs 14 0xa983987387a0a9409740a37587a375a3a07390738073537175317031)) = box27686_29_gram2066_run0 := by decide +kernel

private theorem box27686_29_gram2066_run : box27686_29_gram2064_right.bind (run row27686Orientation.signs 14 0xa983987387a0a9409740a37587a375a3a07390738073537175317031) = box27686_29_gram2066_run0 :=
  box27686_29_gram2066_run0_eq

def box27686_29_gram2066 : Tree 12 := .close 14 0xa983987387a0a9409740a37587a375a3a07390738073537175317031
private theorem box27686_29_gram2066_checked : box27686_29_gram2066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2064_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2066_run (by decide +kernel)

def box27686_29_gram2064 : Tree 12 := .split 17 0xa273403132a097404351a27390735471a34132a0974075a370a3a273a471a051a341 3 7 (29916937121866) box27686_29_gram2065 box27686_29_gram2066
private theorem box27686_29_gram2064_checked : box27686_29_gram2064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2063_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2064_run box27686_29_gram2064_left_eq box27686_29_gram2064_right_eq box27686_29_gram2065_checked box27686_29_gram2066_checked

private def box27686_29_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2063_right.bind (run row27686Orientation.signs 32 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273a0739073a65363525471537173515431703132a09740632075a370a3a273527353717351a3414031602132a061a5a675437575a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2067_run0 : Option (Grid 12) := box27686_29_gram2067_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2067_run0_eq : (box27686_29_gram2063_right.bind (run row27686Orientation.signs 32 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273a0739073a65363525471537173515431703132a09740632075a370a3a273527353717351a3414031602132a061a5a675437575a3a273a07354a1a471a051a341)) = box27686_29_gram2067_run0 := by decide +kernel

private def box27686_29_gram2067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2067_run0.bind (run row27686Orientation.signs 32 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273))).map Grid.toRows)
private def box27686_29_gram2067_run32 : Option (Grid 12) := box27686_29_gram2067_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2067_run32_eq : (box27686_29_gram2067_run0.bind (run row27686Orientation.signs 32 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273)) = box27686_29_gram2067_run32 := by decide +kernel

private def box27686_29_gram2067_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2067_run32.bind (run row27686Orientation.signs 15 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0))).map Grid.toRows)
private def box27686_29_gram2067_run64 : Option (Grid 12) := box27686_29_gram2067_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2067_run64_eq : (box27686_29_gram2067_run32.bind (run row27686Orientation.signs 15 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0)) = box27686_29_gram2067_run64 := by decide +kernel

private theorem box27686_29_gram2067_run : box27686_29_gram2063_right.bind (run row27686Orientation.signs 79 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273a0739073a65363525471537173515431703132a09740632075a370a3a273527353717351a3414031602132a061a5a675437575a3a273a07354a1a471a051a341) = box27686_29_gram2067_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273a0739073a65363525471537173515431703132a09740632075a370a3a273527353717351a3414031602132a061a5a675437575a3a273a07354a1a471a051a341 box27686_29_gram2067_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273 box27686_29_gram2067_run32_eq (box27686_29_gram2067_run64_eq))

def box27686_29_gram2067 : Tree 12 := .close 79 0x92619631632132a0213063a996b891a561a59573a2739273a621862132a0a9409740213086b995b661a5a67592a3819398739673a273927382739173a07390737653635270314031a621632132a0a9409740213061a5437587a3a2735273a0739073a65363525471537173515431703132a09740632075a370a3a273527353717351a3414031602132a061a5a675437575a3a273a07354a1a471a051a341
private theorem box27686_29_gram2067_checked : box27686_29_gram2067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2063_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2067_run (by decide +kernel)

def box27686_29_gram2063 : Tree 12 := .split 17 0x5371984084a775a38493807398a387a3a3414031a940a0735073a471537143717031 1 10 (153078703905422) box27686_29_gram2064 box27686_29_gram2067
private theorem box27686_29_gram2063_checked : box27686_29_gram2063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2061_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2063_run box27686_29_gram2063_left_eq box27686_29_gram2063_right_eq box27686_29_gram2064_checked box27686_29_gram2067_checked

def box27686_29_gram2061 : Tree 12 := .split 0 0x0 1 7 (-132082048295854) box27686_29_gram2062 box27686_29_gram2063
private theorem box27686_29_gram2061_checked : box27686_29_gram2061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2060_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2061_run box27686_29_gram2061_left_eq box27686_29_gram2061_right_eq box27686_29_gram2062_checked box27686_29_gram2063_checked

private def box27686_29_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2060_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531))).map Grid.toRows)
private def box27686_29_gram2068_run0 : Option (Grid 12) := box27686_29_gram2068_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2068_run0_eq : (box27686_29_gram2060_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531)) = box27686_29_gram2068_run0 := by decide +kernel

private theorem box27686_29_gram2068_run : box27686_29_gram2060_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531) = box27686_29_gram2068_run0 :=
  box27686_29_gram2068_run0_eq

def box27686_29_gram2068 : Tree 12 := .close 5 0xa031a37575a353717531
private theorem box27686_29_gram2068_checked : box27686_29_gram2068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2060_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2068_run (by decide +kernel)

def box27686_29_gram2060 : Tree 12 := .split 4 0x735175a3a341a471 3 7 (38452306202723) box27686_29_gram2061 box27686_29_gram2068
private theorem box27686_29_gram2060_checked : box27686_29_gram2060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2050_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2060_run box27686_29_gram2060_left_eq box27686_29_gram2060_right_eq box27686_29_gram2061_checked box27686_29_gram2068_checked

def box27686_29_gram2050 : Tree 12 := .split 7 0x43515471a97475a1437197417031 1 10 (141828560338006) box27686_29_gram2051 box27686_29_gram2060
private theorem box27686_29_gram2050_checked : box27686_29_gram2050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2048_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2050_run box27686_29_gram2050_left_eq box27686_29_gram2050_right_eq box27686_29_gram2051_checked box27686_29_gram2060_checked

def box27686_29_gram2048 : Tree 12 := .split 1 0x9173 1 7 (-146591000922511) box27686_29_gram2049 box27686_29_gram2050
private theorem box27686_29_gram2048_checked : box27686_29_gram2048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2047_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2048_run box27686_29_gram2048_left_eq box27686_29_gram2048_right_eq box27686_29_gram2049_checked box27686_29_gram2050_checked

private def box27686_29_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2047_right.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_29_gram2069_run0 : Option (Grid 12) := box27686_29_gram2069_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2069_run0_eq : (box27686_29_gram2047_right.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_29_gram2069_run0 := by decide +kernel

private theorem box27686_29_gram2069_run : box27686_29_gram2047_right.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_29_gram2069_run0 :=
  box27686_29_gram2069_run0_eq

def box27686_29_gram2069 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_29_gram2069_checked : box27686_29_gram2069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2047_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2069_run (by decide +kernel)

def box27686_29_gram2047 : Tree 12 := .split 0 0x0 3 7 (60613507040107) box27686_29_gram2048 box27686_29_gram2069
private theorem box27686_29_gram2047_checked : box27686_29_gram2047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2046_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2047_run box27686_29_gram2047_left_eq box27686_29_gram2047_right_eq box27686_29_gram2048_checked box27686_29_gram2069_checked

private def box27686_29_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2046_right.bind (run row27686Orientation.signs 24 0x31a771a5a375a17575a3715353717351753171a5a17575a37153a381735153a775a381a3a381735175a381a375a1a351))).map Grid.toRows)
private def box27686_29_gram2070_run0 : Option (Grid 12) := box27686_29_gram2070_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2070_run0_eq : (box27686_29_gram2046_right.bind (run row27686Orientation.signs 24 0x31a771a5a375a17575a3715353717351753171a5a17575a37153a381735153a775a381a3a381735175a381a375a1a351)) = box27686_29_gram2070_run0 := by decide +kernel

private theorem box27686_29_gram2070_run : box27686_29_gram2046_right.bind (run row27686Orientation.signs 24 0x31a771a5a375a17575a3715353717351753171a5a17575a37153a381735153a775a381a3a381735175a381a375a1a351) = box27686_29_gram2070_run0 :=
  box27686_29_gram2070_run0_eq

def box27686_29_gram2070 : Tree 12 := .close 24 0x31a771a5a375a17575a3715353717351753171a5a17575a37153a381735153a775a381a3a381735175a381a375a1a351
private theorem box27686_29_gram2070_checked : box27686_29_gram2070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2046_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2070_run (by decide +kernel)

def box27686_29_gram2046 : Tree 12 := .split 10 0x2130321021303210713021303210217332717531 1 10 (164328847472839) box27686_29_gram2047 box27686_29_gram2070
theorem box27686_29_gram2046_checked : box27686_29_gram2046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2045_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2046_run box27686_29_gram2046_left_eq box27686_29_gram2046_right_eq box27686_29_gram2047_checked box27686_29_gram2070_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
