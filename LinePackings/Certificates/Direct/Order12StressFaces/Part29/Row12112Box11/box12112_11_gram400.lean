module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram380_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_11_gram400_run0 : Option (Grid 12) := box12112_11_gram400_run0Rows.map Grid.ofRows
private theorem box12112_11_gram400_run0_eq : (box12112_11_gram380_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_11_gram400_run0 := by decide +kernel

private theorem box12112_11_gram400_run : box12112_11_gram380_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_11_gram400_run0 :=
  box12112_11_gram400_run0_eq

private def box12112_11_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram400_run0 0 0 3 6 (37895192257486) false).map Grid.toRows)
private def box12112_11_gram400_left : Option (Grid 12) := box12112_11_gram400_leftRows.map Grid.ofRows
private theorem box12112_11_gram400_left_eq : splitChild? row12112Orientation.signs box12112_11_gram400_run0 0 0 3 6 (37895192257486) false = box12112_11_gram400_left := by decide +kernel

private def box12112_11_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram400_run0 0 0 3 6 (37895192257486) true).map Grid.toRows)
private def box12112_11_gram400_right : Option (Grid 12) := box12112_11_gram400_rightRows.map Grid.ofRows
private theorem box12112_11_gram400_right_eq : splitChild? row12112Orientation.signs box12112_11_gram400_run0 0 0 3 6 (37895192257486) true = box12112_11_gram400_right := by decide +kernel

private def box12112_11_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram400_left.bind (run row12112Orientation.signs 2 0x50636032))).map Grid.toRows)
private def box12112_11_gram401_run0 : Option (Grid 12) := box12112_11_gram401_run0Rows.map Grid.ofRows
private theorem box12112_11_gram401_run0_eq : (box12112_11_gram400_left.bind (run row12112Orientation.signs 2 0x50636032)) = box12112_11_gram401_run0 := by decide +kernel

private theorem box12112_11_gram401_run : box12112_11_gram400_left.bind (run row12112Orientation.signs 2 0x50636032) = box12112_11_gram401_run0 :=
  box12112_11_gram401_run0_eq

private def box12112_11_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram401_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram401_left : Option (Grid 12) := box12112_11_gram401_leftRows.map Grid.ofRows
private theorem box12112_11_gram401_left_eq : splitChild? row12112Orientation.signs box12112_11_gram401_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram401_left := by decide +kernel

private def box12112_11_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram401_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram401_right : Option (Grid 12) := box12112_11_gram401_rightRows.map Grid.ofRows
private theorem box12112_11_gram401_right_eq : splitChild? row12112Orientation.signs box12112_11_gram401_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram401_right := by decide +kernel

private def box12112_11_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram401_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283))).map Grid.toRows)
private def box12112_11_gram402_run0 : Option (Grid 12) := box12112_11_gram402_run0Rows.map Grid.ofRows
private theorem box12112_11_gram402_run0_eq : (box12112_11_gram401_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283)) = box12112_11_gram402_run0 := by decide +kernel

private theorem box12112_11_gram402_run : box12112_11_gram401_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283) = box12112_11_gram402_run0 :=
  box12112_11_gram402_run0_eq

private def box12112_11_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram402_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram402_left : Option (Grid 12) := box12112_11_gram402_leftRows.map Grid.ofRows
private theorem box12112_11_gram402_left_eq : splitChild? row12112Orientation.signs box12112_11_gram402_run0 0 0 2 3 (63111116368393) false = box12112_11_gram402_left := by decide +kernel

private def box12112_11_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram402_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram402_right : Option (Grid 12) := box12112_11_gram402_rightRows.map Grid.ofRows
private theorem box12112_11_gram402_right_eq : splitChild? row12112Orientation.signs box12112_11_gram402_run0 0 0 2 3 (63111116368393) true = box12112_11_gram402_right := by decide +kernel

private def box12112_11_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram402_left.bind (run row12112Orientation.signs 32 0x91a49183817371b29362a152a2b19271b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130))).map Grid.toRows)
private def box12112_11_gram403_run0 : Option (Grid 12) := box12112_11_gram403_run0Rows.map Grid.ofRows
private theorem box12112_11_gram403_run0_eq : (box12112_11_gram402_left.bind (run row12112Orientation.signs 32 0x91a49183817371b29362a152a2b19271b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130)) = box12112_11_gram403_run0 := by decide +kernel

private def box12112_11_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram403_run0.bind (run row12112Orientation.signs 4 0x91a49183817371b2))).map Grid.toRows)
private def box12112_11_gram403_run32 : Option (Grid 12) := box12112_11_gram403_run32Rows.map Grid.ofRows
private theorem box12112_11_gram403_run32_eq : (box12112_11_gram403_run0.bind (run row12112Orientation.signs 4 0x91a49183817371b2)) = box12112_11_gram403_run32 := by decide +kernel

private theorem box12112_11_gram403_run : box12112_11_gram402_left.bind (run row12112Orientation.signs 36 0x91a49183817371b29362a152a2b19271b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130) = box12112_11_gram403_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x91a49183817371b29362a152a2b19271b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130 box12112_11_gram403_run0_eq (box12112_11_gram403_run32_eq)

def box12112_11_gram403 : Tree 12 := .close 36 0x91a49183817371b29362a152a2b19271b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130
private theorem box12112_11_gram403_checked : box12112_11_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram403_run (by decide +kernel)

private def box12112_11_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram402_right.bind (run row12112Orientation.signs 26 0x82303298829680969286869292719071823190317021728572839183718393628152805286327532813251326032503292712130))).map Grid.toRows)
private def box12112_11_gram404_run0 : Option (Grid 12) := box12112_11_gram404_run0Rows.map Grid.ofRows
private theorem box12112_11_gram404_run0_eq : (box12112_11_gram402_right.bind (run row12112Orientation.signs 26 0x82303298829680969286869292719071823190317021728572839183718393628152805286327532813251326032503292712130)) = box12112_11_gram404_run0 := by decide +kernel

private theorem box12112_11_gram404_run : box12112_11_gram402_right.bind (run row12112Orientation.signs 26 0x82303298829680969286869292719071823190317021728572839183718393628152805286327532813251326032503292712130) = box12112_11_gram404_run0 :=
  box12112_11_gram404_run0_eq

def box12112_11_gram404 : Tree 12 := .close 26 0x82303298829680969286869292719071823190317021728572839183718393628152805286327532813251326032503292712130
private theorem box12112_11_gram404_checked : box12112_11_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram402_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram404_run (by decide +kernel)

def box12112_11_gram402 : Tree 12 := .split 7 0x7285752172857521728575217283 2 3 (63111116368393) box12112_11_gram403 box12112_11_gram404
private theorem box12112_11_gram402_checked : box12112_11_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram402_run box12112_11_gram402_left_eq box12112_11_gram402_right_eq box12112_11_gram403_checked box12112_11_gram404_checked

private theorem box12112_11_gram405_run : box12112_11_gram401_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram401_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram401_right

private def box12112_11_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram401_right 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram405_left : Option (Grid 12) := box12112_11_gram405_leftRows.map Grid.ofRows
private theorem box12112_11_gram405_left_eq : splitChild? row12112Orientation.signs box12112_11_gram401_right 0 0 2 3 (63111116368393) false = box12112_11_gram405_left := by decide +kernel

private def box12112_11_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram401_right 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram405_right : Option (Grid 12) := box12112_11_gram405_rightRows.map Grid.ofRows
private theorem box12112_11_gram405_right_eq : splitChild? row12112Orientation.signs box12112_11_gram401_right 0 0 2 3 (63111116368393) true = box12112_11_gram405_right := by decide +kernel

private def box12112_11_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram405_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130))).map Grid.toRows)
private def box12112_11_gram406_run0 : Option (Grid 12) := box12112_11_gram406_run0Rows.map Grid.ofRows
private theorem box12112_11_gram406_run0_eq : (box12112_11_gram405_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130)) = box12112_11_gram406_run0 := by decide +kernel

private theorem box12112_11_gram406_run : box12112_11_gram405_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130) = box12112_11_gram406_run0 :=
  box12112_11_gram406_run0_eq

private def box12112_11_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram406_run0 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram406_left : Option (Grid 12) := box12112_11_gram406_leftRows.map Grid.ofRows
private theorem box12112_11_gram406_left_eq : splitChild? row12112Orientation.signs box12112_11_gram406_run0 0 0 3 6 (25887384663013) false = box12112_11_gram406_left := by decide +kernel

private def box12112_11_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram406_run0 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram406_right : Option (Grid 12) := box12112_11_gram406_rightRows.map Grid.ofRows
private theorem box12112_11_gram406_right_eq : splitChild? row12112Orientation.signs box12112_11_gram406_run0 0 0 3 6 (25887384663013) true = box12112_11_gram406_right := by decide +kernel

private def box12112_11_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram406_left.bind (run row12112Orientation.signs 7 0x72857563936292717683b2636532))).map Grid.toRows)
private def box12112_11_gram407_run0 : Option (Grid 12) := box12112_11_gram407_run0Rows.map Grid.ofRows
private theorem box12112_11_gram407_run0_eq : (box12112_11_gram406_left.bind (run row12112Orientation.signs 7 0x72857563936292717683b2636532)) = box12112_11_gram407_run0 := by decide +kernel

private theorem box12112_11_gram407_run : box12112_11_gram406_left.bind (run row12112Orientation.signs 7 0x72857563936292717683b2636532) = box12112_11_gram407_run0 :=
  box12112_11_gram407_run0_eq

private def box12112_11_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram407_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram407_left : Option (Grid 12) := box12112_11_gram407_leftRows.map Grid.ofRows
private theorem box12112_11_gram407_left_eq : splitChild? row12112Orientation.signs box12112_11_gram407_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram407_left := by decide +kernel

private def box12112_11_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram407_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram407_right : Option (Grid 12) := box12112_11_gram407_rightRows.map Grid.ofRows
private theorem box12112_11_gram407_right_eq : splitChild? row12112Orientation.signs box12112_11_gram407_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram407_right := by decide +kernel

private def box12112_11_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram407_left.bind (run row12112Orientation.signs 16 0x321021b7b1a5a1949183b563b263b37293628132713292717283918381638632))).map Grid.toRows)
private def box12112_11_gram408_run0 : Option (Grid 12) := box12112_11_gram408_run0Rows.map Grid.ofRows
private theorem box12112_11_gram408_run0_eq : (box12112_11_gram407_left.bind (run row12112Orientation.signs 16 0x321021b7b1a5a1949183b563b263b37293628132713292717283918381638632)) = box12112_11_gram408_run0 := by decide +kernel

private theorem box12112_11_gram408_run : box12112_11_gram407_left.bind (run row12112Orientation.signs 16 0x321021b7b1a5a1949183b563b263b37293628132713292717283918381638632) = box12112_11_gram408_run0 :=
  box12112_11_gram408_run0_eq

def box12112_11_gram408 : Tree 12 := .close 16 0x321021b7b1a5a1949183b563b263b37293628132713292717283918381638632
private theorem box12112_11_gram408_checked : box12112_11_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram407_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram408_run (by decide +kernel)

private def box12112_11_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram407_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132))).map Grid.toRows)
private def box12112_11_gram409_run0 : Option (Grid 12) := box12112_11_gram409_run0Rows.map Grid.ofRows
private theorem box12112_11_gram409_run0_eq : (box12112_11_gram407_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132)) = box12112_11_gram409_run0 := by decide +kernel

private theorem box12112_11_gram409_run : box12112_11_gram407_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132) = box12112_11_gram409_run0 :=
  box12112_11_gram409_run0_eq

def box12112_11_gram409 : Tree 12 := .close 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132
private theorem box12112_11_gram409_checked : box12112_11_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram409_run (by decide +kernel)

def box12112_11_gram407 : Tree 12 := .split 7 0x72857563936292717683b2636532 2 8 (-124419100516101) box12112_11_gram408 box12112_11_gram409
private theorem box12112_11_gram407_checked : box12112_11_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram406_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram407_run box12112_11_gram407_left_eq box12112_11_gram407_right_eq box12112_11_gram408_checked box12112_11_gram409_checked

private def box12112_11_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram406_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b2639163b372b172b263b3729362713292717283b263b37272857563b263768365326132))).map Grid.toRows)
private def box12112_11_gram410_run0 : Option (Grid 12) := box12112_11_gram410_run0Rows.map Grid.ofRows
private theorem box12112_11_gram410_run0_eq : (box12112_11_gram406_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b2639163b372b172b263b3729362713292717283b263b37272857563b263768365326132)) = box12112_11_gram410_run0 := by decide +kernel

private def box12112_11_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram410_run0.bind (run row12112Orientation.signs 2 0xb1a2a152))).map Grid.toRows)
private def box12112_11_gram410_run32 : Option (Grid 12) := box12112_11_gram410_run32Rows.map Grid.ofRows
private theorem box12112_11_gram410_run32_eq : (box12112_11_gram410_run0.bind (run row12112Orientation.signs 2 0xb1a2a152)) = box12112_11_gram410_run32 := by decide +kernel

private theorem box12112_11_gram410_run : box12112_11_gram406_right.bind (run row12112Orientation.signs 34 0xb1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b2639163b372b172b263b3729362713292717283b263b37272857563b263768365326132) = box12112_11_gram410_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b2639163b372b172b263b3729362713292717283b263b37272857563b263768365326132 box12112_11_gram410_run0_eq (box12112_11_gram410_run32_eq)

def box12112_11_gram410 : Tree 12 := .close 34 0xb1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b2639163b372b172b263b3729362713292717283b263b37272857563b263768365326132
private theorem box12112_11_gram410_checked : box12112_11_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram410_run (by decide +kernel)

def box12112_11_gram406 : Tree 12 := .split 7 0xb162865281526532613251322130 3 6 (25887384663013) box12112_11_gram407 box12112_11_gram410
private theorem box12112_11_gram406_checked : box12112_11_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram406_run box12112_11_gram406_left_eq box12112_11_gram406_right_eq box12112_11_gram407_checked box12112_11_gram410_checked

private def box12112_11_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram405_right.bind (run row12112Orientation.signs 18 0x728575217285927175217285728391839362b16286528132613251329271752172302130))).map Grid.toRows)
private def box12112_11_gram411_run0 : Option (Grid 12) := box12112_11_gram411_run0Rows.map Grid.ofRows
private theorem box12112_11_gram411_run0_eq : (box12112_11_gram405_right.bind (run row12112Orientation.signs 18 0x728575217285927175217285728391839362b16286528132613251329271752172302130)) = box12112_11_gram411_run0 := by decide +kernel

private theorem box12112_11_gram411_run : box12112_11_gram405_right.bind (run row12112Orientation.signs 18 0x728575217285927175217285728391839362b16286528132613251329271752172302130) = box12112_11_gram411_run0 :=
  box12112_11_gram411_run0_eq

private def box12112_11_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram411_run0 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram411_left : Option (Grid 12) := box12112_11_gram411_leftRows.map Grid.ofRows
private theorem box12112_11_gram411_left_eq : splitChild? row12112Orientation.signs box12112_11_gram411_run0 0 0 3 6 (25887384663013) false = box12112_11_gram411_left := by decide +kernel

private def box12112_11_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram411_run0 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram411_right : Option (Grid 12) := box12112_11_gram411_rightRows.map Grid.ofRows
private theorem box12112_11_gram411_right_eq : splitChild? row12112Orientation.signs box12112_11_gram411_run0 0 0 3 6 (25887384663013) true = box12112_11_gram411_right := by decide +kernel

private def box12112_11_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram411_left.bind (run row12112Orientation.signs 32 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063b37286907683b2637263806390718690b38776837183816380638690b8608063869090719183706393629271a19476839183b063936290628632653261326032))).map Grid.toRows)
private def box12112_11_gram412_run0 : Option (Grid 12) := box12112_11_gram412_run0Rows.map Grid.ofRows
private theorem box12112_11_gram412_run0_eq : (box12112_11_gram411_left.bind (run row12112Orientation.signs 32 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063b37286907683b2637263806390718690b38776837183816380638690b8608063869090719183706393629271a19476839183b063936290628632653261326032)) = box12112_11_gram412_run0 := by decide +kernel

private def box12112_11_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram412_run0.bind (run row12112Orientation.signs 32 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063))).map Grid.toRows)
private def box12112_11_gram412_run32 : Option (Grid 12) := box12112_11_gram412_run32Rows.map Grid.ofRows
private theorem box12112_11_gram412_run32_eq : (box12112_11_gram412_run0.bind (run row12112Orientation.signs 32 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063)) = box12112_11_gram412_run32 := by decide +kernel

private def box12112_11_gram412_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram412_run32.bind (run row12112Orientation.signs 4 0xb2637263b3727683))).map Grid.toRows)
private def box12112_11_gram412_run64 : Option (Grid 12) := box12112_11_gram412_run64Rows.map Grid.ofRows
private theorem box12112_11_gram412_run64_eq : (box12112_11_gram412_run32.bind (run row12112Orientation.signs 4 0xb2637263b3727683)) = box12112_11_gram412_run64 := by decide +kernel

private theorem box12112_11_gram412_run : box12112_11_gram411_left.bind (run row12112Orientation.signs 68 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063b37286907683b2637263806390718690b38776837183816380638690b8608063869090719183706393629271a19476839183b063936290628632653261326032) = box12112_11_gram412_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063b37286907683b2637263806390718690b38776837183816380638690b8608063869090719183706393629271a19476839183b063936290628632653261326032 box12112_11_gram412_run0_eq (run_from_eq row12112Orientation.signs 32 4 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063 box12112_11_gram412_run32_eq (box12112_11_gram412_run64_eq))

private def box12112_11_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram412_run64 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram412_left : Option (Grid 12) := box12112_11_gram412_leftRows.map Grid.ofRows
private theorem box12112_11_gram412_left_eq : splitChild? row12112Orientation.signs box12112_11_gram412_run64 0 0 2 8 (-124419100516101) false = box12112_11_gram412_left := by decide +kernel

private def box12112_11_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram412_run64 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram412_right : Option (Grid 12) := box12112_11_gram412_rightRows.map Grid.ofRows
private theorem box12112_11_gram412_right_eq : splitChild? row12112Orientation.signs box12112_11_gram412_run64 0 0 2 8 (-124419100516101) true = box12112_11_gram412_right := by decide +kernel

private def box12112_11_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram412_left.bind (run row12112Orientation.signs 14 0x61946483849143918690819391839362906292719286728386328132))).map Grid.toRows)
private def box12112_11_gram413_run0 : Option (Grid 12) := box12112_11_gram413_run0Rows.map Grid.ofRows
private theorem box12112_11_gram413_run0_eq : (box12112_11_gram412_left.bind (run row12112Orientation.signs 14 0x61946483849143918690819391839362906292719286728386328132)) = box12112_11_gram413_run0 := by decide +kernel

private theorem box12112_11_gram413_run : box12112_11_gram412_left.bind (run row12112Orientation.signs 14 0x61946483849143918690819391839362906292719286728386328132) = box12112_11_gram413_run0 :=
  box12112_11_gram413_run0_eq

def box12112_11_gram413 : Tree 12 := .close 14 0x61946483849143918690819391839362906292719286728386328132
private theorem box12112_11_gram413_checked : box12112_11_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram413_run (by decide +kernel)

private def box12112_11_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram412_right.bind (run row12112Orientation.signs 10 0x321021b7b1a5b563b263b37271327283b263b372))).map Grid.toRows)
private def box12112_11_gram414_run0 : Option (Grid 12) := box12112_11_gram414_run0Rows.map Grid.ofRows
private theorem box12112_11_gram414_run0_eq : (box12112_11_gram412_right.bind (run row12112Orientation.signs 10 0x321021b7b1a5b563b263b37271327283b263b372)) = box12112_11_gram414_run0 := by decide +kernel

private theorem box12112_11_gram414_run : box12112_11_gram412_right.bind (run row12112Orientation.signs 10 0x321021b7b1a5b563b263b37271327283b263b372) = box12112_11_gram414_run0 :=
  box12112_11_gram414_run0_eq

def box12112_11_gram414 : Tree 12 := .close 10 0x321021b7b1a5b563b263b37271327283b263b372
private theorem box12112_11_gram414_checked : box12112_11_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram414_run (by decide +kernel)

def box12112_11_gram412 : Tree 12 := .split 68 0xb2637263b3727683b2637263b37286907683b26372638063b372907186907683b26372638063b3727132907186907683b2637263b37271329071869076837183b263726381638063b37286907683b2637263806390718690b38776837183816380638690b8608063869090719183706393629271a19476839183b063936290628632653261326032 2 8 (-124419100516101) box12112_11_gram413 box12112_11_gram414
private theorem box12112_11_gram412_checked : box12112_11_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram412_run box12112_11_gram412_left_eq box12112_11_gram412_right_eq box12112_11_gram413_checked box12112_11_gram414_checked

private def box12112_11_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram411_right.bind (run row12112Orientation.signs 32 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b372b32175bab1a5b563b263b372b263b372b172b263b372b263b372b263b372a721b263b372a251a1949183b26393626532))).map Grid.toRows)
private def box12112_11_gram415_run0 : Option (Grid 12) := box12112_11_gram415_run0Rows.map Grid.ofRows
private theorem box12112_11_gram415_run0_eq : (box12112_11_gram411_right.bind (run row12112Orientation.signs 32 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b372b32175bab1a5b563b263b372b263b372b172b263b372b263b372b263b372a721b263b372a251a1949183b26393626532)) = box12112_11_gram415_run0 := by decide +kernel

private def box12112_11_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram415_run0.bind (run row12112Orientation.signs 32 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372))).map Grid.toRows)
private def box12112_11_gram415_run32 : Option (Grid 12) := box12112_11_gram415_run32Rows.map Grid.ofRows
private theorem box12112_11_gram415_run32_eq : (box12112_11_gram415_run0.bind (run row12112Orientation.signs 32 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372)) = box12112_11_gram415_run32 := by decide +kernel

private def box12112_11_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram415_run32.bind (run row12112Orientation.signs 2 0x51bab1a5))).map Grid.toRows)
private def box12112_11_gram415_run64 : Option (Grid 12) := box12112_11_gram415_run64Rows.map Grid.ofRows
private theorem box12112_11_gram415_run64_eq : (box12112_11_gram415_run32.bind (run row12112Orientation.signs 2 0x51bab1a5)) = box12112_11_gram415_run64 := by decide +kernel

private theorem box12112_11_gram415_run : box12112_11_gram411_right.bind (run row12112Orientation.signs 66 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b372b32175bab1a5b563b263b372b263b372b172b263b372b263b372b263b372a721b263b372a251a1949183b26393626532) = box12112_11_gram415_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b372b32175bab1a5b563b263b372b263b372b172b263b372b263b372b263b372a721b263b372a251a1949183b26393626532 box12112_11_gram415_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372 box12112_11_gram415_run32_eq (box12112_11_gram415_run64_eq))

private def box12112_11_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram415_run64 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram415_left : Option (Grid 12) := box12112_11_gram415_leftRows.map Grid.ofRows
private theorem box12112_11_gram415_left_eq : splitChild? row12112Orientation.signs box12112_11_gram415_run64 0 0 2 8 (-124419100516101) false = box12112_11_gram415_left := by decide +kernel

private def box12112_11_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram415_run64 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram415_right : Option (Grid 12) := box12112_11_gram415_rightRows.map Grid.ofRows
private theorem box12112_11_gram415_right_eq : splitChild? row12112Orientation.signs box12112_11_gram415_run64 0 0 2 8 (-124419100516101) true = box12112_11_gram415_right := by decide +kernel

private def box12112_11_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram415_left.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a1527132a2b1a251))).map Grid.toRows)
private def box12112_11_gram416_run0 : Option (Grid 12) := box12112_11_gram416_run0Rows.map Grid.ofRows
private theorem box12112_11_gram416_run0_eq : (box12112_11_gram415_left.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a1527132a2b1a251)) = box12112_11_gram416_run0 := by decide +kernel

private theorem box12112_11_gram416_run : box12112_11_gram415_left.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a1527132a2b1a251) = box12112_11_gram416_run0 :=
  box12112_11_gram416_run0_eq

def box12112_11_gram416 : Tree 12 := .close 7 0xa1b2b1a2b172a1527132a2b1a251
private theorem box12112_11_gram416_checked : box12112_11_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram416_run (by decide +kernel)

private def box12112_11_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram415_right.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a1527132a2b1a251))).map Grid.toRows)
private def box12112_11_gram417_run0 : Option (Grid 12) := box12112_11_gram417_run0Rows.map Grid.ofRows
private theorem box12112_11_gram417_run0_eq : (box12112_11_gram415_right.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a1527132a2b1a251)) = box12112_11_gram417_run0 := by decide +kernel

private theorem box12112_11_gram417_run : box12112_11_gram415_right.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a1527132a2b1a251) = box12112_11_gram417_run0 :=
  box12112_11_gram417_run0_eq

def box12112_11_gram417 : Tree 12 := .close 7 0xa1b2b1a2b172a1527132a2b1a251
private theorem box12112_11_gram417_checked : box12112_11_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram417_run (by decide +kernel)

def box12112_11_gram415 : Tree 12 := .split 66 0x51bab1a57285b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b372b32175bab1a5b563b263b372b263b372b172b263b372b263b372b263b372a721b263b372a251a1949183b26393626532 2 8 (-124419100516101) box12112_11_gram416 box12112_11_gram417
private theorem box12112_11_gram415_checked : box12112_11_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram411_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram415_run box12112_11_gram415_left_eq box12112_11_gram415_right_eq box12112_11_gram416_checked box12112_11_gram417_checked

def box12112_11_gram411 : Tree 12 := .split 18 0x728575217285927175217285728391839362b16286528132613251329271752172302130 3 6 (25887384663013) box12112_11_gram412 box12112_11_gram415
private theorem box12112_11_gram411_checked : box12112_11_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram411_run box12112_11_gram411_left_eq box12112_11_gram411_right_eq box12112_11_gram412_checked box12112_11_gram415_checked

def box12112_11_gram405 : Tree 12 := .split 0 0x0 2 3 (63111116368393) box12112_11_gram406 box12112_11_gram411
private theorem box12112_11_gram405_checked : box12112_11_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram405_run box12112_11_gram405_left_eq box12112_11_gram405_right_eq box12112_11_gram406_checked box12112_11_gram411_checked

def box12112_11_gram401 : Tree 12 := .split 2 0x50636032 2 8 (-136074157382388) box12112_11_gram402 box12112_11_gram405
private theorem box12112_11_gram401_checked : box12112_11_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram401_run box12112_11_gram401_left_eq box12112_11_gram401_right_eq box12112_11_gram402_checked box12112_11_gram405_checked

private def box12112_11_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram400_right.bind (run row12112Orientation.signs 3 0x7563b1657683))).map Grid.toRows)
private def box12112_11_gram418_run0 : Option (Grid 12) := box12112_11_gram418_run0Rows.map Grid.ofRows
private theorem box12112_11_gram418_run0_eq : (box12112_11_gram400_right.bind (run row12112Orientation.signs 3 0x7563b1657683)) = box12112_11_gram418_run0 := by decide +kernel

private theorem box12112_11_gram418_run : box12112_11_gram400_right.bind (run row12112Orientation.signs 3 0x7563b1657683) = box12112_11_gram418_run0 :=
  box12112_11_gram418_run0_eq

private def box12112_11_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram418_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram418_left : Option (Grid 12) := box12112_11_gram418_leftRows.map Grid.ofRows
private theorem box12112_11_gram418_left_eq : splitChild? row12112Orientation.signs box12112_11_gram418_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram418_left := by decide +kernel

private def box12112_11_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram418_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram418_right : Option (Grid 12) := box12112_11_gram418_rightRows.map Grid.ofRows
private theorem box12112_11_gram418_right_eq : splitChild? row12112Orientation.signs box12112_11_gram418_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram418_right := by decide +kernel

private def box12112_11_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram418_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372b263b37275217285b26375217285752172857521a2857283))).map Grid.toRows)
private def box12112_11_gram419_run0 : Option (Grid 12) := box12112_11_gram419_run0Rows.map Grid.ofRows
private theorem box12112_11_gram419_run0_eq : (box12112_11_gram418_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372b263b37275217285b26375217285752172857521a2857283)) = box12112_11_gram419_run0 := by decide +kernel

private theorem box12112_11_gram419_run : box12112_11_gram418_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372b263b37275217285b26375217285752172857521a2857283) = box12112_11_gram419_run0 :=
  box12112_11_gram419_run0_eq

private def box12112_11_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram419_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram419_left : Option (Grid 12) := box12112_11_gram419_leftRows.map Grid.ofRows
private theorem box12112_11_gram419_left_eq : splitChild? row12112Orientation.signs box12112_11_gram419_run0 0 0 2 3 (63111116368393) false = box12112_11_gram419_left := by decide +kernel

private def box12112_11_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram419_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram419_right : Option (Grid 12) := box12112_11_gram419_rightRows.map Grid.ofRows
private theorem box12112_11_gram419_right_eq : splitChild? row12112Orientation.signs box12112_11_gram419_run0 0 0 2 3 (63111116368393) true = box12112_11_gram419_right := by decide +kernel

private def box12112_11_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram419_left.bind (run row12112Orientation.signs 32 0xba32a2b1a2513251a32151baa3b8a3b7a8b5b1a5a194b873b563b263b372b1729172a1527132a2b1a251a721b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_11_gram420_run0 : Option (Grid 12) := box12112_11_gram420_run0Rows.map Grid.ofRows
private theorem box12112_11_gram420_run0_eq : (box12112_11_gram419_left.bind (run row12112Orientation.signs 32 0xba32a2b1a2513251a32151baa3b8a3b7a8b5b1a5a194b873b563b263b372b1729172a1527132a2b1a251a721b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130)) = box12112_11_gram420_run0 := by decide +kernel

private def box12112_11_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram420_run0.bind (run row12112Orientation.signs 11 0xba32a2b1a2513251a32151baa3b8a3b7a8b5b1a5a194))).map Grid.toRows)
private def box12112_11_gram420_run32 : Option (Grid 12) := box12112_11_gram420_run32Rows.map Grid.ofRows
private theorem box12112_11_gram420_run32_eq : (box12112_11_gram420_run0.bind (run row12112Orientation.signs 11 0xba32a2b1a2513251a32151baa3b8a3b7a8b5b1a5a194)) = box12112_11_gram420_run32 := by decide +kernel

private theorem box12112_11_gram420_run : box12112_11_gram419_left.bind (run row12112Orientation.signs 43 0xba32a2b1a2513251a32151baa3b8a3b7a8b5b1a5a194b873b563b263b372b1729172a1527132a2b1a251a721b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130) = box12112_11_gram420_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xba32a2b1a2513251a32151baa3b8a3b7a8b5b1a5a194b873b563b263b372b1729172a1527132a2b1a251a721b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130 box12112_11_gram420_run0_eq (box12112_11_gram420_run32_eq)

def box12112_11_gram420 : Tree 12 := .close 43 0xba32a2b1a2513251a32151baa3b8a3b7a8b5b1a5a194b873b563b263b372b1729172a1527132a2b1a251a721b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130
private theorem box12112_11_gram420_checked : box12112_11_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram419_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram420_run (by decide +kernel)

private def box12112_11_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram419_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263b372a94172859183b263b372a172936281329271a251823175217285a194728391837183b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_11_gram421_run0 : Option (Grid 12) := box12112_11_gram421_run0Rows.map Grid.ofRows
private theorem box12112_11_gram421_run0_eq : (box12112_11_gram419_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263b372a94172859183b263b372a172936281329271a251823175217285a194728391837183b263b37293628152753265328132513292712130)) = box12112_11_gram421_run0 := by decide +kernel

private def box12112_11_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram421_run0.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_11_gram421_run32 : Option (Grid 12) := box12112_11_gram421_run32Rows.map Grid.ofRows
private theorem box12112_11_gram421_run32_eq : (box12112_11_gram421_run0.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_11_gram421_run32 := by decide +kernel

private theorem box12112_11_gram421_run : box12112_11_gram419_right.bind (run row12112Orientation.signs 33 0x21b7b1a5a194b563b263b372a94172859183b263b372a172936281329271a251823175217285a194728391837183b263b37293628152753265328132513292712130) = box12112_11_gram421_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b7b1a5a194b563b263b372a94172859183b263b372a172936281329271a251823175217285a194728391837183b263b37293628152753265328132513292712130 box12112_11_gram421_run0_eq (box12112_11_gram421_run32_eq)

def box12112_11_gram421 : Tree 12 := .close 33 0x21b7b1a5a194b563b263b372a94172859183b263b372a172936281329271a251823175217285a194728391837183b263b37293628152753265328132513292712130
private theorem box12112_11_gram421_checked : box12112_11_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram419_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram421_run (by decide +kernel)

def box12112_11_gram419 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372b263b37275217285b26375217285752172857521a2857283 2 3 (63111116368393) box12112_11_gram420 box12112_11_gram421
private theorem box12112_11_gram419_checked : box12112_11_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram419_run box12112_11_gram419_left_eq box12112_11_gram419_right_eq box12112_11_gram420_checked box12112_11_gram421_checked

private def box12112_11_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram418_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_11_gram422_run0 : Option (Grid 12) := box12112_11_gram422_run0Rows.map Grid.ofRows
private theorem box12112_11_gram422_run0_eq : (box12112_11_gram418_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_11_gram422_run0 := by decide +kernel

private theorem box12112_11_gram422_run : box12112_11_gram418_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_11_gram422_run0 :=
  box12112_11_gram422_run0_eq

private def box12112_11_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram422_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram422_left : Option (Grid 12) := box12112_11_gram422_leftRows.map Grid.ofRows
private theorem box12112_11_gram422_left_eq : splitChild? row12112Orientation.signs box12112_11_gram422_run0 0 0 2 3 (63111116368393) false = box12112_11_gram422_left := by decide +kernel

private def box12112_11_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram422_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram422_right : Option (Grid 12) := box12112_11_gram422_rightRows.map Grid.ofRows
private theorem box12112_11_gram422_right_eq : splitChild? row12112Orientation.signs box12112_11_gram422_run0 0 0 2 3 (63111116368393) true = box12112_11_gram422_right := by decide +kernel

private def box12112_11_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram422_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130))).map Grid.toRows)
private def box12112_11_gram423_run0 : Option (Grid 12) := box12112_11_gram423_run0Rows.map Grid.ofRows
private theorem box12112_11_gram423_run0_eq : (box12112_11_gram422_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130)) = box12112_11_gram423_run0 := by decide +kernel

private theorem box12112_11_gram423_run : box12112_11_gram422_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130) = box12112_11_gram423_run0 :=
  box12112_11_gram423_run0_eq

private def box12112_11_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram423_run0 0 0 3 6 (49902999851959) false).map Grid.toRows)
private def box12112_11_gram423_left : Option (Grid 12) := box12112_11_gram423_leftRows.map Grid.ofRows
private theorem box12112_11_gram423_left_eq : splitChild? row12112Orientation.signs box12112_11_gram423_run0 0 0 3 6 (49902999851959) false = box12112_11_gram423_left := by decide +kernel

private def box12112_11_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram423_run0 0 0 3 6 (49902999851959) true).map Grid.toRows)
private def box12112_11_gram423_right : Option (Grid 12) := box12112_11_gram423_rightRows.map Grid.ofRows
private theorem box12112_11_gram423_right_eq : splitChild? row12112Orientation.signs box12112_11_gram423_run0 0 0 3 6 (49902999851959) true = box12112_11_gram423_right := by decide +kernel

private def box12112_11_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram423_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b37271327283b263b3727285a194756391626132))).map Grid.toRows)
private def box12112_11_gram424_run0 : Option (Grid 12) := box12112_11_gram424_run0Rows.map Grid.ofRows
private theorem box12112_11_gram424_run0_eq : (box12112_11_gram423_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b37271327283b263b3727285a194756391626132)) = box12112_11_gram424_run0 := by decide +kernel

private theorem box12112_11_gram424_run : box12112_11_gram423_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b37271327283b263b3727285a194756391626132) = box12112_11_gram424_run0 :=
  box12112_11_gram424_run0_eq

def box12112_11_gram424 : Tree 12 := .close 14 0x21b7b1a5b563b263b37271327283b263b3727285a194756391626132
private theorem box12112_11_gram424_checked : box12112_11_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram423_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram424_run (by decide +kernel)

private def box12112_11_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram423_right.bind (run row12112Orientation.signs 21 0x71b27132b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_11_gram425_run0 : Option (Grid 12) := box12112_11_gram425_run0Rows.map Grid.ofRows
private theorem box12112_11_gram425_run0_eq : (box12112_11_gram423_right.bind (run row12112Orientation.signs 21 0x71b27132b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132)) = box12112_11_gram425_run0 := by decide +kernel

private theorem box12112_11_gram425_run : box12112_11_gram423_right.bind (run row12112Orientation.signs 21 0x71b27132b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132) = box12112_11_gram425_run0 :=
  box12112_11_gram425_run0_eq

def box12112_11_gram425 : Tree 12 := .close 21 0x71b27132b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132
private theorem box12112_11_gram425_checked : box12112_11_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram423_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram425_run (by decide +kernel)

def box12112_11_gram423 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130 3 6 (49902999851959) box12112_11_gram424 box12112_11_gram425
private theorem box12112_11_gram423_checked : box12112_11_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram422_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram423_run box12112_11_gram423_left_eq box12112_11_gram423_right_eq box12112_11_gram424_checked box12112_11_gram425_checked

private def box12112_11_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram422_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130))).map Grid.toRows)
private def box12112_11_gram426_run0 : Option (Grid 12) := box12112_11_gram426_run0Rows.map Grid.ofRows
private theorem box12112_11_gram426_run0_eq : (box12112_11_gram422_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130)) = box12112_11_gram426_run0 := by decide +kernel

private theorem box12112_11_gram426_run : box12112_11_gram422_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130) = box12112_11_gram426_run0 :=
  box12112_11_gram426_run0_eq

private def box12112_11_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram426_run0 0 0 3 6 (49902999851959) false).map Grid.toRows)
private def box12112_11_gram426_left : Option (Grid 12) := box12112_11_gram426_leftRows.map Grid.ofRows
private theorem box12112_11_gram426_left_eq : splitChild? row12112Orientation.signs box12112_11_gram426_run0 0 0 3 6 (49902999851959) false = box12112_11_gram426_left := by decide +kernel

private def box12112_11_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram426_run0 0 0 3 6 (49902999851959) true).map Grid.toRows)
private def box12112_11_gram426_right : Option (Grid 12) := box12112_11_gram426_rightRows.map Grid.ofRows
private theorem box12112_11_gram426_right_eq : splitChild? row12112Orientation.signs box12112_11_gram426_run0 0 0 3 6 (49902999851959) true = box12112_11_gram426_right := by decide +kernel

private def box12112_11_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram426_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37293629271b263916265326132))).map Grid.toRows)
private def box12112_11_gram427_run0 : Option (Grid 12) := box12112_11_gram427_run0Rows.map Grid.ofRows
private theorem box12112_11_gram427_run0_eq : (box12112_11_gram426_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37293629271b263916265326132)) = box12112_11_gram427_run0 := by decide +kernel

private theorem box12112_11_gram427_run : box12112_11_gram426_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37293629271b263916265326132) = box12112_11_gram427_run0 :=
  box12112_11_gram427_run0_eq

private def box12112_11_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram427_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram427_left : Option (Grid 12) := box12112_11_gram427_leftRows.map Grid.ofRows
private theorem box12112_11_gram427_left_eq : splitChild? row12112Orientation.signs box12112_11_gram427_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram427_left := by decide +kernel

private def box12112_11_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram427_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram427_right : Option (Grid 12) := box12112_11_gram427_rightRows.map Grid.ofRows
private theorem box12112_11_gram427_right_eq : splitChild? row12112Orientation.signs box12112_11_gram427_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram427_right := by decide +kernel

private def box12112_11_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram427_left.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151baa152a2b1b1a5a1949183b563b1728132))).map Grid.toRows)
private def box12112_11_gram428_run0 : Option (Grid 12) := box12112_11_gram428_run0Rows.map Grid.ofRows
private theorem box12112_11_gram428_run0_eq : (box12112_11_gram427_left.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151baa152a2b1b1a5a1949183b563b1728132)) = box12112_11_gram428_run0 := by decide +kernel

private theorem box12112_11_gram428_run : box12112_11_gram427_left.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151baa152a2b1b1a5a1949183b563b1728132) = box12112_11_gram428_run0 :=
  box12112_11_gram428_run0_eq

def box12112_11_gram428 : Tree 12 := .close 13 0xb1a2a152a2b1a25151baa152a2b1b1a5a1949183b563b1728132
private theorem box12112_11_gram428_checked : box12112_11_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram427_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram428_run (by decide +kernel)

private def box12112_11_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram427_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b372936271329271b321b1a5a19472839183b563b263b372b17293629271b321b1a57285a19491837183b563b263b372b17281528132))).map Grid.toRows)
private def box12112_11_gram429_run0 : Option (Grid 12) := box12112_11_gram429_run0Rows.map Grid.ofRows
private theorem box12112_11_gram429_run0_eq : (box12112_11_gram427_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b372936271329271b321b1a5a19472839183b563b263b372b17293629271b321b1a57285a19491837183b563b263b372b17281528132)) = box12112_11_gram429_run0 := by decide +kernel

private def box12112_11_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram429_run0.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_11_gram429_run32 : Option (Grid 12) := box12112_11_gram429_run32Rows.map Grid.ofRows
private theorem box12112_11_gram429_run32_eq : (box12112_11_gram429_run0.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_11_gram429_run32 := by decide +kernel

private theorem box12112_11_gram429_run : box12112_11_gram427_right.bind (run row12112Orientation.signs 33 0x21b7b1a5a1949183b563b263b372936271329271b321b1a5a19472839183b563b263b372b17293629271b321b1a57285a19491837183b563b263b372b17281528132) = box12112_11_gram429_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b7b1a5a1949183b563b263b372936271329271b321b1a5a19472839183b563b263b372b17293629271b321b1a57285a19491837183b563b263b372b17281528132 box12112_11_gram429_run0_eq (box12112_11_gram429_run32_eq)

def box12112_11_gram429 : Tree 12 := .close 33 0x21b7b1a5a1949183b563b263b372936271329271b321b1a5a19472839183b563b263b372b17293629271b321b1a57285a19491837183b563b263b372b17281528132
private theorem box12112_11_gram429_checked : box12112_11_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram427_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram429_run (by decide +kernel)

def box12112_11_gram427 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b37293629271b263916265326132 2 8 (-124419100516101) box12112_11_gram428 box12112_11_gram429
private theorem box12112_11_gram427_checked : box12112_11_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram426_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram427_run box12112_11_gram427_left_eq box12112_11_gram427_right_eq box12112_11_gram428_checked box12112_11_gram429_checked

private def box12112_11_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram426_right.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194b563b263b372b172916265326132))).map Grid.toRows)
private def box12112_11_gram430_run0 : Option (Grid 12) := box12112_11_gram430_run0Rows.map Grid.ofRows
private theorem box12112_11_gram430_run0_eq : (box12112_11_gram426_right.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194b563b263b372b172916265326132)) = box12112_11_gram430_run0 := by decide +kernel

private theorem box12112_11_gram430_run : box12112_11_gram426_right.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194b563b263b372b172916265326132) = box12112_11_gram430_run0 :=
  box12112_11_gram430_run0_eq

def box12112_11_gram430 : Tree 12 := .close 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194b563b263b372b172916265326132
private theorem box12112_11_gram430_checked : box12112_11_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram426_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram430_run (by decide +kernel)

def box12112_11_gram426 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130 3 6 (49902999851959) box12112_11_gram427 box12112_11_gram430
private theorem box12112_11_gram426_checked : box12112_11_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram422_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram426_run box12112_11_gram426_left_eq box12112_11_gram426_right_eq box12112_11_gram427_checked box12112_11_gram430_checked

def box12112_11_gram422 : Tree 12 := .split 2 0x91727285 2 3 (63111116368393) box12112_11_gram423 box12112_11_gram426
private theorem box12112_11_gram422_checked : box12112_11_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram422_run box12112_11_gram422_left_eq box12112_11_gram422_right_eq box12112_11_gram423_checked box12112_11_gram426_checked

def box12112_11_gram418 : Tree 12 := .split 3 0x7563b1657683 2 8 (-136074157382388) box12112_11_gram419 box12112_11_gram422
private theorem box12112_11_gram418_checked : box12112_11_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram418_run box12112_11_gram418_left_eq box12112_11_gram418_right_eq box12112_11_gram419_checked box12112_11_gram422_checked

def box12112_11_gram400 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (37895192257486) box12112_11_gram401 box12112_11_gram418
theorem box12112_11_gram400_checked : box12112_11_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram400_run box12112_11_gram400_left_eq box12112_11_gram400_right_eq box12112_11_gram401_checked box12112_11_gram418_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
