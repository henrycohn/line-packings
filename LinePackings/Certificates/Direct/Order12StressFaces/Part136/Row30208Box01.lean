module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30208_1_start : Option (Grid 12) := box30208_1_startRows.map Grid.ofRows
private theorem box30208_1_start_eq : (some (angleStart row30208Pattern row30208Cuts (204157319045446, 204526754952379))) = box30208_1_start := by decide +kernel

private def box30208_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_start.bind (run row30208Orientation.signs 8 0x71b582a585b775a885b76194a68393b1))).map Grid.toRows)
private def box30208_1_gram0_run0 : Option (Grid 12) := box30208_1_gram0_run0Rows.map Grid.ofRows
private theorem box30208_1_gram0_run0_eq : (box30208_1_start.bind (run row30208Orientation.signs 8 0x71b582a585b775a885b76194a68393b1)) = box30208_1_gram0_run0 := by decide +kernel

private theorem box30208_1_gram0_run : box30208_1_start.bind (run row30208Orientation.signs 8 0x71b582a585b775a885b76194a68393b1) = box30208_1_gram0_run0 :=
  box30208_1_gram0_run0_eq

private def box30208_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram0_run0 0 0 8 9 (113082380735901) false).map Grid.toRows)
private def box30208_1_gram0_left : Option (Grid 12) := box30208_1_gram0_leftRows.map Grid.ofRows
private theorem box30208_1_gram0_left_eq : splitChild? row30208Orientation.signs box30208_1_gram0_run0 0 0 8 9 (113082380735901) false = box30208_1_gram0_left := by decide +kernel

private def box30208_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram0_run0 0 0 8 9 (113082380735901) true).map Grid.toRows)
private def box30208_1_gram0_right : Option (Grid 12) := box30208_1_gram0_rightRows.map Grid.ofRows
private theorem box30208_1_gram0_right_eq : splitChild? row30208Orientation.signs box30208_1_gram0_run0 0 0 8 9 (113082380735901) true = box30208_1_gram0_right := by decide +kernel

private def box30208_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram0_left.bind (run row30208Orientation.signs 16 0xa697768387ba21ba82b5b2a5ba94b498a198618498ba81b9a9b885948194a984))).map Grid.toRows)
private def box30208_1_gram1_run0 : Option (Grid 12) := box30208_1_gram1_run0Rows.map Grid.ofRows
private theorem box30208_1_gram1_run0_eq : (box30208_1_gram0_left.bind (run row30208Orientation.signs 16 0xa697768387ba21ba82b5b2a5ba94b498a198618498ba81b9a9b885948194a984)) = box30208_1_gram1_run0 := by decide +kernel

private theorem box30208_1_gram1_run : box30208_1_gram0_left.bind (run row30208Orientation.signs 16 0xa697768387ba21ba82b5b2a5ba94b498a198618498ba81b9a9b885948194a984) = box30208_1_gram1_run0 :=
  box30208_1_gram1_run0_eq

private def box30208_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram1_run0 0 0 3 9 (-101562356265758) false).map Grid.toRows)
private def box30208_1_gram1_left : Option (Grid 12) := box30208_1_gram1_leftRows.map Grid.ofRows
private theorem box30208_1_gram1_left_eq : splitChild? row30208Orientation.signs box30208_1_gram1_run0 0 0 3 9 (-101562356265758) false = box30208_1_gram1_left := by decide +kernel

private def box30208_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram1_run0 0 0 3 9 (-101562356265758) true).map Grid.toRows)
private def box30208_1_gram1_right : Option (Grid 12) := box30208_1_gram1_rightRows.map Grid.ofRows
private theorem box30208_1_gram1_right_eq : splitChild? row30208Orientation.signs box30208_1_gram1_run0 0 0 3 9 (-101562356265758) true = box30208_1_gram1_right := by decide +kernel

private def box30208_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram1_left.bind (run row30208Orientation.signs 32 0x9261923161302130312032ba31ba21b992a8a3b7ba8787b3b2a382a39263b3a2603293b1b391329632ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391))).map Grid.toRows)
private def box30208_1_gram2_run0 : Option (Grid 12) := box30208_1_gram2_run0Rows.map Grid.ofRows
private theorem box30208_1_gram2_run0_eq : (box30208_1_gram1_left.bind (run row30208Orientation.signs 32 0x9261923161302130312032ba31ba21b992a8a3b7ba8787b3b2a382a39263b3a2603293b1b391329632ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391)) = box30208_1_gram2_run0 := by decide +kernel

private def box30208_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram2_run0.bind (run row30208Orientation.signs 1 0x9261))).map Grid.toRows)
private def box30208_1_gram2_run32 : Option (Grid 12) := box30208_1_gram2_run32Rows.map Grid.ofRows
private theorem box30208_1_gram2_run32_eq : (box30208_1_gram2_run0.bind (run row30208Orientation.signs 1 0x9261)) = box30208_1_gram2_run32 := by decide +kernel

private theorem box30208_1_gram2_run : box30208_1_gram1_left.bind (run row30208Orientation.signs 33 0x9261923161302130312032ba31ba21b992a8a3b7ba8787b3b2a382a39263b3a2603293b1b391329632ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391) = box30208_1_gram2_run32 :=
  run_from_eq row30208Orientation.signs 32 1 0x9261923161302130312032ba31ba21b992a8a3b7ba8787b3b2a382a39263b3a2603293b1b391329632ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391 box30208_1_gram2_run0_eq (box30208_1_gram2_run32_eq)

def box30208_1_gram2 : Tree 12 := .close 33 0x9261923161302130312032ba31ba21b992a8a3b7ba8787b3b2a382a39263b3a2603293b1b391329632ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391
private theorem box30208_1_gram2_checked : box30208_1_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_1_gram2_run (by decide +kernel)

private theorem box30208_1_gram3_run : box30208_1_gram1_right.bind (run row30208Orientation.signs 0 0x0) = box30208_1_gram1_right :=
  run_from_zero row30208Orientation.signs 0 box30208_1_gram1_right

private def box30208_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram1_right 0 0 3 9 (-58121545247699) false).map Grid.toRows)
private def box30208_1_gram3_left : Option (Grid 12) := box30208_1_gram3_leftRows.map Grid.ofRows
private theorem box30208_1_gram3_left_eq : splitChild? row30208Orientation.signs box30208_1_gram1_right 0 0 3 9 (-58121545247699) false = box30208_1_gram3_left := by decide +kernel

private def box30208_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram1_right 0 0 3 9 (-58121545247699) true).map Grid.toRows)
private def box30208_1_gram3_right : Option (Grid 12) := box30208_1_gram3_rightRows.map Grid.ofRows
private theorem box30208_1_gram3_right_eq : splitChild? row30208Orientation.signs box30208_1_gram1_right 0 0 3 9 (-58121545247699) true = box30208_1_gram3_right := by decide +kernel

private def box30208_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram3_left.bind (run row30208Orientation.signs 7 0x6032329692a882a6a697a3977693))).map Grid.toRows)
private def box30208_1_gram4_run0 : Option (Grid 12) := box30208_1_gram4_run0Rows.map Grid.ofRows
private theorem box30208_1_gram4_run0_eq : (box30208_1_gram3_left.bind (run row30208Orientation.signs 7 0x6032329692a882a6a697a3977693)) = box30208_1_gram4_run0 := by decide +kernel

private theorem box30208_1_gram4_run : box30208_1_gram3_left.bind (run row30208Orientation.signs 7 0x6032329692a882a6a697a3977693) = box30208_1_gram4_run0 :=
  box30208_1_gram4_run0_eq

private def box30208_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram4_run0 0 0 8 9 (75775418625212) false).map Grid.toRows)
private def box30208_1_gram4_left : Option (Grid 12) := box30208_1_gram4_leftRows.map Grid.ofRows
private theorem box30208_1_gram4_left_eq : splitChild? row30208Orientation.signs box30208_1_gram4_run0 0 0 8 9 (75775418625212) false = box30208_1_gram4_left := by decide +kernel

private def box30208_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram4_run0 0 0 8 9 (75775418625212) true).map Grid.toRows)
private def box30208_1_gram4_right : Option (Grid 12) := box30208_1_gram4_rightRows.map Grid.ofRows
private theorem box30208_1_gram4_right_eq : splitChild? row30208Orientation.signs box30208_1_gram4_run0 0 0 8 9 (75775418625212) true = box30208_1_gram4_right := by decide +kernel

private def box30208_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram4_left.bind (run row30208Orientation.signs 9 0x82ba82a9a9b8a2b8b2a8ba9882b58594a984))).map Grid.toRows)
private def box30208_1_gram5_run0 : Option (Grid 12) := box30208_1_gram5_run0Rows.map Grid.ofRows
private theorem box30208_1_gram5_run0_eq : (box30208_1_gram4_left.bind (run row30208Orientation.signs 9 0x82ba82a9a9b8a2b8b2a8ba9882b58594a984)) = box30208_1_gram5_run0 := by decide +kernel

private theorem box30208_1_gram5_run : box30208_1_gram4_left.bind (run row30208Orientation.signs 9 0x82ba82a9a9b8a2b8b2a8ba9882b58594a984) = box30208_1_gram5_run0 :=
  box30208_1_gram5_run0_eq

def box30208_1_gram5 : Tree 12 := .close 9 0x82ba82a9a9b8a2b8b2a8ba9882b58594a984
private theorem box30208_1_gram5_checked : box30208_1_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30208_1_gram5_run (by decide +kernel)

private def box30208_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram4_right.bind (run row30208Orientation.signs 32 0xa461a641612021b7a6977296a98661a4a1646032a68171ba92a882a632a6a186718661a48164a6b1b691612021ba6198a18671a481646032612074ba21ba3296ba9492a8b498))).map Grid.toRows)
private def box30208_1_gram6_run0 : Option (Grid 12) := box30208_1_gram6_run0Rows.map Grid.ofRows
private theorem box30208_1_gram6_run0_eq : (box30208_1_gram4_right.bind (run row30208Orientation.signs 32 0xa461a641612021b7a6977296a98661a4a1646032a68171ba92a882a632a6a186718661a48164a6b1b691612021ba6198a18671a481646032612074ba21ba3296ba9492a8b498)) = box30208_1_gram6_run0 := by decide +kernel

private def box30208_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram6_run0.bind (run row30208Orientation.signs 3 0xa461a6416120))).map Grid.toRows)
private def box30208_1_gram6_run32 : Option (Grid 12) := box30208_1_gram6_run32Rows.map Grid.ofRows
private theorem box30208_1_gram6_run32_eq : (box30208_1_gram6_run0.bind (run row30208Orientation.signs 3 0xa461a6416120)) = box30208_1_gram6_run32 := by decide +kernel

private theorem box30208_1_gram6_run : box30208_1_gram4_right.bind (run row30208Orientation.signs 35 0xa461a641612021b7a6977296a98661a4a1646032a68171ba92a882a632a6a186718661a48164a6b1b691612021ba6198a18671a481646032612074ba21ba3296ba9492a8b498) = box30208_1_gram6_run32 :=
  run_from_eq row30208Orientation.signs 32 3 0xa461a641612021b7a6977296a98661a4a1646032a68171ba92a882a632a6a186718661a48164a6b1b691612021ba6198a18671a481646032612074ba21ba3296ba9492a8b498 box30208_1_gram6_run0_eq (box30208_1_gram6_run32_eq)

def box30208_1_gram6 : Tree 12 := .close 35 0xa461a641612021b7a6977296a98661a4a1646032a68171ba92a882a632a6a186718661a48164a6b1b691612021ba6198a18671a481646032612074ba21ba3296ba9492a8b498
private theorem box30208_1_gram6_checked : box30208_1_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram6_run (by decide +kernel)

def box30208_1_gram4 : Tree 12 := .split 7 0x6032329692a882a6a697a3977693 8 9 (75775418625212) box30208_1_gram5 box30208_1_gram6
private theorem box30208_1_gram4_checked : box30208_1_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram4_run box30208_1_gram4_left_eq box30208_1_gram4_right_eq box30208_1_gram5_checked box30208_1_gram6_checked

private def box30208_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram3_right.bind (run row30208Orientation.signs 2 0x73967693))).map Grid.toRows)
private def box30208_1_gram7_run0 : Option (Grid 12) := box30208_1_gram7_run0Rows.map Grid.ofRows
private theorem box30208_1_gram7_run0_eq : (box30208_1_gram3_right.bind (run row30208Orientation.signs 2 0x73967693)) = box30208_1_gram7_run0 := by decide +kernel

private theorem box30208_1_gram7_run : box30208_1_gram3_right.bind (run row30208Orientation.signs 2 0x73967693) = box30208_1_gram7_run0 :=
  box30208_1_gram7_run0_eq

def box30208_1_gram7 : Tree 12 := .close 2 0x73967693
private theorem box30208_1_gram7_checked : box30208_1_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram7_run (by decide +kernel)

def box30208_1_gram3 : Tree 12 := .split 0 0x0 3 9 (-58121545247699) box30208_1_gram4 box30208_1_gram7
private theorem box30208_1_gram3_checked : box30208_1_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30208_1_gram3_run box30208_1_gram3_left_eq box30208_1_gram3_right_eq box30208_1_gram4_checked box30208_1_gram7_checked

def box30208_1_gram1 : Tree 12 := .split 16 0xa697768387ba21ba82b5b2a5ba94b498a198618498ba81b9a9b885948194a984 3 9 (-101562356265758) box30208_1_gram2 box30208_1_gram3
private theorem box30208_1_gram1_checked : box30208_1_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram1_run box30208_1_gram1_left_eq box30208_1_gram1_right_eq box30208_1_gram2_checked box30208_1_gram3_checked

private theorem box30208_1_gram8_run : box30208_1_gram0_right.bind (run row30208Orientation.signs 0 0x0) = box30208_1_gram0_right :=
  run_from_zero row30208Orientation.signs 0 box30208_1_gram0_right

private def box30208_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram0_right 0 0 3 9 (-76126136592584) false).map Grid.toRows)
private def box30208_1_gram8_left : Option (Grid 12) := box30208_1_gram8_leftRows.map Grid.ofRows
private theorem box30208_1_gram8_left_eq : splitChild? row30208Orientation.signs box30208_1_gram0_right 0 0 3 9 (-76126136592584) false = box30208_1_gram8_left := by decide +kernel

private def box30208_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram0_right 0 0 3 9 (-76126136592584) true).map Grid.toRows)
private def box30208_1_gram8_right : Option (Grid 12) := box30208_1_gram8_rightRows.map Grid.ofRows
private theorem box30208_1_gram8_right_eq : splitChild? row30208Orientation.signs box30208_1_gram0_right 0 0 3 9 (-76126136592584) true = box30208_1_gram8_right := by decide +kernel

private theorem box30208_1_gram9_run : box30208_1_gram8_left.bind (run row30208Orientation.signs 0 0x0) = box30208_1_gram8_left :=
  run_from_zero row30208Orientation.signs 0 box30208_1_gram8_left

private def box30208_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram8_left 0 0 8 9 (155534413047299) false).map Grid.toRows)
private def box30208_1_gram9_left : Option (Grid 12) := box30208_1_gram9_leftRows.map Grid.ofRows
private theorem box30208_1_gram9_left_eq : splitChild? row30208Orientation.signs box30208_1_gram8_left 0 0 8 9 (155534413047299) false = box30208_1_gram9_left := by decide +kernel

private def box30208_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram8_left 0 0 8 9 (155534413047299) true).map Grid.toRows)
private def box30208_1_gram9_right : Option (Grid 12) := box30208_1_gram9_rightRows.map Grid.ofRows
private theorem box30208_1_gram9_right_eq : splitChild? row30208Orientation.signs box30208_1_gram8_left 0 0 8 9 (155534413047299) true = box30208_1_gram9_right := by decide +kernel

private theorem box30208_1_gram10_run : box30208_1_gram9_left.bind (run row30208Orientation.signs 0 0x0) = box30208_1_gram9_left :=
  run_from_zero row30208Orientation.signs 0 box30208_1_gram9_left

private def box30208_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram9_left 0 0 3 9 (-106848837774056) false).map Grid.toRows)
private def box30208_1_gram10_left : Option (Grid 12) := box30208_1_gram10_leftRows.map Grid.ofRows
private theorem box30208_1_gram10_left_eq : splitChild? row30208Orientation.signs box30208_1_gram9_left 0 0 3 9 (-106848837774056) false = box30208_1_gram10_left := by decide +kernel

private def box30208_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram9_left 0 0 3 9 (-106848837774056) true).map Grid.toRows)
private def box30208_1_gram10_right : Option (Grid 12) := box30208_1_gram10_rightRows.map Grid.ofRows
private theorem box30208_1_gram10_right_eq : splitChild? row30208Orientation.signs box30208_1_gram9_left 0 0 3 9 (-106848837774056) true = box30208_1_gram10_right := by decide +kernel

private def box30208_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram10_left.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_1_gram11_run0 : Option (Grid 12) := box30208_1_gram11_run0Rows.map Grid.ofRows
private theorem box30208_1_gram11_run0_eq : (box30208_1_gram10_left.bind (run row30208Orientation.signs 1 0x9083)) = box30208_1_gram11_run0 := by decide +kernel

private theorem box30208_1_gram11_run : box30208_1_gram10_left.bind (run row30208Orientation.signs 1 0x9083) = box30208_1_gram11_run0 :=
  box30208_1_gram11_run0_eq

def box30208_1_gram11 : Tree 12 := .close 1 0x9083
private theorem box30208_1_gram11_checked : box30208_1_gram11.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box30208_1_gram11_run (by decide +kernel)

private def box30208_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram10_right.bind (run row30208Orientation.signs 4 0x9063608787937693))).map Grid.toRows)
private def box30208_1_gram12_run0 : Option (Grid 12) := box30208_1_gram12_run0Rows.map Grid.ofRows
private theorem box30208_1_gram12_run0_eq : (box30208_1_gram10_right.bind (run row30208Orientation.signs 4 0x9063608787937693)) = box30208_1_gram12_run0 := by decide +kernel

private theorem box30208_1_gram12_run : box30208_1_gram10_right.bind (run row30208Orientation.signs 4 0x9063608787937693) = box30208_1_gram12_run0 :=
  box30208_1_gram12_run0_eq

private def box30208_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram12_run0 0 0 8 9 (134308396891600) false).map Grid.toRows)
private def box30208_1_gram12_left : Option (Grid 12) := box30208_1_gram12_leftRows.map Grid.ofRows
private theorem box30208_1_gram12_left_eq : splitChild? row30208Orientation.signs box30208_1_gram12_run0 0 0 8 9 (134308396891600) false = box30208_1_gram12_left := by decide +kernel

private def box30208_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram12_run0 0 0 8 9 (134308396891600) true).map Grid.toRows)
private def box30208_1_gram12_right : Option (Grid 12) := box30208_1_gram12_rightRows.map Grid.ofRows
private theorem box30208_1_gram12_right_eq : splitChild? row30208Orientation.signs box30208_1_gram12_run0 0 0 8 9 (134308396891600) true = box30208_1_gram12_right := by decide +kernel

private def box30208_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram12_left.bind (run row30208Orientation.signs 9 0xa1b4a08381b9a9b8b498a697a397a9848093))).map Grid.toRows)
private def box30208_1_gram13_run0 : Option (Grid 12) := box30208_1_gram13_run0Rows.map Grid.ofRows
private theorem box30208_1_gram13_run0_eq : (box30208_1_gram12_left.bind (run row30208Orientation.signs 9 0xa1b4a08381b9a9b8b498a697a397a9848093)) = box30208_1_gram13_run0 := by decide +kernel

private theorem box30208_1_gram13_run : box30208_1_gram12_left.bind (run row30208Orientation.signs 9 0xa1b4a08381b9a9b8b498a697a397a9848093) = box30208_1_gram13_run0 :=
  box30208_1_gram13_run0_eq

private def box30208_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram13_run0 0 0 3 9 (-91487487183320) false).map Grid.toRows)
private def box30208_1_gram13_left : Option (Grid 12) := box30208_1_gram13_leftRows.map Grid.ofRows
private theorem box30208_1_gram13_left_eq : splitChild? row30208Orientation.signs box30208_1_gram13_run0 0 0 3 9 (-91487487183320) false = box30208_1_gram13_left := by decide +kernel

private def box30208_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram13_run0 0 0 3 9 (-91487487183320) true).map Grid.toRows)
private def box30208_1_gram13_right : Option (Grid 12) := box30208_1_gram13_rightRows.map Grid.ofRows
private theorem box30208_1_gram13_right_eq : splitChild? row30208Orientation.signs box30208_1_gram13_run0 0 0 3 9 (-91487487183320) true = box30208_1_gram13_right := by decide +kernel

private def box30208_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram13_left.bind (run row30208Orientation.signs 25 0xa062a6b1b691a041403131906130312032ba31ba21ba61b9b3984398a3974097ba87b687a687608774868793769390839063))).map Grid.toRows)
private def box30208_1_gram14_run0 : Option (Grid 12) := box30208_1_gram14_run0Rows.map Grid.ofRows
private theorem box30208_1_gram14_run0_eq : (box30208_1_gram13_left.bind (run row30208Orientation.signs 25 0xa062a6b1b691a041403131906130312032ba31ba21ba61b9b3984398a3974097ba87b687a687608774868793769390839063)) = box30208_1_gram14_run0 := by decide +kernel

private theorem box30208_1_gram14_run : box30208_1_gram13_left.bind (run row30208Orientation.signs 25 0xa062a6b1b691a041403131906130312032ba31ba21ba61b9b3984398a3974097ba87b687a687608774868793769390839063) = box30208_1_gram14_run0 :=
  box30208_1_gram14_run0_eq

def box30208_1_gram14 : Tree 12 := .close 25 0xa062a6b1b691a041403131906130312032ba31ba21ba61b9b3984398a3974097ba87b687a687608774868793769390839063
private theorem box30208_1_gram14_checked : box30208_1_gram14.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box30208_1_gram14_run (by decide +kernel)

private def box30208_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram13_right.bind (run row30208Orientation.signs 32 0xa861a641612061a821b7a697a18671868164a93260329230612072a821b772963296928671a461a4827082a6a186612074ba21ba74b8a697ba87608772968793769380939063))).map Grid.toRows)
private def box30208_1_gram15_run0 : Option (Grid 12) := box30208_1_gram15_run0Rows.map Grid.ofRows
private theorem box30208_1_gram15_run0_eq : (box30208_1_gram13_right.bind (run row30208Orientation.signs 32 0xa861a641612061a821b7a697a18671868164a93260329230612072a821b772963296928671a461a4827082a6a186612074ba21ba74b8a697ba87608772968793769380939063)) = box30208_1_gram15_run0 := by decide +kernel

private def box30208_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram15_run0.bind (run row30208Orientation.signs 3 0xa861a6416120))).map Grid.toRows)
private def box30208_1_gram15_run32 : Option (Grid 12) := box30208_1_gram15_run32Rows.map Grid.ofRows
private theorem box30208_1_gram15_run32_eq : (box30208_1_gram15_run0.bind (run row30208Orientation.signs 3 0xa861a6416120)) = box30208_1_gram15_run32 := by decide +kernel

private theorem box30208_1_gram15_run : box30208_1_gram13_right.bind (run row30208Orientation.signs 35 0xa861a641612061a821b7a697a18671868164a93260329230612072a821b772963296928671a461a4827082a6a186612074ba21ba74b8a697ba87608772968793769380939063) = box30208_1_gram15_run32 :=
  run_from_eq row30208Orientation.signs 32 3 0xa861a641612061a821b7a697a18671868164a93260329230612072a821b772963296928671a461a4827082a6a186612074ba21ba74b8a697ba87608772968793769380939063 box30208_1_gram15_run0_eq (box30208_1_gram15_run32_eq)

def box30208_1_gram15 : Tree 12 := .close 35 0xa861a641612061a821b7a697a18671868164a93260329230612072a821b772963296928671a461a4827082a6a186612074ba21ba74b8a697ba87608772968793769380939063
private theorem box30208_1_gram15_checked : box30208_1_gram15.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram15_run (by decide +kernel)

def box30208_1_gram13 : Tree 12 := .split 9 0xa1b4a08381b9a9b8b498a697a397a9848093 3 9 (-91487487183320) box30208_1_gram14 box30208_1_gram15
private theorem box30208_1_gram13_checked : box30208_1_gram13.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram13_run box30208_1_gram13_left_eq box30208_1_gram13_right_eq box30208_1_gram14_checked box30208_1_gram15_checked

private def box30208_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram12_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_1_gram16_run0 : Option (Grid 12) := box30208_1_gram16_run0Rows.map Grid.ofRows
private theorem box30208_1_gram16_run0_eq : (box30208_1_gram12_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_1_gram16_run0 := by decide +kernel

private theorem box30208_1_gram16_run : box30208_1_gram12_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_1_gram16_run0 :=
  box30208_1_gram16_run0_eq

def box30208_1_gram16 : Tree 12 := .close 1 0x9083
private theorem box30208_1_gram16_checked : box30208_1_gram16.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram16_run (by decide +kernel)

def box30208_1_gram12 : Tree 12 := .split 4 0x9063608787937693 8 9 (134308396891600) box30208_1_gram13 box30208_1_gram16
private theorem box30208_1_gram12_checked : box30208_1_gram12.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box30208_1_gram12_run box30208_1_gram12_left_eq box30208_1_gram12_right_eq box30208_1_gram13_checked box30208_1_gram16_checked

def box30208_1_gram10 : Tree 12 := .split 0 0x0 3 9 (-106848837774056) box30208_1_gram11 box30208_1_gram12
private theorem box30208_1_gram10_checked : box30208_1_gram10.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram10_run box30208_1_gram10_left_eq box30208_1_gram10_right_eq box30208_1_gram11_checked box30208_1_gram12_checked

private def box30208_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram9_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_1_gram17_run0 : Option (Grid 12) := box30208_1_gram17_run0Rows.map Grid.ofRows
private theorem box30208_1_gram17_run0_eq : (box30208_1_gram9_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_1_gram17_run0 := by decide +kernel

private theorem box30208_1_gram17_run : box30208_1_gram9_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_1_gram17_run0 :=
  box30208_1_gram17_run0_eq

def box30208_1_gram17 : Tree 12 := .close 1 0x9083
private theorem box30208_1_gram17_checked : box30208_1_gram17.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram17_run (by decide +kernel)

def box30208_1_gram9 : Tree 12 := .split 0 0x0 8 9 (155534413047299) box30208_1_gram10 box30208_1_gram17
private theorem box30208_1_gram9_checked : box30208_1_gram9.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram9_run box30208_1_gram9_left_eq box30208_1_gram9_right_eq box30208_1_gram10_checked box30208_1_gram17_checked

private def box30208_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram8_right.bind (run row30208Orientation.signs 1 0x7693))).map Grid.toRows)
private def box30208_1_gram18_run0 : Option (Grid 12) := box30208_1_gram18_run0Rows.map Grid.ofRows
private theorem box30208_1_gram18_run0_eq : (box30208_1_gram8_right.bind (run row30208Orientation.signs 1 0x7693)) = box30208_1_gram18_run0 := by decide +kernel

private theorem box30208_1_gram18_run : box30208_1_gram8_right.bind (run row30208Orientation.signs 1 0x7693) = box30208_1_gram18_run0 :=
  box30208_1_gram18_run0_eq

private def box30208_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram18_run0 0 0 8 9 (158804567844140) false).map Grid.toRows)
private def box30208_1_gram18_left : Option (Grid 12) := box30208_1_gram18_leftRows.map Grid.ofRows
private theorem box30208_1_gram18_left_eq : splitChild? row30208Orientation.signs box30208_1_gram18_run0 0 0 8 9 (158804567844140) false = box30208_1_gram18_left := by decide +kernel

private def box30208_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram18_run0 0 0 8 9 (158804567844140) true).map Grid.toRows)
private def box30208_1_gram18_right : Option (Grid 12) := box30208_1_gram18_rightRows.map Grid.ofRows
private theorem box30208_1_gram18_right_eq : splitChild? row30208Orientation.signs box30208_1_gram18_run0 0 0 8 9 (158804567844140) true = box30208_1_gram18_right := by decide +kernel

private theorem box30208_1_gram19_run : box30208_1_gram18_left.bind (run row30208Orientation.signs 0 0x0) = box30208_1_gram18_left :=
  run_from_zero row30208Orientation.signs 0 box30208_1_gram18_left

private def box30208_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram18_left 0 0 3 9 (-47252708466946) false).map Grid.toRows)
private def box30208_1_gram19_left : Option (Grid 12) := box30208_1_gram19_leftRows.map Grid.ofRows
private theorem box30208_1_gram19_left_eq : splitChild? row30208Orientation.signs box30208_1_gram18_left 0 0 3 9 (-47252708466946) false = box30208_1_gram19_left := by decide +kernel

private def box30208_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram18_left 0 0 3 9 (-47252708466946) true).map Grid.toRows)
private def box30208_1_gram19_right : Option (Grid 12) := box30208_1_gram19_rightRows.map Grid.ofRows
private theorem box30208_1_gram19_right_eq : splitChild? row30208Orientation.signs box30208_1_gram18_left 0 0 3 9 (-47252708466946) true = box30208_1_gram19_right := by decide +kernel

private def box30208_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram19_left.bind (run row30208Orientation.signs 5 0x75baba87729687937693))).map Grid.toRows)
private def box30208_1_gram20_run0 : Option (Grid 12) := box30208_1_gram20_run0Rows.map Grid.ofRows
private theorem box30208_1_gram20_run0_eq : (box30208_1_gram19_left.bind (run row30208Orientation.signs 5 0x75baba87729687937693)) = box30208_1_gram20_run0 := by decide +kernel

private theorem box30208_1_gram20_run : box30208_1_gram19_left.bind (run row30208Orientation.signs 5 0x75baba87729687937693) = box30208_1_gram20_run0 :=
  box30208_1_gram20_run0_eq

private def box30208_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram20_run0 0 0 8 9 (135943474290020) false).map Grid.toRows)
private def box30208_1_gram20_left : Option (Grid 12) := box30208_1_gram20_leftRows.map Grid.ofRows
private theorem box30208_1_gram20_left_eq : splitChild? row30208Orientation.signs box30208_1_gram20_run0 0 0 8 9 (135943474290020) false = box30208_1_gram20_left := by decide +kernel

private def box30208_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram20_run0 0 0 8 9 (135943474290020) true).map Grid.toRows)
private def box30208_1_gram20_right : Option (Grid 12) := box30208_1_gram20_rightRows.map Grid.ofRows
private theorem box30208_1_gram20_right_eq : splitChild? row30208Orientation.signs box30208_1_gram20_run0 0 0 8 9 (135943474290020) true = box30208_1_gram20_right := by decide +kernel

private def box30208_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram20_left.bind (run row30208Orientation.signs 9 0x928682a6a69771a5a1b481b9a9b8b498a984))).map Grid.toRows)
private def box30208_1_gram21_run0 : Option (Grid 12) := box30208_1_gram21_run0Rows.map Grid.ofRows
private theorem box30208_1_gram21_run0_eq : (box30208_1_gram20_left.bind (run row30208Orientation.signs 9 0x928682a6a69771a5a1b481b9a9b8b498a984)) = box30208_1_gram21_run0 := by decide +kernel

private theorem box30208_1_gram21_run : box30208_1_gram20_left.bind (run row30208Orientation.signs 9 0x928682a6a69771a5a1b481b9a9b8b498a984) = box30208_1_gram21_run0 :=
  box30208_1_gram21_run0_eq

private def box30208_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram21_run0 0 0 3 9 (-61689422529765) false).map Grid.toRows)
private def box30208_1_gram21_left : Option (Grid 12) := box30208_1_gram21_leftRows.map Grid.ofRows
private theorem box30208_1_gram21_left_eq : splitChild? row30208Orientation.signs box30208_1_gram21_run0 0 0 3 9 (-61689422529765) false = box30208_1_gram21_left := by decide +kernel

private def box30208_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_1_gram21_run0 0 0 3 9 (-61689422529765) true).map Grid.toRows)
private def box30208_1_gram21_right : Option (Grid 12) := box30208_1_gram21_rightRows.map Grid.ofRows
private theorem box30208_1_gram21_right_eq : splitChild? row30208Orientation.signs box30208_1_gram21_run0 0 0 3 9 (-61689422529765) true = box30208_1_gram21_right := by decide +kernel

private def box30208_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram21_left.bind (run row30208Orientation.signs 32 0x613031ba3196a37661a4a641612021b7319771a461a47491a681712021b7a186718681646120b2a561a4603274b8b39821b7a697ba87a3877296329687937693))).map Grid.toRows)
private def box30208_1_gram22_run0 : Option (Grid 12) := box30208_1_gram22_run0Rows.map Grid.ofRows
private theorem box30208_1_gram22_run0_eq : (box30208_1_gram21_left.bind (run row30208Orientation.signs 32 0x613031ba3196a37661a4a641612021b7319771a461a47491a681712021b7a186718681646120b2a561a4603274b8b39821b7a697ba87a3877296329687937693)) = box30208_1_gram22_run0 := by decide +kernel

private theorem box30208_1_gram22_run : box30208_1_gram21_left.bind (run row30208Orientation.signs 32 0x613031ba3196a37661a4a641612021b7319771a461a47491a681712021b7a186718681646120b2a561a4603274b8b39821b7a697ba87a3877296329687937693) = box30208_1_gram22_run0 :=
  box30208_1_gram22_run0_eq

def box30208_1_gram22 : Tree 12 := .close 32 0x613031ba3196a37661a4a641612021b7319771a461a47491a681712021b7a186718681646120b2a561a4603274b8b39821b7a697ba87a3877296329687937693
private theorem box30208_1_gram22_checked : box30208_1_gram22.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box30208_1_gram22_run (by decide +kernel)

private def box30208_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram21_right.bind (run row30208Orientation.signs 20 0x613061973197937671a4769360327491712021b7a19771a47491712074b821b77296329693767693))).map Grid.toRows)
private def box30208_1_gram23_run0 : Option (Grid 12) := box30208_1_gram23_run0Rows.map Grid.ofRows
private theorem box30208_1_gram23_run0_eq : (box30208_1_gram21_right.bind (run row30208Orientation.signs 20 0x613061973197937671a4769360327491712021b7a19771a47491712074b821b77296329693767693)) = box30208_1_gram23_run0 := by decide +kernel

private theorem box30208_1_gram23_run : box30208_1_gram21_right.bind (run row30208Orientation.signs 20 0x613061973197937671a4769360327491712021b7a19771a47491712074b821b77296329693767693) = box30208_1_gram23_run0 :=
  box30208_1_gram23_run0_eq

def box30208_1_gram23 : Tree 12 := .close 20 0x613061973197937671a4769360327491712021b7a19771a47491712074b821b77296329693767693
private theorem box30208_1_gram23_checked : box30208_1_gram23.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram23_run (by decide +kernel)

def box30208_1_gram21 : Tree 12 := .split 9 0x928682a6a69771a5a1b481b9a9b8b498a984 3 9 (-61689422529765) box30208_1_gram22 box30208_1_gram23
private theorem box30208_1_gram21_checked : box30208_1_gram21.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram21_run box30208_1_gram21_left_eq box30208_1_gram21_right_eq box30208_1_gram22_checked box30208_1_gram23_checked

private def box30208_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram20_right.bind (run row30208Orientation.signs 32 0xb764b6a274a2ba72a6b1b69174917120612042b9b2a872a821b7b2a772969286428671a49184827081b972a8608782a682b5a1b5b2a5a8949184807381b974b8b498a697ba87a98774868793))).map Grid.toRows)
private def box30208_1_gram24_run0 : Option (Grid 12) := box30208_1_gram24_run0Rows.map Grid.ofRows
private theorem box30208_1_gram24_run0_eq : (box30208_1_gram20_right.bind (run row30208Orientation.signs 32 0xb764b6a274a2ba72a6b1b69174917120612042b9b2a872a821b7b2a772969286428671a49184827081b972a8608782a682b5a1b5b2a5a8949184807381b974b8b498a697ba87a98774868793)) = box30208_1_gram24_run0 := by decide +kernel

private def box30208_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram24_run0.bind (run row30208Orientation.signs 6 0xb764b6a274a2ba72a6b1b691))).map Grid.toRows)
private def box30208_1_gram24_run32 : Option (Grid 12) := box30208_1_gram24_run32Rows.map Grid.ofRows
private theorem box30208_1_gram24_run32_eq : (box30208_1_gram24_run0.bind (run row30208Orientation.signs 6 0xb764b6a274a2ba72a6b1b691)) = box30208_1_gram24_run32 := by decide +kernel

private theorem box30208_1_gram24_run : box30208_1_gram20_right.bind (run row30208Orientation.signs 38 0xb764b6a274a2ba72a6b1b69174917120612042b9b2a872a821b7b2a772969286428671a49184827081b972a8608782a682b5a1b5b2a5a8949184807381b974b8b498a697ba87a98774868793) = box30208_1_gram24_run32 :=
  run_from_eq row30208Orientation.signs 32 6 0xb764b6a274a2ba72a6b1b69174917120612042b9b2a872a821b7b2a772969286428671a49184827081b972a8608782a682b5a1b5b2a5a8949184807381b974b8b498a697ba87a98774868793 box30208_1_gram24_run0_eq (box30208_1_gram24_run32_eq)

def box30208_1_gram24 : Tree 12 := .close 38 0xb764b6a274a2ba72a6b1b69174917120612042b9b2a872a821b7b2a772969286428671a49184827081b972a8608782a682b5a1b5b2a5a8949184807381b974b8b498a697ba87a98774868793
private theorem box30208_1_gram24_checked : box30208_1_gram24.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram24_run (by decide +kernel)

def box30208_1_gram20 : Tree 12 := .split 5 0x75baba87729687937693 8 9 (135943474290020) box30208_1_gram21 box30208_1_gram24
private theorem box30208_1_gram20_checked : box30208_1_gram20.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram20_run box30208_1_gram20_left_eq box30208_1_gram20_right_eq box30208_1_gram21_checked box30208_1_gram24_checked

private def box30208_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram19_right.bind (run row30208Orientation.signs 1 0x9763))).map Grid.toRows)
private def box30208_1_gram25_run0 : Option (Grid 12) := box30208_1_gram25_run0Rows.map Grid.ofRows
private theorem box30208_1_gram25_run0_eq : (box30208_1_gram19_right.bind (run row30208Orientation.signs 1 0x9763)) = box30208_1_gram25_run0 := by decide +kernel

private theorem box30208_1_gram25_run : box30208_1_gram19_right.bind (run row30208Orientation.signs 1 0x9763) = box30208_1_gram25_run0 :=
  box30208_1_gram25_run0_eq

def box30208_1_gram25 : Tree 12 := .close 1 0x9763
private theorem box30208_1_gram25_checked : box30208_1_gram25.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram25_run (by decide +kernel)

def box30208_1_gram19 : Tree 12 := .split 0 0x0 3 9 (-47252708466946) box30208_1_gram20 box30208_1_gram25
private theorem box30208_1_gram19_checked : box30208_1_gram19.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box30208_1_gram19_run box30208_1_gram19_left_eq box30208_1_gram19_right_eq box30208_1_gram20_checked box30208_1_gram25_checked

private def box30208_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_1_gram18_right.bind (run row30208Orientation.signs 3 0x309893767698))).map Grid.toRows)
private def box30208_1_gram26_run0 : Option (Grid 12) := box30208_1_gram26_run0Rows.map Grid.ofRows
private theorem box30208_1_gram26_run0_eq : (box30208_1_gram18_right.bind (run row30208Orientation.signs 3 0x309893767698)) = box30208_1_gram26_run0 := by decide +kernel

private theorem box30208_1_gram26_run : box30208_1_gram18_right.bind (run row30208Orientation.signs 3 0x309893767698) = box30208_1_gram26_run0 :=
  box30208_1_gram26_run0_eq

def box30208_1_gram26 : Tree 12 := .close 3 0x309893767698
private theorem box30208_1_gram26_checked : box30208_1_gram26.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box30208_1_gram26_run (by decide +kernel)

def box30208_1_gram18 : Tree 12 := .split 1 0x7693 8 9 (158804567844140) box30208_1_gram19 box30208_1_gram26
private theorem box30208_1_gram18_checked : box30208_1_gram18.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box30208_1_gram18_run box30208_1_gram18_left_eq box30208_1_gram18_right_eq box30208_1_gram19_checked box30208_1_gram26_checked

def box30208_1_gram8 : Tree 12 := .split 0 0x0 3 9 (-76126136592584) box30208_1_gram9 box30208_1_gram18
private theorem box30208_1_gram8_checked : box30208_1_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_1_gram8_run box30208_1_gram8_left_eq box30208_1_gram8_right_eq box30208_1_gram9_checked box30208_1_gram18_checked

def box30208_1_gram0 : Tree 12 := .split 8 0x71b582a585b775a885b76194a68393b1 8 9 (113082380735901) box30208_1_gram1 box30208_1_gram8
private theorem box30208_1_gram0_checked : box30208_1_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_1_start = true :=
  Tree.checkToFrom_split_eq box30208_1_gram0_run box30208_1_gram0_left_eq box30208_1_gram0_right_eq box30208_1_gram1_checked box30208_1_gram8_checked

def box30208_1 : CoherenceTree 12 := .box box30208_1_gram0

theorem box30208_1_checked : box30208_1.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30208_1_gram0)
    box30208_1_start_eq box30208_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
