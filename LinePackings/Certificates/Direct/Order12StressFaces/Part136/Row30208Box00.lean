module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30208_0_start : Option (Grid 12) := box30208_0_startRows.map Grid.ofRows
private theorem box30208_0_start_eq : (some (angleStart row30208Pattern row30208Cuts (203787883138514, 204157319045446))) = box30208_0_start := by decide +kernel

private def box30208_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_start.bind (run row30208Orientation.signs 8 0x71b582a585b775a885b76194a68393b1))).map Grid.toRows)
private def box30208_0_gram0_run0 : Option (Grid 12) := box30208_0_gram0_run0Rows.map Grid.ofRows
private theorem box30208_0_gram0_run0_eq : (box30208_0_start.bind (run row30208Orientation.signs 8 0x71b582a585b775a885b76194a68393b1)) = box30208_0_gram0_run0 := by decide +kernel

private theorem box30208_0_gram0_run : box30208_0_start.bind (run row30208Orientation.signs 8 0x71b582a585b775a885b76194a68393b1) = box30208_0_gram0_run0 :=
  box30208_0_gram0_run0_eq

private def box30208_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram0_run0 0 0 8 9 (111974406308859) false).map Grid.toRows)
private def box30208_0_gram0_left : Option (Grid 12) := box30208_0_gram0_leftRows.map Grid.ofRows
private theorem box30208_0_gram0_left_eq : splitChild? row30208Orientation.signs box30208_0_gram0_run0 0 0 8 9 (111974406308859) false = box30208_0_gram0_left := by decide +kernel

private def box30208_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram0_run0 0 0 8 9 (111974406308859) true).map Grid.toRows)
private def box30208_0_gram0_right : Option (Grid 12) := box30208_0_gram0_rightRows.map Grid.ofRows
private theorem box30208_0_gram0_right_eq : splitChild? row30208Orientation.signs box30208_0_gram0_run0 0 0 8 9 (111974406308859) true = box30208_0_gram0_right := by decide +kernel

private def box30208_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram0_left.bind (run row30208Orientation.signs 14 0xa697768387ba21baba94b498a198618498ba81b9a9b885948194a984))).map Grid.toRows)
private def box30208_0_gram1_run0 : Option (Grid 12) := box30208_0_gram1_run0Rows.map Grid.ofRows
private theorem box30208_0_gram1_run0_eq : (box30208_0_gram0_left.bind (run row30208Orientation.signs 14 0xa697768387ba21baba94b498a198618498ba81b9a9b885948194a984)) = box30208_0_gram1_run0 := by decide +kernel

private theorem box30208_0_gram1_run : box30208_0_gram0_left.bind (run row30208Orientation.signs 14 0xa697768387ba21baba94b498a198618498ba81b9a9b885948194a984) = box30208_0_gram1_run0 :=
  box30208_0_gram1_run0_eq

private def box30208_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram1_run0 0 0 3 9 (-101799899968147) false).map Grid.toRows)
private def box30208_0_gram1_left : Option (Grid 12) := box30208_0_gram1_leftRows.map Grid.ofRows
private theorem box30208_0_gram1_left_eq : splitChild? row30208Orientation.signs box30208_0_gram1_run0 0 0 3 9 (-101799899968147) false = box30208_0_gram1_left := by decide +kernel

private def box30208_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram1_run0 0 0 3 9 (-101799899968147) true).map Grid.toRows)
private def box30208_0_gram1_right : Option (Grid 12) := box30208_0_gram1_rightRows.map Grid.ofRows
private theorem box30208_0_gram1_right_eq : splitChild? row30208Orientation.signs box30208_0_gram1_run0 0 0 3 9 (-101799899968147) true = box30208_0_gram1_right := by decide +kernel

private def box30208_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram1_left.bind (run row30208Orientation.signs 32 0xba31a321316061302130312032ba31ba21b992a8a1986198ba87816487b3b2a382a39263b3a260326120329660322130321032ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391))).map Grid.toRows)
private def box30208_0_gram2_run0 : Option (Grid 12) := box30208_0_gram2_run0Rows.map Grid.ofRows
private theorem box30208_0_gram2_run0_eq : (box30208_0_gram1_left.bind (run row30208Orientation.signs 32 0xba31a321316061302130312032ba31ba21b992a8a1986198ba87816487b3b2a382a39263b3a260326120329660322130321032ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391)) = box30208_0_gram2_run0 := by decide +kernel

private def box30208_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram2_run0.bind (run row30208Orientation.signs 6 0xba31a3213160613021303120))).map Grid.toRows)
private def box30208_0_gram2_run32 : Option (Grid 12) := box30208_0_gram2_run32Rows.map Grid.ofRows
private theorem box30208_0_gram2_run32_eq : (box30208_0_gram2_run0.bind (run row30208Orientation.signs 6 0xba31a3213160613021303120)) = box30208_0_gram2_run32 := by decide +kernel

private theorem box30208_0_gram2_run : box30208_0_gram1_left.bind (run row30208Orientation.signs 38 0xba31a321316061302130312032ba31ba21b992a8a1986198ba87816487b3b2a382a39263b3a260326120329660322130321032ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391) = box30208_0_gram2_run32 :=
  run_from_eq row30208Orientation.signs 32 6 0xba31a321316061302130312032ba31ba21b992a8a1986198ba87816487b3b2a382a39263b3a260326120329660322130321032ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391 box30208_0_gram2_run0_eq (box30208_0_gram2_run32_eq)

def box30208_0_gram2 : Tree 12 := .close 38 0xba31a321316061302130312032ba31ba21b992a8a1986198ba87816487b3b2a382a39263b3a260326120329660322130321032ba31ba92a882a682b5b2a382a3b391321032ba31baa397b391
private theorem box30208_0_gram2_checked : box30208_0_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_0_gram2_run (by decide +kernel)

private theorem box30208_0_gram3_run : box30208_0_gram1_right.bind (run row30208Orientation.signs 0 0x0) = box30208_0_gram1_right :=
  run_from_zero row30208Orientation.signs 0 box30208_0_gram1_right

private def box30208_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram1_right 0 0 3 9 (-57704889021029) false).map Grid.toRows)
private def box30208_0_gram3_left : Option (Grid 12) := box30208_0_gram3_leftRows.map Grid.ofRows
private theorem box30208_0_gram3_left_eq : splitChild? row30208Orientation.signs box30208_0_gram1_right 0 0 3 9 (-57704889021029) false = box30208_0_gram3_left := by decide +kernel

private def box30208_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram1_right 0 0 3 9 (-57704889021029) true).map Grid.toRows)
private def box30208_0_gram3_right : Option (Grid 12) := box30208_0_gram3_rightRows.map Grid.ofRows
private theorem box30208_0_gram3_right_eq : splitChild? row30208Orientation.signs box30208_0_gram1_right 0 0 3 9 (-57704889021029) true = box30208_0_gram3_right := by decide +kernel

private def box30208_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram3_left.bind (run row30208Orientation.signs 1 0xa397))).map Grid.toRows)
private def box30208_0_gram4_run0 : Option (Grid 12) := box30208_0_gram4_run0Rows.map Grid.ofRows
private theorem box30208_0_gram4_run0_eq : (box30208_0_gram3_left.bind (run row30208Orientation.signs 1 0xa397)) = box30208_0_gram4_run0 := by decide +kernel

private theorem box30208_0_gram4_run : box30208_0_gram3_left.bind (run row30208Orientation.signs 1 0xa397) = box30208_0_gram4_run0 :=
  box30208_0_gram4_run0_eq

private def box30208_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram4_run0 0 0 8 9 (74081279473871) false).map Grid.toRows)
private def box30208_0_gram4_left : Option (Grid 12) := box30208_0_gram4_leftRows.map Grid.ofRows
private theorem box30208_0_gram4_left_eq : splitChild? row30208Orientation.signs box30208_0_gram4_run0 0 0 8 9 (74081279473871) false = box30208_0_gram4_left := by decide +kernel

private def box30208_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram4_run0 0 0 8 9 (74081279473871) true).map Grid.toRows)
private def box30208_0_gram4_right : Option (Grid 12) := box30208_0_gram4_rightRows.map Grid.ofRows
private theorem box30208_0_gram4_right_eq : splitChild? row30208Orientation.signs box30208_0_gram4_run0 0 0 8 9 (74081279473871) true = box30208_0_gram4_right := by decide +kernel

private def box30208_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram4_left.bind (run row30208Orientation.signs 12 0x6130312032ba31ba21bab3a8ba986198a39760878194a984))).map Grid.toRows)
private def box30208_0_gram5_run0 : Option (Grid 12) := box30208_0_gram5_run0Rows.map Grid.ofRows
private theorem box30208_0_gram5_run0_eq : (box30208_0_gram4_left.bind (run row30208Orientation.signs 12 0x6130312032ba31ba21bab3a8ba986198a39760878194a984)) = box30208_0_gram5_run0 := by decide +kernel

private theorem box30208_0_gram5_run : box30208_0_gram4_left.bind (run row30208Orientation.signs 12 0x6130312032ba31ba21bab3a8ba986198a39760878194a984) = box30208_0_gram5_run0 :=
  box30208_0_gram5_run0_eq

def box30208_0_gram5 : Tree 12 := .close 12 0x6130312032ba31ba21bab3a8ba986198a39760878194a984
private theorem box30208_0_gram5_checked : box30208_0_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30208_0_gram5_run (by decide +kernel)

private def box30208_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram4_right.bind (run row30208Orientation.signs 8 0x71a487ba74ba82b5b2a5a1b4ba94b498))).map Grid.toRows)
private def box30208_0_gram6_run0 : Option (Grid 12) := box30208_0_gram6_run0Rows.map Grid.ofRows
private theorem box30208_0_gram6_run0_eq : (box30208_0_gram4_right.bind (run row30208Orientation.signs 8 0x71a487ba74ba82b5b2a5a1b4ba94b498)) = box30208_0_gram6_run0 := by decide +kernel

private theorem box30208_0_gram6_run : box30208_0_gram4_right.bind (run row30208Orientation.signs 8 0x71a487ba74ba82b5b2a5a1b4ba94b498) = box30208_0_gram6_run0 :=
  box30208_0_gram6_run0_eq

private def box30208_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram6_run0 0 0 3 9 (-79752394494588) false).map Grid.toRows)
private def box30208_0_gram6_left : Option (Grid 12) := box30208_0_gram6_leftRows.map Grid.ofRows
private theorem box30208_0_gram6_left_eq : splitChild? row30208Orientation.signs box30208_0_gram6_run0 0 0 3 9 (-79752394494588) false = box30208_0_gram6_left := by decide +kernel

private def box30208_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram6_run0 0 0 3 9 (-79752394494588) true).map Grid.toRows)
private def box30208_0_gram6_right : Option (Grid 12) := box30208_0_gram6_rightRows.map Grid.ofRows
private theorem box30208_0_gram6_right_eq : splitChild? row30208Orientation.signs box30208_0_gram6_run0 0 0 3 9 (-79752394494588) true = box30208_0_gram6_right := by decide +kernel

private def box30208_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram6_left.bind (run row30208Orientation.signs 32 0x93213190217092302130312032ba71ba31ba21baa39772963296a186ba9492a39063a9326032b3919230612021b77296329692a882a69063a697a39760877693))).map Grid.toRows)
private def box30208_0_gram7_run0 : Option (Grid 12) := box30208_0_gram7_run0Rows.map Grid.ofRows
private theorem box30208_0_gram7_run0_eq : (box30208_0_gram6_left.bind (run row30208Orientation.signs 32 0x93213190217092302130312032ba71ba31ba21baa39772963296a186ba9492a39063a9326032b3919230612021b77296329692a882a69063a697a39760877693)) = box30208_0_gram7_run0 := by decide +kernel

private theorem box30208_0_gram7_run : box30208_0_gram6_left.bind (run row30208Orientation.signs 32 0x93213190217092302130312032ba71ba31ba21baa39772963296a186ba9492a39063a9326032b3919230612021b77296329692a882a69063a697a39760877693) = box30208_0_gram7_run0 :=
  box30208_0_gram7_run0_eq

def box30208_0_gram7 : Tree 12 := .close 32 0x93213190217092302130312032ba71ba31ba21baa39772963296a186ba9492a39063a9326032b3919230612021b77296329692a882a69063a697a39760877693
private theorem box30208_0_gram7_checked : box30208_0_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box30208_0_gram7_run (by decide +kernel)

private def box30208_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram6_right.bind (run row30208Orientation.signs 18 0x8196918691a4a1648164a962a6b1b6916120603221b732a67296329692a882a6a6977693))).map Grid.toRows)
private def box30208_0_gram8_run0 : Option (Grid 12) := box30208_0_gram8_run0Rows.map Grid.ofRows
private theorem box30208_0_gram8_run0_eq : (box30208_0_gram6_right.bind (run row30208Orientation.signs 18 0x8196918691a4a1648164a962a6b1b6916120603221b732a67296329692a882a6a6977693)) = box30208_0_gram8_run0 := by decide +kernel

private theorem box30208_0_gram8_run : box30208_0_gram6_right.bind (run row30208Orientation.signs 18 0x8196918691a4a1648164a962a6b1b6916120603221b732a67296329692a882a6a6977693) = box30208_0_gram8_run0 :=
  box30208_0_gram8_run0_eq

def box30208_0_gram8 : Tree 12 := .close 18 0x8196918691a4a1648164a962a6b1b6916120603221b732a67296329692a882a6a6977693
private theorem box30208_0_gram8_checked : box30208_0_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram8_run (by decide +kernel)

def box30208_0_gram6 : Tree 12 := .split 8 0x71a487ba74ba82b5b2a5a1b4ba94b498 3 9 (-79752394494588) box30208_0_gram7 box30208_0_gram8
private theorem box30208_0_gram6_checked : box30208_0_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box30208_0_gram6_run box30208_0_gram6_left_eq box30208_0_gram6_right_eq box30208_0_gram7_checked box30208_0_gram8_checked

def box30208_0_gram4 : Tree 12 := .split 1 0xa397 8 9 (74081279473871) box30208_0_gram5 box30208_0_gram6
private theorem box30208_0_gram4_checked : box30208_0_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram4_run box30208_0_gram4_left_eq box30208_0_gram4_right_eq box30208_0_gram5_checked box30208_0_gram6_checked

private def box30208_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram3_right.bind (run row30208Orientation.signs 2 0x73967693))).map Grid.toRows)
private def box30208_0_gram9_run0 : Option (Grid 12) := box30208_0_gram9_run0Rows.map Grid.ofRows
private theorem box30208_0_gram9_run0_eq : (box30208_0_gram3_right.bind (run row30208Orientation.signs 2 0x73967693)) = box30208_0_gram9_run0 := by decide +kernel

private theorem box30208_0_gram9_run : box30208_0_gram3_right.bind (run row30208Orientation.signs 2 0x73967693) = box30208_0_gram9_run0 :=
  box30208_0_gram9_run0_eq

def box30208_0_gram9 : Tree 12 := .close 2 0x73967693
private theorem box30208_0_gram9_checked : box30208_0_gram9.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram9_run (by decide +kernel)

def box30208_0_gram3 : Tree 12 := .split 0 0x0 3 9 (-57704889021029) box30208_0_gram4 box30208_0_gram9
private theorem box30208_0_gram3_checked : box30208_0_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30208_0_gram3_run box30208_0_gram3_left_eq box30208_0_gram3_right_eq box30208_0_gram4_checked box30208_0_gram9_checked

def box30208_0_gram1 : Tree 12 := .split 14 0xa697768387ba21baba94b498a198618498ba81b9a9b885948194a984 3 9 (-101799899968147) box30208_0_gram2 box30208_0_gram3
private theorem box30208_0_gram1_checked : box30208_0_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram1_run box30208_0_gram1_left_eq box30208_0_gram1_right_eq box30208_0_gram2_checked box30208_0_gram3_checked

private theorem box30208_0_gram10_run : box30208_0_gram0_right.bind (run row30208Orientation.signs 0 0x0) = box30208_0_gram0_right :=
  run_from_zero row30208Orientation.signs 0 box30208_0_gram0_right

private def box30208_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram0_right 0 0 3 9 (-76222131111445) false).map Grid.toRows)
private def box30208_0_gram10_left : Option (Grid 12) := box30208_0_gram10_leftRows.map Grid.ofRows
private theorem box30208_0_gram10_left_eq : splitChild? row30208Orientation.signs box30208_0_gram0_right 0 0 3 9 (-76222131111445) false = box30208_0_gram10_left := by decide +kernel

private def box30208_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram0_right 0 0 3 9 (-76222131111445) true).map Grid.toRows)
private def box30208_0_gram10_right : Option (Grid 12) := box30208_0_gram10_rightRows.map Grid.ofRows
private theorem box30208_0_gram10_right_eq : splitChild? row30208Orientation.signs box30208_0_gram0_right 0 0 3 9 (-76222131111445) true = box30208_0_gram10_right := by decide +kernel

private theorem box30208_0_gram11_run : box30208_0_gram10_left.bind (run row30208Orientation.signs 0 0x0) = box30208_0_gram10_left :=
  run_from_zero row30208Orientation.signs 0 box30208_0_gram10_left

private def box30208_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram10_left 0 0 8 9 (155033983877548) false).map Grid.toRows)
private def box30208_0_gram11_left : Option (Grid 12) := box30208_0_gram11_leftRows.map Grid.ofRows
private theorem box30208_0_gram11_left_eq : splitChild? row30208Orientation.signs box30208_0_gram10_left 0 0 8 9 (155033983877548) false = box30208_0_gram11_left := by decide +kernel

private def box30208_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram10_left 0 0 8 9 (155033983877548) true).map Grid.toRows)
private def box30208_0_gram11_right : Option (Grid 12) := box30208_0_gram11_rightRows.map Grid.ofRows
private theorem box30208_0_gram11_right_eq : splitChild? row30208Orientation.signs box30208_0_gram10_left 0 0 8 9 (155033983877548) true = box30208_0_gram11_right := by decide +kernel

private theorem box30208_0_gram12_run : box30208_0_gram11_left.bind (run row30208Orientation.signs 0 0x0) = box30208_0_gram11_left :=
  run_from_zero row30208Orientation.signs 0 box30208_0_gram11_left

private def box30208_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram11_left 0 0 3 9 (-107528257630213) false).map Grid.toRows)
private def box30208_0_gram12_left : Option (Grid 12) := box30208_0_gram12_leftRows.map Grid.ofRows
private theorem box30208_0_gram12_left_eq : splitChild? row30208Orientation.signs box30208_0_gram11_left 0 0 3 9 (-107528257630213) false = box30208_0_gram12_left := by decide +kernel

private def box30208_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram11_left 0 0 3 9 (-107528257630213) true).map Grid.toRows)
private def box30208_0_gram12_right : Option (Grid 12) := box30208_0_gram12_rightRows.map Grid.ofRows
private theorem box30208_0_gram12_right_eq : splitChild? row30208Orientation.signs box30208_0_gram11_left 0 0 3 9 (-107528257630213) true = box30208_0_gram12_right := by decide +kernel

private def box30208_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram12_left.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_0_gram13_run0 : Option (Grid 12) := box30208_0_gram13_run0Rows.map Grid.ofRows
private theorem box30208_0_gram13_run0_eq : (box30208_0_gram12_left.bind (run row30208Orientation.signs 1 0x9083)) = box30208_0_gram13_run0 := by decide +kernel

private theorem box30208_0_gram13_run : box30208_0_gram12_left.bind (run row30208Orientation.signs 1 0x9083) = box30208_0_gram13_run0 :=
  box30208_0_gram13_run0_eq

def box30208_0_gram13 : Tree 12 := .close 1 0x9083
private theorem box30208_0_gram13_checked : box30208_0_gram13.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box30208_0_gram13_run (by decide +kernel)

private def box30208_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram12_right.bind (run row30208Orientation.signs 1 0x7693))).map Grid.toRows)
private def box30208_0_gram14_run0 : Option (Grid 12) := box30208_0_gram14_run0Rows.map Grid.ofRows
private theorem box30208_0_gram14_run0_eq : (box30208_0_gram12_right.bind (run row30208Orientation.signs 1 0x7693)) = box30208_0_gram14_run0 := by decide +kernel

private theorem box30208_0_gram14_run : box30208_0_gram12_right.bind (run row30208Orientation.signs 1 0x7693) = box30208_0_gram14_run0 :=
  box30208_0_gram14_run0_eq

private def box30208_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram14_run0 0 0 8 9 (133504195093203) false).map Grid.toRows)
private def box30208_0_gram14_left : Option (Grid 12) := box30208_0_gram14_leftRows.map Grid.ofRows
private theorem box30208_0_gram14_left_eq : splitChild? row30208Orientation.signs box30208_0_gram14_run0 0 0 8 9 (133504195093203) false = box30208_0_gram14_left := by decide +kernel

private def box30208_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram14_run0 0 0 8 9 (133504195093203) true).map Grid.toRows)
private def box30208_0_gram14_right : Option (Grid 12) := box30208_0_gram14_rightRows.map Grid.ofRows
private theorem box30208_0_gram14_right_eq : splitChild? row30208Orientation.signs box30208_0_gram14_run0 0 0 8 9 (133504195093203) true = box30208_0_gram14_right := by decide +kernel

private def box30208_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram14_left.bind (run row30208Orientation.signs 7 0xa1b454b1a9b8b498a697a397a984))).map Grid.toRows)
private def box30208_0_gram15_run0 : Option (Grid 12) := box30208_0_gram15_run0Rows.map Grid.ofRows
private theorem box30208_0_gram15_run0_eq : (box30208_0_gram14_left.bind (run row30208Orientation.signs 7 0xa1b454b1a9b8b498a697a397a984)) = box30208_0_gram15_run0 := by decide +kernel

private theorem box30208_0_gram15_run : box30208_0_gram14_left.bind (run row30208Orientation.signs 7 0xa1b454b1a9b8b498a697a397a984) = box30208_0_gram15_run0 :=
  box30208_0_gram15_run0_eq

private def box30208_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram15_run0 0 0 3 9 (-91875194370829) false).map Grid.toRows)
private def box30208_0_gram15_left : Option (Grid 12) := box30208_0_gram15_leftRows.map Grid.ofRows
private theorem box30208_0_gram15_left_eq : splitChild? row30208Orientation.signs box30208_0_gram15_run0 0 0 3 9 (-91875194370829) false = box30208_0_gram15_left := by decide +kernel

private def box30208_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram15_run0 0 0 3 9 (-91875194370829) true).map Grid.toRows)
private def box30208_0_gram15_right : Option (Grid 12) := box30208_0_gram15_rightRows.map Grid.ofRows
private theorem box30208_0_gram15_right_eq : splitChild? row30208Orientation.signs box30208_0_gram15_run0 0 0 3 9 (-91875194370829) true = box30208_0_gram15_right := by decide +kernel

private def box30208_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram15_left.bind (run row30208Orientation.signs 18 0x51a4a164a6b1b6916130312032ba31ba21ba61b9b398a397ba87b687a687608787937693))).map Grid.toRows)
private def box30208_0_gram16_run0 : Option (Grid 12) := box30208_0_gram16_run0Rows.map Grid.ofRows
private theorem box30208_0_gram16_run0_eq : (box30208_0_gram15_left.bind (run row30208Orientation.signs 18 0x51a4a164a6b1b6916130312032ba31ba21ba61b9b398a397ba87b687a687608787937693)) = box30208_0_gram16_run0 := by decide +kernel

private theorem box30208_0_gram16_run : box30208_0_gram15_left.bind (run row30208Orientation.signs 18 0x51a4a164a6b1b6916130312032ba31ba21ba61b9b398a397ba87b687a687608787937693) = box30208_0_gram16_run0 :=
  box30208_0_gram16_run0_eq

def box30208_0_gram16 : Tree 12 := .close 18 0x51a4a164a6b1b6916130312032ba31ba21ba61b9b398a397ba87b687a687608787937693
private theorem box30208_0_gram16_checked : box30208_0_gram16.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box30208_0_gram16_run (by decide +kernel)

private def box30208_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram15_right.bind (run row30208Orientation.signs 32 0xa6b1b691a6416130312032ba31ba21b9b3a8b2a8a697a39782a661a4ba94a894a93260328270923072963296928682a6b2a580939063a697ba87608787937693))).map Grid.toRows)
private def box30208_0_gram17_run0 : Option (Grid 12) := box30208_0_gram17_run0Rows.map Grid.ofRows
private theorem box30208_0_gram17_run0_eq : (box30208_0_gram15_right.bind (run row30208Orientation.signs 32 0xa6b1b691a6416130312032ba31ba21b9b3a8b2a8a697a39782a661a4ba94a894a93260328270923072963296928682a6b2a580939063a697ba87608787937693)) = box30208_0_gram17_run0 := by decide +kernel

private theorem box30208_0_gram17_run : box30208_0_gram15_right.bind (run row30208Orientation.signs 32 0xa6b1b691a6416130312032ba31ba21b9b3a8b2a8a697a39782a661a4ba94a894a93260328270923072963296928682a6b2a580939063a697ba87608787937693) = box30208_0_gram17_run0 :=
  box30208_0_gram17_run0_eq

def box30208_0_gram17 : Tree 12 := .close 32 0xa6b1b691a6416130312032ba31ba21b9b3a8b2a8a697a39782a661a4ba94a894a93260328270923072963296928682a6b2a580939063a697ba87608787937693
private theorem box30208_0_gram17_checked : box30208_0_gram17.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram17_run (by decide +kernel)

def box30208_0_gram15 : Tree 12 := .split 7 0xa1b454b1a9b8b498a697a397a984 3 9 (-91875194370829) box30208_0_gram16 box30208_0_gram17
private theorem box30208_0_gram15_checked : box30208_0_gram15.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram15_run box30208_0_gram15_left_eq box30208_0_gram15_right_eq box30208_0_gram16_checked box30208_0_gram17_checked

private def box30208_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram14_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_0_gram18_run0 : Option (Grid 12) := box30208_0_gram18_run0Rows.map Grid.ofRows
private theorem box30208_0_gram18_run0_eq : (box30208_0_gram14_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_0_gram18_run0 := by decide +kernel

private theorem box30208_0_gram18_run : box30208_0_gram14_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_0_gram18_run0 :=
  box30208_0_gram18_run0_eq

def box30208_0_gram18 : Tree 12 := .close 1 0x9083
private theorem box30208_0_gram18_checked : box30208_0_gram18.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram18_run (by decide +kernel)

def box30208_0_gram14 : Tree 12 := .split 1 0x7693 8 9 (133504195093203) box30208_0_gram15 box30208_0_gram18
private theorem box30208_0_gram14_checked : box30208_0_gram14.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box30208_0_gram14_run box30208_0_gram14_left_eq box30208_0_gram14_right_eq box30208_0_gram15_checked box30208_0_gram18_checked

def box30208_0_gram12 : Tree 12 := .split 0 0x0 3 9 (-107528257630213) box30208_0_gram13 box30208_0_gram14
private theorem box30208_0_gram12_checked : box30208_0_gram12.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram12_run box30208_0_gram12_left_eq box30208_0_gram12_right_eq box30208_0_gram13_checked box30208_0_gram14_checked

private def box30208_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram11_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_0_gram19_run0 : Option (Grid 12) := box30208_0_gram19_run0Rows.map Grid.ofRows
private theorem box30208_0_gram19_run0_eq : (box30208_0_gram11_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_0_gram19_run0 := by decide +kernel

private theorem box30208_0_gram19_run : box30208_0_gram11_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_0_gram19_run0 :=
  box30208_0_gram19_run0_eq

def box30208_0_gram19 : Tree 12 := .close 1 0x9083
private theorem box30208_0_gram19_checked : box30208_0_gram19.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram19_run (by decide +kernel)

def box30208_0_gram11 : Tree 12 := .split 0 0x0 8 9 (155033983877548) box30208_0_gram12 box30208_0_gram19
private theorem box30208_0_gram11_checked : box30208_0_gram11.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram11_run box30208_0_gram11_left_eq box30208_0_gram11_right_eq box30208_0_gram12_checked box30208_0_gram19_checked

private def box30208_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram10_right.bind (run row30208Orientation.signs 1 0x7693))).map Grid.toRows)
private def box30208_0_gram20_run0 : Option (Grid 12) := box30208_0_gram20_run0Rows.map Grid.ofRows
private theorem box30208_0_gram20_run0_eq : (box30208_0_gram10_right.bind (run row30208Orientation.signs 1 0x7693)) = box30208_0_gram20_run0 := by decide +kernel

private theorem box30208_0_gram20_run : box30208_0_gram10_right.bind (run row30208Orientation.signs 1 0x7693) = box30208_0_gram20_run0 :=
  box30208_0_gram20_run0_eq

private def box30208_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram20_run0 0 0 8 9 (158065862677152) false).map Grid.toRows)
private def box30208_0_gram20_left : Option (Grid 12) := box30208_0_gram20_leftRows.map Grid.ofRows
private theorem box30208_0_gram20_left_eq : splitChild? row30208Orientation.signs box30208_0_gram20_run0 0 0 8 9 (158065862677152) false = box30208_0_gram20_left := by decide +kernel

private def box30208_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram20_run0 0 0 8 9 (158065862677152) true).map Grid.toRows)
private def box30208_0_gram20_right : Option (Grid 12) := box30208_0_gram20_rightRows.map Grid.ofRows
private theorem box30208_0_gram20_right_eq : splitChild? row30208Orientation.signs box30208_0_gram20_run0 0 0 8 9 (158065862677152) true = box30208_0_gram20_right := by decide +kernel

private theorem box30208_0_gram21_run : box30208_0_gram20_left.bind (run row30208Orientation.signs 0 0x0) = box30208_0_gram20_left :=
  run_from_zero row30208Orientation.signs 0 box30208_0_gram20_left

private def box30208_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram20_left 0 0 3 9 (-45865103900522) false).map Grid.toRows)
private def box30208_0_gram21_left : Option (Grid 12) := box30208_0_gram21_leftRows.map Grid.ofRows
private theorem box30208_0_gram21_left_eq : splitChild? row30208Orientation.signs box30208_0_gram20_left 0 0 3 9 (-45865103900522) false = box30208_0_gram21_left := by decide +kernel

private def box30208_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram20_left 0 0 3 9 (-45865103900522) true).map Grid.toRows)
private def box30208_0_gram21_right : Option (Grid 12) := box30208_0_gram21_rightRows.map Grid.ofRows
private theorem box30208_0_gram21_right_eq : splitChild? row30208Orientation.signs box30208_0_gram20_left 0 0 3 9 (-45865103900522) true = box30208_0_gram21_right := by decide +kernel

private theorem box30208_0_gram22_run : box30208_0_gram21_left.bind (run row30208Orientation.signs 0 0x0) = box30208_0_gram21_left :=
  run_from_zero row30208Orientation.signs 0 box30208_0_gram21_left

private def box30208_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram21_left 0 0 8 9 (135020134493005) false).map Grid.toRows)
private def box30208_0_gram22_left : Option (Grid 12) := box30208_0_gram22_leftRows.map Grid.ofRows
private theorem box30208_0_gram22_left_eq : splitChild? row30208Orientation.signs box30208_0_gram21_left 0 0 8 9 (135020134493005) false = box30208_0_gram22_left := by decide +kernel

private def box30208_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram21_left 0 0 8 9 (135020134493005) true).map Grid.toRows)
private def box30208_0_gram22_right : Option (Grid 12) := box30208_0_gram22_rightRows.map Grid.ofRows
private theorem box30208_0_gram22_right_eq : splitChild? row30208Orientation.signs box30208_0_gram21_left 0 0 8 9 (135020134493005) true = box30208_0_gram22_right := by decide +kernel

private def box30208_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram22_left.bind (run row30208Orientation.signs 5 0xa1b474b9a9b8b498a984))).map Grid.toRows)
private def box30208_0_gram23_run0 : Option (Grid 12) := box30208_0_gram23_run0Rows.map Grid.ofRows
private theorem box30208_0_gram23_run0_eq : (box30208_0_gram22_left.bind (run row30208Orientation.signs 5 0xa1b474b9a9b8b498a984)) = box30208_0_gram23_run0 := by decide +kernel

private theorem box30208_0_gram23_run : box30208_0_gram22_left.bind (run row30208Orientation.signs 5 0xa1b474b9a9b8b498a984) = box30208_0_gram23_run0 :=
  box30208_0_gram23_run0_eq

private def box30208_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram23_run0 0 0 3 9 (-61043617505984) false).map Grid.toRows)
private def box30208_0_gram23_left : Option (Grid 12) := box30208_0_gram23_leftRows.map Grid.ofRows
private theorem box30208_0_gram23_left_eq : splitChild? row30208Orientation.signs box30208_0_gram23_run0 0 0 3 9 (-61043617505984) false = box30208_0_gram23_left := by decide +kernel

private def box30208_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram23_run0 0 0 3 9 (-61043617505984) true).map Grid.toRows)
private def box30208_0_gram23_right : Option (Grid 12) := box30208_0_gram23_rightRows.map Grid.ofRows
private theorem box30208_0_gram23_right_eq : splitChild? row30208Orientation.signs box30208_0_gram23_run0 0 0 3 9 (-61043617505984) true = box30208_0_gram23_right := by decide +kernel

private def box30208_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram23_left.bind (run row30208Orientation.signs 4 0x8073729687937693))).map Grid.toRows)
private def box30208_0_gram24_run0 : Option (Grid 12) := box30208_0_gram24_run0Rows.map Grid.ofRows
private theorem box30208_0_gram24_run0_eq : (box30208_0_gram23_left.bind (run row30208Orientation.signs 4 0x8073729687937693)) = box30208_0_gram24_run0 := by decide +kernel

private theorem box30208_0_gram24_run : box30208_0_gram23_left.bind (run row30208Orientation.signs 4 0x8073729687937693) = box30208_0_gram24_run0 :=
  box30208_0_gram24_run0_eq

private def box30208_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram24_run0 0 0 8 9 (123497270400932) false).map Grid.toRows)
private def box30208_0_gram24_left : Option (Grid 12) := box30208_0_gram24_leftRows.map Grid.ofRows
private theorem box30208_0_gram24_left_eq : splitChild? row30208Orientation.signs box30208_0_gram24_run0 0 0 8 9 (123497270400932) false = box30208_0_gram24_left := by decide +kernel

private def box30208_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_0_gram24_run0 0 0 8 9 (123497270400932) true).map Grid.toRows)
private def box30208_0_gram24_right : Option (Grid 12) := box30208_0_gram24_rightRows.map Grid.ofRows
private theorem box30208_0_gram24_right_eq : splitChild? row30208Orientation.signs box30208_0_gram24_run0 0 0 8 9 (123497270400932) true = box30208_0_gram24_right := by decide +kernel

private def box30208_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram24_left.bind (run row30208Orientation.signs 21 0x612061a4603264b9b69821b772963296928671a4b68474ba64b982a6a1b4ba94b68474b8b498a697a984))).map Grid.toRows)
private def box30208_0_gram25_run0 : Option (Grid 12) := box30208_0_gram25_run0Rows.map Grid.ofRows
private theorem box30208_0_gram25_run0_eq : (box30208_0_gram24_left.bind (run row30208Orientation.signs 21 0x612061a4603264b9b69821b772963296928671a4b68474ba64b982a6a1b4ba94b68474b8b498a697a984)) = box30208_0_gram25_run0 := by decide +kernel

private theorem box30208_0_gram25_run : box30208_0_gram24_left.bind (run row30208Orientation.signs 21 0x612061a4603264b9b69821b772963296928671a4b68474ba64b982a6a1b4ba94b68474b8b498a697a984) = box30208_0_gram25_run0 :=
  box30208_0_gram25_run0_eq

def box30208_0_gram25 : Tree 12 := .close 21 0x612061a4603264b9b69821b772963296928671a4b68474ba64b982a6a1b4ba94b68474b8b498a697a984
private theorem box30208_0_gram25_checked : box30208_0_gram25.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box30208_0_gram25_run (by decide +kernel)

private def box30208_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram24_right.bind (run row30208Orientation.signs 30 0x721021b771a4a15474915471712072a821b77296928671a49184827081b972a882a6a1b49184807354b1827075ba74b981b974b8b498a697a9878793))).map Grid.toRows)
private def box30208_0_gram26_run0 : Option (Grid 12) := box30208_0_gram26_run0Rows.map Grid.ofRows
private theorem box30208_0_gram26_run0_eq : (box30208_0_gram24_right.bind (run row30208Orientation.signs 30 0x721021b771a4a15474915471712072a821b77296928671a49184827081b972a882a6a1b49184807354b1827075ba74b981b974b8b498a697a9878793)) = box30208_0_gram26_run0 := by decide +kernel

private theorem box30208_0_gram26_run : box30208_0_gram24_right.bind (run row30208Orientation.signs 30 0x721021b771a4a15474915471712072a821b77296928671a49184827081b972a882a6a1b49184807354b1827075ba74b981b974b8b498a697a9878793) = box30208_0_gram26_run0 :=
  box30208_0_gram26_run0_eq

def box30208_0_gram26 : Tree 12 := .close 30 0x721021b771a4a15474915471712072a821b77296928671a49184827081b972a882a6a1b49184807354b1827075ba74b981b974b8b498a697a9878793
private theorem box30208_0_gram26_checked : box30208_0_gram26.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram26_run (by decide +kernel)

def box30208_0_gram24 : Tree 12 := .split 4 0x8073729687937693 8 9 (123497270400932) box30208_0_gram25 box30208_0_gram26
private theorem box30208_0_gram24_checked : box30208_0_gram24.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram24_run box30208_0_gram24_left_eq box30208_0_gram24_right_eq box30208_0_gram25_checked box30208_0_gram26_checked

private def box30208_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram23_right.bind (run row30208Orientation.signs 32 0xa641612021b7a697a197619771a4a9326032749132709230712021b7b2a732a67296329692869376b2a571a4769374b8a697ba87a38782a6937687937693a697937676939073))).map Grid.toRows)
private def box30208_0_gram27_run0 : Option (Grid 12) := box30208_0_gram27_run0Rows.map Grid.ofRows
private theorem box30208_0_gram27_run0_eq : (box30208_0_gram23_right.bind (run row30208Orientation.signs 32 0xa641612021b7a697a197619771a4a9326032749132709230712021b7b2a732a67296329692869376b2a571a4769374b8a697ba87a38782a6937687937693a697937676939073)) = box30208_0_gram27_run0 := by decide +kernel

private def box30208_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram27_run0.bind (run row30208Orientation.signs 3 0xa641612021b7))).map Grid.toRows)
private def box30208_0_gram27_run32 : Option (Grid 12) := box30208_0_gram27_run32Rows.map Grid.ofRows
private theorem box30208_0_gram27_run32_eq : (box30208_0_gram27_run0.bind (run row30208Orientation.signs 3 0xa641612021b7)) = box30208_0_gram27_run32 := by decide +kernel

private theorem box30208_0_gram27_run : box30208_0_gram23_right.bind (run row30208Orientation.signs 35 0xa641612021b7a697a197619771a4a9326032749132709230712021b7b2a732a67296329692869376b2a571a4769374b8a697ba87a38782a6937687937693a697937676939073) = box30208_0_gram27_run32 :=
  run_from_eq row30208Orientation.signs 32 3 0xa641612021b7a697a197619771a4a9326032749132709230712021b7b2a732a67296329692869376b2a571a4769374b8a697ba87a38782a6937687937693a697937676939073 box30208_0_gram27_run0_eq (box30208_0_gram27_run32_eq)

def box30208_0_gram27 : Tree 12 := .close 35 0xa641612021b7a697a197619771a4a9326032749132709230712021b7b2a732a67296329692869376b2a571a4769374b8a697ba87a38782a6937687937693a697937676939073
private theorem box30208_0_gram27_checked : box30208_0_gram27.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram27_run (by decide +kernel)

def box30208_0_gram23 : Tree 12 := .split 5 0xa1b474b9a9b8b498a984 3 9 (-61043617505984) box30208_0_gram24 box30208_0_gram27
private theorem box30208_0_gram23_checked : box30208_0_gram23.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram23_run box30208_0_gram23_left_eq box30208_0_gram23_right_eq box30208_0_gram24_checked box30208_0_gram27_checked

private def box30208_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram22_right.bind (run row30208Orientation.signs 25 0x71a47491712021b772969286a18671a49184612021ba81b9608782a6a1b5a894918474b981b974b8b498a697ba87a9878793))).map Grid.toRows)
private def box30208_0_gram28_run0 : Option (Grid 12) := box30208_0_gram28_run0Rows.map Grid.ofRows
private theorem box30208_0_gram28_run0_eq : (box30208_0_gram22_right.bind (run row30208Orientation.signs 25 0x71a47491712021b772969286a18671a49184612021ba81b9608782a6a1b5a894918474b981b974b8b498a697ba87a9878793)) = box30208_0_gram28_run0 := by decide +kernel

private theorem box30208_0_gram28_run : box30208_0_gram22_right.bind (run row30208Orientation.signs 25 0x71a47491712021b772969286a18671a49184612021ba81b9608782a6a1b5a894918474b981b974b8b498a697ba87a9878793) = box30208_0_gram28_run0 :=
  box30208_0_gram28_run0_eq

def box30208_0_gram28 : Tree 12 := .close 25 0x71a47491712021b772969286a18671a49184612021ba81b9608782a6a1b5a894918474b981b974b8b498a697ba87a9878793
private theorem box30208_0_gram28_checked : box30208_0_gram28.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram28_run (by decide +kernel)

def box30208_0_gram22 : Tree 12 := .split 0 0x0 8 9 (135020134493005) box30208_0_gram23 box30208_0_gram28
private theorem box30208_0_gram22_checked : box30208_0_gram22.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram22_run box30208_0_gram22_left_eq box30208_0_gram22_right_eq box30208_0_gram23_checked box30208_0_gram28_checked

private def box30208_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram21_right.bind (run row30208Orientation.signs 1 0x9763))).map Grid.toRows)
private def box30208_0_gram29_run0 : Option (Grid 12) := box30208_0_gram29_run0Rows.map Grid.ofRows
private theorem box30208_0_gram29_run0_eq : (box30208_0_gram21_right.bind (run row30208Orientation.signs 1 0x9763)) = box30208_0_gram29_run0 := by decide +kernel

private theorem box30208_0_gram29_run : box30208_0_gram21_right.bind (run row30208Orientation.signs 1 0x9763) = box30208_0_gram29_run0 :=
  box30208_0_gram29_run0_eq

def box30208_0_gram29 : Tree 12 := .close 1 0x9763
private theorem box30208_0_gram29_checked : box30208_0_gram29.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram29_run (by decide +kernel)

def box30208_0_gram21 : Tree 12 := .split 0 0x0 3 9 (-45865103900522) box30208_0_gram22 box30208_0_gram29
private theorem box30208_0_gram21_checked : box30208_0_gram21.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box30208_0_gram21_run box30208_0_gram21_left_eq box30208_0_gram21_right_eq box30208_0_gram22_checked box30208_0_gram29_checked

private def box30208_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_0_gram20_right.bind (run row30208Orientation.signs 14 0x82b782a7b28772969286827082a672a6879680737698a697a9878796))).map Grid.toRows)
private def box30208_0_gram30_run0 : Option (Grid 12) := box30208_0_gram30_run0Rows.map Grid.ofRows
private theorem box30208_0_gram30_run0_eq : (box30208_0_gram20_right.bind (run row30208Orientation.signs 14 0x82b782a7b28772969286827082a672a6879680737698a697a9878796)) = box30208_0_gram30_run0 := by decide +kernel

private theorem box30208_0_gram30_run : box30208_0_gram20_right.bind (run row30208Orientation.signs 14 0x82b782a7b28772969286827082a672a6879680737698a697a9878796) = box30208_0_gram30_run0 :=
  box30208_0_gram30_run0_eq

def box30208_0_gram30 : Tree 12 := .close 14 0x82b782a7b28772969286827082a672a6879680737698a697a9878796
private theorem box30208_0_gram30_checked : box30208_0_gram30.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box30208_0_gram30_run (by decide +kernel)

def box30208_0_gram20 : Tree 12 := .split 1 0x7693 8 9 (158065862677152) box30208_0_gram21 box30208_0_gram30
private theorem box30208_0_gram20_checked : box30208_0_gram20.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box30208_0_gram20_run box30208_0_gram20_left_eq box30208_0_gram20_right_eq box30208_0_gram21_checked box30208_0_gram30_checked

def box30208_0_gram10 : Tree 12 := .split 0 0x0 3 9 (-76222131111445) box30208_0_gram11 box30208_0_gram20
private theorem box30208_0_gram10_checked : box30208_0_gram10.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_0_gram10_run box30208_0_gram10_left_eq box30208_0_gram10_right_eq box30208_0_gram11_checked box30208_0_gram20_checked

def box30208_0_gram0 : Tree 12 := .split 8 0x71b582a585b775a885b76194a68393b1 8 9 (111974406308859) box30208_0_gram1 box30208_0_gram10
private theorem box30208_0_gram0_checked : box30208_0_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_0_start = true :=
  Tree.checkToFrom_split_eq box30208_0_gram0_run box30208_0_gram0_left_eq box30208_0_gram0_right_eq box30208_0_gram1_checked box30208_0_gram10_checked

def box30208_0 : CoherenceTree 12 := .box box30208_0_gram0

theorem box30208_0_checked : box30208_0.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30208_0_gram0)
    box30208_0_start_eq box30208_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
