module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00.Bounds

/-! # Gram checks for row 12268 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram0_left.bind (run row12268Orientation.signs 32 0x32a8a3b7a38682b5b28586a3a753a5b22130321063a832a8a3b7a38682b5b28586a3a753a5b2213032a8a3b7a38682b5b28586a3a753a5b2a3b7a786a38682b5b28586a3a3b7a786a38682b5b28586a364a863a8b698a3b782a6a786b386a386))).map Grid.toRows)
private def box12268_0_gram1_run0 : Option (Grid 12) := box12268_0_gram1_run0Rows.map Grid.ofRows
private theorem box12268_0_gram1_run0_eq : (box12268_0_gram0_left.bind (run row12268Orientation.signs 32 0x32a8a3b7a38682b5b28586a3a753a5b22130321063a832a8a3b7a38682b5b28586a3a753a5b2213032a8a3b7a38682b5b28586a3a753a5b2a3b7a786a38682b5b28586a3a3b7a786a38682b5b28586a364a863a8b698a3b782a6a786b386a386)) = box12268_0_gram1_run0 := by decide +kernel

private def box12268_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram1_run0.bind (run row12268Orientation.signs 16 0x32a8a3b7a38682b5b28586a3a753a5b22130321063a832a8a3b7a38682b5b285))).map Grid.toRows)
private def box12268_0_gram1_run32 : Option (Grid 12) := box12268_0_gram1_run32Rows.map Grid.ofRows
private theorem box12268_0_gram1_run32_eq : (box12268_0_gram1_run0.bind (run row12268Orientation.signs 16 0x32a8a3b7a38682b5b28586a3a753a5b22130321063a832a8a3b7a38682b5b285)) = box12268_0_gram1_run32 := by decide +kernel

private theorem box12268_0_gram1_run : box12268_0_gram0_left.bind (run row12268Orientation.signs 48 0x32a8a3b7a38682b5b28586a3a753a5b22130321063a832a8a3b7a38682b5b28586a3a753a5b2213032a8a3b7a38682b5b28586a3a753a5b2a3b7a786a38682b5b28586a3a3b7a786a38682b5b28586a364a863a8b698a3b782a6a786b386a386) = box12268_0_gram1_run32 :=
  run_from_eq row12268Orientation.signs 32 16 0x32a8a3b7a38682b5b28586a3a753a5b22130321063a832a8a3b7a38682b5b28586a3a753a5b2213032a8a3b7a38682b5b28586a3a753a5b2a3b7a786a38682b5b28586a3a3b7a786a38682b5b28586a364a863a8b698a3b782a6a786b386a386 box12268_0_gram1_run0_eq (box12268_0_gram1_run32_eq)

private def box12268_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram1_run32 0 0 6 11 (-82219221017799) false).map Grid.toRows)
private def box12268_0_gram1_left : Option (Grid 12) := box12268_0_gram1_leftRows.map Grid.ofRows
private theorem box12268_0_gram1_left_eq : splitChild? row12268Orientation.signs box12268_0_gram1_run32 0 0 6 11 (-82219221017799) false = box12268_0_gram1_left := by decide +kernel

private def box12268_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram1_run32 0 0 6 11 (-82219221017799) true).map Grid.toRows)
private def box12268_0_gram1_right : Option (Grid 12) := box12268_0_gram1_rightRows.map Grid.ofRows
private theorem box12268_0_gram1_right_eq : splitChild? row12268Orientation.signs box12268_0_gram1_run32 0 0 6 11 (-82219221017799) true = box12268_0_gram1_right := by decide +kernel

private def box12268_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram1_left.bind (run row12268Orientation.signs 28 0xa1b7b197b1a671a691a461a4a194b1839183b173817361738763a982a1322130321032b8a3b793b763b792b682b6a786b386928686b22130))).map Grid.toRows)
private def box12268_0_gram2_run0 : Option (Grid 12) := box12268_0_gram2_run0Rows.map Grid.ofRows
private theorem box12268_0_gram2_run0_eq : (box12268_0_gram1_left.bind (run row12268Orientation.signs 28 0xa1b7b197b1a671a691a461a4a194b1839183b173817361738763a982a1322130321032b8a3b793b763b792b682b6a786b386928686b22130)) = box12268_0_gram2_run0 := by decide +kernel

private theorem box12268_0_gram2_run : box12268_0_gram1_left.bind (run row12268Orientation.signs 28 0xa1b7b197b1a671a691a461a4a194b1839183b173817361738763a982a1322130321032b8a3b793b763b792b682b6a786b386928686b22130) = box12268_0_gram2_run0 :=
  box12268_0_gram2_run0_eq

def box12268_0_gram2 : Tree 12 := .close 28 0xa1b7b197b1a671a691a461a4a194b1839183b173817361738763a982a1322130321032b8a3b793b763b792b682b6a786b386928686b22130
private theorem box12268_0_gram2_checked : box12268_0_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box12268_0_gram2_run (by decide +kernel)

private def box12268_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_gram1_right.bind (run row12268Orientation.signs 22 0x97212130321032a821977296a386928691a486a3a1322130321063a832a8a9b7a3b7a7b6a38686a321303210))).map Grid.toRows)
private def box12268_0_gram3_run0 : Option (Grid 12) := box12268_0_gram3_run0Rows.map Grid.ofRows
private theorem box12268_0_gram3_run0_eq : (box12268_0_gram1_right.bind (run row12268Orientation.signs 22 0x97212130321032a821977296a386928691a486a3a1322130321063a832a8a9b7a3b7a7b6a38686a321303210)) = box12268_0_gram3_run0 := by decide +kernel

private theorem box12268_0_gram3_run : box12268_0_gram1_right.bind (run row12268Orientation.signs 22 0x97212130321032a821977296a386928691a486a3a1322130321063a832a8a9b7a3b7a7b6a38686a321303210) = box12268_0_gram3_run0 :=
  box12268_0_gram3_run0_eq

def box12268_0_gram3 : Tree 12 := .close 22 0x97212130321032a821977296a386928691a486a3a1322130321063a832a8a9b7a3b7a7b6a38686a321303210
private theorem box12268_0_gram3_checked : box12268_0_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box12268_0_gram3_run (by decide +kernel)

def box12268_0_gram1 : Tree 12 := .split 48 0x32a8a3b7a38682b5b28586a3a753a5b22130321063a832a8a3b7a38682b5b28586a3a753a5b2213032a8a3b7a38682b5b28586a3a753a5b2a3b7a786a38682b5b28586a3a3b7a786a38682b5b28586a364a863a8b698a3b782a6a786b386a386 6 11 (-82219221017799) box12268_0_gram2 box12268_0_gram3
theorem box12268_0_gram1_checked : box12268_0_gram1.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12268_0_gram1_run box12268_0_gram1_left_eq box12268_0_gram1_right_eq box12268_0_gram2_checked box12268_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
