module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11136_4_start : Option (Grid 12) := box11136_4_startRows.map Grid.ofRows
private theorem box11136_4_start_eq : (some (angleStart row11136Pattern row11136Cuts (206373934487043, 206743370393976))) = box11136_4_start := by decide +kernel

private def box11136_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_start.bind (run row11136Orientation.signs 10 0x321054b6b265214086b993a853a853a7b0424021))).map Grid.toRows)
private def box11136_4_gram0_run0 : Option (Grid 12) := box11136_4_gram0_run0Rows.map Grid.ofRows
private theorem box11136_4_gram0_run0_eq : (box11136_4_start.bind (run row11136Orientation.signs 10 0x321054b6b265214086b993a853a853a7b0424021)) = box11136_4_gram0_run0 := by decide +kernel

private theorem box11136_4_gram0_run : box11136_4_start.bind (run row11136Orientation.signs 10 0x321054b6b265214086b993a853a853a7b0424021) = box11136_4_gram0_run0 :=
  box11136_4_gram0_run0_eq

private def box11136_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_4_gram0_run0 0 0 4 7 (-128729686645062) false).map Grid.toRows)
private def box11136_4_gram0_left : Option (Grid 12) := box11136_4_gram0_leftRows.map Grid.ofRows
private theorem box11136_4_gram0_left_eq : splitChild? row11136Orientation.signs box11136_4_gram0_run0 0 0 4 7 (-128729686645062) false = box11136_4_gram0_left := by decide +kernel

private def box11136_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_4_gram0_run0 0 0 4 7 (-128729686645062) true).map Grid.toRows)
private def box11136_4_gram0_right : Option (Grid 12) := box11136_4_gram0_rightRows.map Grid.ofRows
private theorem box11136_4_gram0_right_eq : splitChild? row11136Orientation.signs box11136_4_gram0_run0 0 0 4 7 (-128729686645062) true = box11136_4_gram0_right := by decide +kernel

private def box11136_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_gram0_left.bind (run row11136Orientation.signs 2 0xb25454a7))).map Grid.toRows)
private def box11136_4_gram1_run0 : Option (Grid 12) := box11136_4_gram1_run0Rows.map Grid.ofRows
private theorem box11136_4_gram1_run0_eq : (box11136_4_gram0_left.bind (run row11136Orientation.signs 2 0xb25454a7)) = box11136_4_gram1_run0 := by decide +kernel

private theorem box11136_4_gram1_run : box11136_4_gram0_left.bind (run row11136Orientation.signs 2 0xb25454a7) = box11136_4_gram1_run0 :=
  box11136_4_gram1_run0_eq

private def box11136_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_4_gram1_run0 0 0 4 7 (-167736528519519) false).map Grid.toRows)
private def box11136_4_gram1_left : Option (Grid 12) := box11136_4_gram1_leftRows.map Grid.ofRows
private theorem box11136_4_gram1_left_eq : splitChild? row11136Orientation.signs box11136_4_gram1_run0 0 0 4 7 (-167736528519519) false = box11136_4_gram1_left := by decide +kernel

private def box11136_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_4_gram1_run0 0 0 4 7 (-167736528519519) true).map Grid.toRows)
private def box11136_4_gram1_right : Option (Grid 12) := box11136_4_gram1_rightRows.map Grid.ofRows
private theorem box11136_4_gram1_right_eq : splitChild? row11136Orientation.signs box11136_4_gram1_run0 0 0 4 7 (-167736528519519) true = box11136_4_gram1_right := by decide +kernel

private def box11136_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_gram1_left.bind (run row11136Orientation.signs 23 0x504340b2435253425042b031403153bab398b198a3b7b9a754a7437663948194b3749374b174917484a397434371))).map Grid.toRows)
private def box11136_4_gram2_run0 : Option (Grid 12) := box11136_4_gram2_run0Rows.map Grid.ofRows
private theorem box11136_4_gram2_run0_eq : (box11136_4_gram1_left.bind (run row11136Orientation.signs 23 0x504340b2435253425042b031403153bab398b198a3b7b9a754a7437663948194b3749374b174917484a397434371)) = box11136_4_gram2_run0 := by decide +kernel

private theorem box11136_4_gram2_run : box11136_4_gram1_left.bind (run row11136Orientation.signs 23 0x504340b2435253425042b031403153bab398b198a3b7b9a754a7437663948194b3749374b174917484a397434371) = box11136_4_gram2_run0 :=
  box11136_4_gram2_run0_eq

def box11136_4_gram2 : Tree 12 := .close 23 0x504340b2435253425042b031403153bab398b198a3b7b9a754a7437663948194b3749374b174917484a397434371
private theorem box11136_4_gram2_checked : box11136_4_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_4_gram2_run (by decide +kernel)

private def box11136_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_gram1_right.bind (run row11136Orientation.signs 32 0x312032a882b621b6b1868694b18384b2b698b39882b681b68496b96482a3b183b342b142213086a9b6988296a2b5b174b964a964b254325481939243b698b9a7b4a754a753a7a697a3974397a67491749764))).map Grid.toRows)
private def box11136_4_gram3_run0 : Option (Grid 12) := box11136_4_gram3_run0Rows.map Grid.ofRows
private theorem box11136_4_gram3_run0_eq : (box11136_4_gram1_right.bind (run row11136Orientation.signs 32 0x312032a882b621b6b1868694b18384b2b698b39882b681b68496b96482a3b183b342b142213086a9b6988296a2b5b174b964a964b254325481939243b698b9a7b4a754a753a7a697a3974397a67491749764)) = box11136_4_gram3_run0 := by decide +kernel

private def box11136_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_gram3_run0.bind (run row11136Orientation.signs 9 0x312032a882b621b6b1868694b18384b2b698))).map Grid.toRows)
private def box11136_4_gram3_run32 : Option (Grid 12) := box11136_4_gram3_run32Rows.map Grid.ofRows
private theorem box11136_4_gram3_run32_eq : (box11136_4_gram3_run0.bind (run row11136Orientation.signs 9 0x312032a882b621b6b1868694b18384b2b698)) = box11136_4_gram3_run32 := by decide +kernel

private theorem box11136_4_gram3_run : box11136_4_gram1_right.bind (run row11136Orientation.signs 41 0x312032a882b621b6b1868694b18384b2b698b39882b681b68496b96482a3b183b342b142213086a9b6988296a2b5b174b964a964b254325481939243b698b9a7b4a754a753a7a697a3974397a67491749764) = box11136_4_gram3_run32 :=
  run_from_eq row11136Orientation.signs 32 9 0x312032a882b621b6b1868694b18384b2b698b39882b681b68496b96482a3b183b342b142213086a9b6988296a2b5b174b964a964b254325481939243b698b9a7b4a754a753a7a697a3974397a67491749764 box11136_4_gram3_run0_eq (box11136_4_gram3_run32_eq)

def box11136_4_gram3 : Tree 12 := .close 41 0x312032a882b621b6b1868694b18384b2b698b39882b681b68496b96482a3b183b342b142213086a9b6988296a2b5b174b964a964b254325481939243b698b9a7b4a754a753a7a697a3974397a67491749764
private theorem box11136_4_gram3_checked : box11136_4_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11136_4_gram3_run (by decide +kernel)

def box11136_4_gram1 : Tree 12 := .split 2 0xb25454a7 4 7 (-167736528519519) box11136_4_gram2 box11136_4_gram3
private theorem box11136_4_gram1_checked : box11136_4_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_4_gram1_run box11136_4_gram1_left_eq box11136_4_gram1_right_eq box11136_4_gram2_checked box11136_4_gram3_checked

private def box11136_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_gram0_right.bind (run row11136Orientation.signs 16 0x93a874b6a675a964b6a765a7a675a67465a774b6a674b6a774b6a67565a7a674))).map Grid.toRows)
private def box11136_4_gram4_run0 : Option (Grid 12) := box11136_4_gram4_run0Rows.map Grid.ofRows
private theorem box11136_4_gram4_run0_eq : (box11136_4_gram0_right.bind (run row11136Orientation.signs 16 0x93a874b6a675a964b6a765a7a675a67465a774b6a674b6a774b6a67565a7a674)) = box11136_4_gram4_run0 := by decide +kernel

private theorem box11136_4_gram4_run : box11136_4_gram0_right.bind (run row11136Orientation.signs 16 0x93a874b6a675a964b6a765a7a675a67465a774b6a674b6a774b6a67565a7a674) = box11136_4_gram4_run0 :=
  box11136_4_gram4_run0_eq

private def box11136_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_4_gram4_run0 0 0 4 7 (-98141696196141) false).map Grid.toRows)
private def box11136_4_gram4_left : Option (Grid 12) := box11136_4_gram4_leftRows.map Grid.ofRows
private theorem box11136_4_gram4_left_eq : splitChild? row11136Orientation.signs box11136_4_gram4_run0 0 0 4 7 (-98141696196141) false = box11136_4_gram4_left := by decide +kernel

private def box11136_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_4_gram4_run0 0 0 4 7 (-98141696196141) true).map Grid.toRows)
private def box11136_4_gram4_right : Option (Grid 12) := box11136_4_gram4_rightRows.map Grid.ofRows
private theorem box11136_4_gram4_right_eq : splitChild? row11136Orientation.signs box11136_4_gram4_run0 0 0 4 7 (-98141696196141) true = box11136_4_gram4_right := by decide +kernel

private def box11136_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_gram4_left.bind (run row11136Orientation.signs 7 0xb476b698b964b698b9a7b4a79764))).map Grid.toRows)
private def box11136_4_gram5_run0 : Option (Grid 12) := box11136_4_gram5_run0Rows.map Grid.ofRows
private theorem box11136_4_gram5_run0_eq : (box11136_4_gram4_left.bind (run row11136Orientation.signs 7 0xb476b698b964b698b9a7b4a79764)) = box11136_4_gram5_run0 := by decide +kernel

private theorem box11136_4_gram5_run : box11136_4_gram4_left.bind (run row11136Orientation.signs 7 0xb476b698b964b698b9a7b4a79764) = box11136_4_gram5_run0 :=
  box11136_4_gram5_run0_eq

def box11136_4_gram5 : Tree 12 := .close 7 0xb476b698b964b698b9a7b4a79764
private theorem box11136_4_gram5_checked : box11136_4_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11136_4_gram5_run (by decide +kernel)

private def box11136_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_4_gram4_right.bind (run row11136Orientation.signs 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264))).map Grid.toRows)
private def box11136_4_gram6_run0 : Option (Grid 12) := box11136_4_gram6_run0Rows.map Grid.ofRows
private theorem box11136_4_gram6_run0_eq : (box11136_4_gram4_right.bind (run row11136Orientation.signs 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264)) = box11136_4_gram6_run0 := by decide +kernel

private theorem box11136_4_gram6_run : box11136_4_gram4_right.bind (run row11136Orientation.signs 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264) = box11136_4_gram6_run0 :=
  box11136_4_gram6_run0_eq

def box11136_4_gram6 : Tree 12 := .close 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264
private theorem box11136_4_gram6_checked : box11136_4_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11136_4_gram6_run (by decide +kernel)

def box11136_4_gram4 : Tree 12 := .split 16 0x93a874b6a675a964b6a765a7a675a67465a774b6a674b6a774b6a67565a7a674 4 7 (-98141696196141) box11136_4_gram5 box11136_4_gram6
private theorem box11136_4_gram4_checked : box11136_4_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_4_gram4_run box11136_4_gram4_left_eq box11136_4_gram4_right_eq box11136_4_gram5_checked box11136_4_gram6_checked

def box11136_4_gram0 : Tree 12 := .split 10 0x321054b6b265214086b993a853a853a7b0424021 4 7 (-128729686645062) box11136_4_gram1 box11136_4_gram4
private theorem box11136_4_gram0_checked : box11136_4_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_4_start = true :=
  Tree.checkToFrom_split_eq box11136_4_gram0_run box11136_4_gram0_left_eq box11136_4_gram0_right_eq box11136_4_gram1_checked box11136_4_gram4_checked

def box11136_4 : CoherenceTree 12 := .box box11136_4_gram0

theorem box11136_4_checked : box11136_4.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11136_4_gram0)
    box11136_4_start_eq box11136_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
