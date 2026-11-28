module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30612 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30612_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30612Pattern row30612Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30612_3_start : Option (Grid 12) := box30612_3_startRows.map Grid.ofRows
private theorem box30612_3_start_eq : (some (angleStart row30612Pattern row30612Cuts (207482242207841, 207851678114774))) = box30612_3_start := by decide +kernel

private def box30612_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_start.bind (run row30612Orientation.signs 12 0x42a776a295b7a2b7a897a29774a39463406395b240613160))).map Grid.toRows)
private def box30612_3_gram0_run0 : Option (Grid 12) := box30612_3_gram0_run0Rows.map Grid.ofRows
private theorem box30612_3_gram0_run0_eq : (box30612_3_start.bind (run row30612Orientation.signs 12 0x42a776a295b7a2b7a897a29774a39463406395b240613160)) = box30612_3_gram0_run0 := by decide +kernel

private theorem box30612_3_gram0_run : box30612_3_start.bind (run row30612Orientation.signs 12 0x42a776a295b7a2b7a897a29774a39463406395b240613160) = box30612_3_gram0_run0 :=
  box30612_3_gram0_run0_eq

private def box30612_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram0_run0 0 0 8 10 (-114965182942013) false).map Grid.toRows)
private def box30612_3_gram0_left : Option (Grid 12) := box30612_3_gram0_leftRows.map Grid.ofRows
private theorem box30612_3_gram0_left_eq : splitChild? row30612Orientation.signs box30612_3_gram0_run0 0 0 8 10 (-114965182942013) false = box30612_3_gram0_left := by decide +kernel

private def box30612_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram0_run0 0 0 8 10 (-114965182942013) true).map Grid.toRows)
private def box30612_3_gram0_right : Option (Grid 12) := box30612_3_gram0_rightRows.map Grid.ofRows
private theorem box30612_3_gram0_right_eq : splitChild? row30612Orientation.signs box30612_3_gram0_run0 0 0 8 10 (-114965182942013) true = box30612_3_gram0_right := by decide +kernel

private def box30612_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram0_left.bind (run row30612Orientation.signs 20 0xa842423032b982a742a792a6a2847492423032b982a742a792a6a28482a7a284423032b9b3a882a7))).map Grid.toRows)
private def box30612_3_gram1_run0 : Option (Grid 12) := box30612_3_gram1_run0Rows.map Grid.ofRows
private theorem box30612_3_gram1_run0_eq : (box30612_3_gram0_left.bind (run row30612Orientation.signs 20 0xa842423032b982a742a792a6a2847492423032b982a742a792a6a28482a7a284423032b9b3a882a7)) = box30612_3_gram1_run0 := by decide +kernel

private theorem box30612_3_gram1_run : box30612_3_gram0_left.bind (run row30612Orientation.signs 20 0xa842423032b982a742a792a6a2847492423032b982a742a792a6a28482a7a284423032b9b3a882a7) = box30612_3_gram1_run0 :=
  box30612_3_gram1_run0_eq

def box30612_3_gram1 : Tree 12 := .close 20 0xa842423032b982a742a792a6a2847492423032b982a742a792a6a28482a7a284423032b9b3a882a7
private theorem box30612_3_gram1_checked : box30612_3_gram1.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30612_3_gram1_run (by decide +kernel)

private def box30612_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram0_right.bind (run row30612Orientation.signs 2 0x42a774a8))).map Grid.toRows)
private def box30612_3_gram2_run0 : Option (Grid 12) := box30612_3_gram2_run0Rows.map Grid.ofRows
private theorem box30612_3_gram2_run0_eq : (box30612_3_gram0_right.bind (run row30612Orientation.signs 2 0x42a774a8)) = box30612_3_gram2_run0 := by decide +kernel

private theorem box30612_3_gram2_run : box30612_3_gram0_right.bind (run row30612Orientation.signs 2 0x42a774a8) = box30612_3_gram2_run0 :=
  box30612_3_gram2_run0_eq

private def box30612_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram2_run0 0 0 8 9 (113523452323222) false).map Grid.toRows)
private def box30612_3_gram2_left : Option (Grid 12) := box30612_3_gram2_leftRows.map Grid.ofRows
private theorem box30612_3_gram2_left_eq : splitChild? row30612Orientation.signs box30612_3_gram2_run0 0 0 8 9 (113523452323222) false = box30612_3_gram2_left := by decide +kernel

private def box30612_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram2_run0 0 0 8 9 (113523452323222) true).map Grid.toRows)
private def box30612_3_gram2_right : Option (Grid 12) := box30612_3_gram2_rightRows.map Grid.ofRows
private theorem box30612_3_gram2_right_eq : splitChild? row30612Orientation.signs box30612_3_gram2_run0 0 0 8 9 (113523452323222) true = box30612_3_gram2_right := by decide +kernel

private def box30612_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram2_left.bind (run row30612Orientation.signs 4 0x423032b9b3988693))).map Grid.toRows)
private def box30612_3_gram3_run0 : Option (Grid 12) := box30612_3_gram3_run0Rows.map Grid.ofRows
private theorem box30612_3_gram3_run0_eq : (box30612_3_gram2_left.bind (run row30612Orientation.signs 4 0x423032b9b3988693)) = box30612_3_gram3_run0 := by decide +kernel

private theorem box30612_3_gram3_run : box30612_3_gram2_left.bind (run row30612Orientation.signs 4 0x423032b9b3988693) = box30612_3_gram3_run0 :=
  box30612_3_gram3_run0_eq

private def box30612_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram3_run0 0 0 8 10 (-69685450903132) false).map Grid.toRows)
private def box30612_3_gram3_left : Option (Grid 12) := box30612_3_gram3_leftRows.map Grid.ofRows
private theorem box30612_3_gram3_left_eq : splitChild? row30612Orientation.signs box30612_3_gram3_run0 0 0 8 10 (-69685450903132) false = box30612_3_gram3_left := by decide +kernel

private def box30612_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram3_run0 0 0 8 10 (-69685450903132) true).map Grid.toRows)
private def box30612_3_gram3_right : Option (Grid 12) := box30612_3_gram3_rightRows.map Grid.ofRows
private theorem box30612_3_gram3_right_eq : splitChild? row30612Orientation.signs box30612_3_gram3_run0 0 0 8 10 (-69685450903132) true = box30612_3_gram3_right := by decide +kernel

private def box30612_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram3_left.bind (run row30612Orientation.signs 3 0x829786a782a7))).map Grid.toRows)
private def box30612_3_gram4_run0 : Option (Grid 12) := box30612_3_gram4_run0Rows.map Grid.ofRows
private theorem box30612_3_gram4_run0_eq : (box30612_3_gram3_left.bind (run row30612Orientation.signs 3 0x829786a782a7)) = box30612_3_gram4_run0 := by decide +kernel

private theorem box30612_3_gram4_run : box30612_3_gram3_left.bind (run row30612Orientation.signs 3 0x829786a782a7) = box30612_3_gram4_run0 :=
  box30612_3_gram4_run0_eq

private def box30612_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram4_run0 0 0 8 9 (68964585593736) false).map Grid.toRows)
private def box30612_3_gram4_left : Option (Grid 12) := box30612_3_gram4_leftRows.map Grid.ofRows
private theorem box30612_3_gram4_left_eq : splitChild? row30612Orientation.signs box30612_3_gram4_run0 0 0 8 9 (68964585593736) false = box30612_3_gram4_left := by decide +kernel

private def box30612_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram4_run0 0 0 8 9 (68964585593736) true).map Grid.toRows)
private def box30612_3_gram4_right : Option (Grid 12) := box30612_3_gram4_rightRows.map Grid.ofRows
private theorem box30612_3_gram4_right_eq : splitChild? row30612Orientation.signs box30612_3_gram4_run0 0 0 8 9 (68964585593736) true = box30612_3_gram4_right := by decide +kernel

private def box30612_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram4_left.bind (run row30612Orientation.signs 22 0xb0a4a084a093b08390838063b482a082608280328061423032b986a982a992a8b498a2983298829781648693))).map Grid.toRows)
private def box30612_3_gram5_run0 : Option (Grid 12) := box30612_3_gram5_run0Rows.map Grid.ofRows
private theorem box30612_3_gram5_run0_eq : (box30612_3_gram4_left.bind (run row30612Orientation.signs 22 0xb0a4a084a093b08390838063b482a082608280328061423032b986a982a992a8b498a2983298829781648693)) = box30612_3_gram5_run0 := by decide +kernel

private theorem box30612_3_gram5_run : box30612_3_gram4_left.bind (run row30612Orientation.signs 22 0xb0a4a084a093b08390838063b482a082608280328061423032b986a982a992a8b498a2983298829781648693) = box30612_3_gram5_run0 :=
  box30612_3_gram5_run0_eq

def box30612_3_gram5 : Tree 12 := .close 22 0xb0a4a084a093b08390838063b482a082608280328061423032b986a982a992a8b498a2983298829781648693
private theorem box30612_3_gram5_checked : box30612_3_gram5.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30612_3_gram5_run (by decide +kernel)

private theorem box30612_3_gram6_run : box30612_3_gram4_right.bind (run row30612Orientation.signs 0 0x0) = box30612_3_gram4_right :=
  run_from_zero row30612Orientation.signs 0 box30612_3_gram4_right

private def box30612_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram4_right 0 0 8 10 (-92325316922573) false).map Grid.toRows)
private def box30612_3_gram6_left : Option (Grid 12) := box30612_3_gram6_leftRows.map Grid.ofRows
private theorem box30612_3_gram6_left_eq : splitChild? row30612Orientation.signs box30612_3_gram4_right 0 0 8 10 (-92325316922573) false = box30612_3_gram6_left := by decide +kernel

private def box30612_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram4_right 0 0 8 10 (-92325316922573) true).map Grid.toRows)
private def box30612_3_gram6_right : Option (Grid 12) := box30612_3_gram6_rightRows.map Grid.ofRows
private theorem box30612_3_gram6_right_eq : splitChild? row30612Orientation.signs box30612_3_gram4_right 0 0 8 10 (-92325316922573) true = box30612_3_gram6_right := by decide +kernel

private def box30612_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram6_left.bind (run row30612Orientation.signs 3 0x74a886a785a7))).map Grid.toRows)
private def box30612_3_gram7_run0 : Option (Grid 12) := box30612_3_gram7_run0Rows.map Grid.ofRows
private theorem box30612_3_gram7_run0_eq : (box30612_3_gram6_left.bind (run row30612Orientation.signs 3 0x74a886a785a7)) = box30612_3_gram7_run0 := by decide +kernel

private theorem box30612_3_gram7_run : box30612_3_gram6_left.bind (run row30612Orientation.signs 3 0x74a886a785a7) = box30612_3_gram7_run0 :=
  box30612_3_gram7_run0_eq

private def box30612_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram7_run0 0 0 8 9 (91244018958479) false).map Grid.toRows)
private def box30612_3_gram7_left : Option (Grid 12) := box30612_3_gram7_leftRows.map Grid.ofRows
private theorem box30612_3_gram7_left_eq : splitChild? row30612Orientation.signs box30612_3_gram7_run0 0 0 8 9 (91244018958479) false = box30612_3_gram7_left := by decide +kernel

private def box30612_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram7_run0 0 0 8 9 (91244018958479) true).map Grid.toRows)
private def box30612_3_gram7_right : Option (Grid 12) := box30612_3_gram7_rightRows.map Grid.ofRows
private theorem box30612_3_gram7_right_eq : splitChild? row30612Orientation.signs box30612_3_gram7_run0 0 0 8 9 (91244018958479) true = box30612_3_gram7_right := by decide +kernel

private def box30612_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram7_left.bind (run row30612Orientation.signs 10 0xa163816086b9a386b68380638061b39882978693))).map Grid.toRows)
private def box30612_3_gram8_run0 : Option (Grid 12) := box30612_3_gram8_run0Rows.map Grid.ofRows
private theorem box30612_3_gram8_run0_eq : (box30612_3_gram7_left.bind (run row30612Orientation.signs 10 0xa163816086b9a386b68380638061b39882978693)) = box30612_3_gram8_run0 := by decide +kernel

private theorem box30612_3_gram8_run : box30612_3_gram7_left.bind (run row30612Orientation.signs 10 0xa163816086b9a386b68380638061b39882978693) = box30612_3_gram8_run0 :=
  box30612_3_gram8_run0_eq

private def box30612_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram8_run0 0 0 8 10 (-103645249932293) false).map Grid.toRows)
private def box30612_3_gram8_left : Option (Grid 12) := box30612_3_gram8_leftRows.map Grid.ofRows
private theorem box30612_3_gram8_left_eq : splitChild? row30612Orientation.signs box30612_3_gram8_run0 0 0 8 10 (-103645249932293) false = box30612_3_gram8_left := by decide +kernel

private def box30612_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram8_run0 0 0 8 10 (-103645249932293) true).map Grid.toRows)
private def box30612_3_gram8_right : Option (Grid 12) := box30612_3_gram8_rightRows.map Grid.ofRows
private theorem box30612_3_gram8_right_eq : splitChild? row30612Orientation.signs box30612_3_gram8_run0 0 0 8 10 (-103645249932293) true = box30612_3_gram8_right := by decide +kernel

private def box30612_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram8_left.bind (run row30612Orientation.signs 29 0x4321324042302130312032b931b821a8b29882a742a7a28792a6b17581a471a4a284a163423082b932b9b7a874a8a39892a6b18581a4a284a184))).map Grid.toRows)
private def box30612_3_gram9_run0 : Option (Grid 12) := box30612_3_gram9_run0Rows.map Grid.ofRows
private theorem box30612_3_gram9_run0_eq : (box30612_3_gram8_left.bind (run row30612Orientation.signs 29 0x4321324042302130312032b931b821a8b29882a742a7a28792a6b17581a471a4a284a163423082b932b9b7a874a8a39892a6b18581a4a284a184)) = box30612_3_gram9_run0 := by decide +kernel

private theorem box30612_3_gram9_run : box30612_3_gram8_left.bind (run row30612Orientation.signs 29 0x4321324042302130312032b931b821a8b29882a742a7a28792a6b17581a471a4a284a163423082b932b9b7a874a8a39892a6b18581a4a284a184) = box30612_3_gram9_run0 :=
  box30612_3_gram9_run0_eq

def box30612_3_gram9 : Tree 12 := .close 29 0x4321324042302130312032b931b821a8b29882a742a7a28792a6b17581a471a4a284a163423082b932b9b7a874a8a39892a6b18581a4a284a184
private theorem box30612_3_gram9_checked : box30612_3_gram9.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box30612_3_gram9_run (by decide +kernel)

private def box30612_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram8_right.bind (run row30612Orientation.signs 5 0x31a6a184816386a986a7))).map Grid.toRows)
private def box30612_3_gram10_run0 : Option (Grid 12) := box30612_3_gram10_run0Rows.map Grid.ofRows
private theorem box30612_3_gram10_run0_eq : (box30612_3_gram8_right.bind (run row30612Orientation.signs 5 0x31a6a184816386a986a7)) = box30612_3_gram10_run0 := by decide +kernel

private theorem box30612_3_gram10_run : box30612_3_gram8_right.bind (run row30612Orientation.signs 5 0x31a6a184816386a986a7) = box30612_3_gram10_run0 :=
  box30612_3_gram10_run0_eq

def box30612_3_gram10 : Tree 12 := .close 5 0x31a6a184816386a986a7
private theorem box30612_3_gram10_checked : box30612_3_gram10.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box30612_3_gram10_run (by decide +kernel)

def box30612_3_gram8 : Tree 12 := .split 10 0xa163816086b9a386b68380638061b39882978693 8 10 (-103645249932293) box30612_3_gram9 box30612_3_gram10
private theorem box30612_3_gram8_checked : box30612_3_gram8.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box30612_3_gram8_run box30612_3_gram8_left_eq box30612_3_gram8_right_eq box30612_3_gram9_checked box30612_3_gram10_checked

private def box30612_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram7_right.bind (run row30612Orientation.signs 32 0x43213240214042302130312021ba32b943b831b892a6b17581a471a4a184a163816340636042b432316032402130432063b9a2874287b695b18581a4a2843164a163423085b982b932b995b8b498b398a398))).map Grid.toRows)
private def box30612_3_gram11_run0 : Option (Grid 12) := box30612_3_gram11_run0Rows.map Grid.ofRows
private theorem box30612_3_gram11_run0_eq : (box30612_3_gram7_right.bind (run row30612Orientation.signs 32 0x43213240214042302130312021ba32b943b831b892a6b17581a471a4a184a163816340636042b432316032402130432063b9a2874287b695b18581a4a2843164a163423085b982b932b995b8b498b398a398)) = box30612_3_gram11_run0 := by decide +kernel

private def box30612_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram11_run0.bind (run row30612Orientation.signs 9 0x43213240214042302130312021ba32b943b8))).map Grid.toRows)
private def box30612_3_gram11_run32 : Option (Grid 12) := box30612_3_gram11_run32Rows.map Grid.ofRows
private theorem box30612_3_gram11_run32_eq : (box30612_3_gram11_run0.bind (run row30612Orientation.signs 9 0x43213240214042302130312021ba32b943b8)) = box30612_3_gram11_run32 := by decide +kernel

private theorem box30612_3_gram11_run : box30612_3_gram7_right.bind (run row30612Orientation.signs 41 0x43213240214042302130312021ba32b943b831b892a6b17581a471a4a184a163816340636042b432316032402130432063b9a2874287b695b18581a4a2843164a163423085b982b932b995b8b498b398a398) = box30612_3_gram11_run32 :=
  run_from_eq row30612Orientation.signs 32 9 0x43213240214042302130312021ba32b943b831b892a6b17581a471a4a184a163816340636042b432316032402130432063b9a2874287b695b18581a4a2843164a163423085b982b932b995b8b498b398a398 box30612_3_gram11_run0_eq (box30612_3_gram11_run32_eq)

def box30612_3_gram11 : Tree 12 := .close 41 0x43213240214042302130312021ba32b943b831b892a6b17581a471a4a184a163816340636042b432316032402130432063b9a2874287b695b18581a4a2843164a163423085b982b932b995b8b498b398a398
private theorem box30612_3_gram11_checked : box30612_3_gram11.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30612_3_gram11_run (by decide +kernel)

def box30612_3_gram7 : Tree 12 := .split 3 0x74a886a785a7 8 9 (91244018958479) box30612_3_gram8 box30612_3_gram11
private theorem box30612_3_gram7_checked : box30612_3_gram7.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30612_3_gram7_run box30612_3_gram7_left_eq box30612_3_gram7_right_eq box30612_3_gram8_checked box30612_3_gram11_checked

private def box30612_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram6_right.bind (run row30612Orientation.signs 4 0x85ba73a885a7a287))).map Grid.toRows)
private def box30612_3_gram12_run0 : Option (Grid 12) := box30612_3_gram12_run0Rows.map Grid.ofRows
private theorem box30612_3_gram12_run0_eq : (box30612_3_gram6_right.bind (run row30612Orientation.signs 4 0x85ba73a885a7a287)) = box30612_3_gram12_run0 := by decide +kernel

private theorem box30612_3_gram12_run : box30612_3_gram6_right.bind (run row30612Orientation.signs 4 0x85ba73a885a7a287) = box30612_3_gram12_run0 :=
  box30612_3_gram12_run0_eq

private def box30612_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram12_run0 0 0 8 9 (91244018958479) false).map Grid.toRows)
private def box30612_3_gram12_left : Option (Grid 12) := box30612_3_gram12_leftRows.map Grid.ofRows
private theorem box30612_3_gram12_left_eq : splitChild? row30612Orientation.signs box30612_3_gram12_run0 0 0 8 9 (91244018958479) false = box30612_3_gram12_left := by decide +kernel

private def box30612_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram12_run0 0 0 8 9 (91244018958479) true).map Grid.toRows)
private def box30612_3_gram12_right : Option (Grid 12) := box30612_3_gram12_rightRows.map Grid.ofRows
private theorem box30612_3_gram12_right_eq : splitChild? row30612Orientation.signs box30612_3_gram12_run0 0 0 8 9 (91244018958479) true = box30612_3_gram12_right := by decide +kernel

private def box30612_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram12_left.bind (run row30612Orientation.signs 5 0xa2b8b2a8ba98a2988297))).map Grid.toRows)
private def box30612_3_gram13_run0 : Option (Grid 12) := box30612_3_gram13_run0Rows.map Grid.ofRows
private theorem box30612_3_gram13_run0_eq : (box30612_3_gram12_left.bind (run row30612Orientation.signs 5 0xa2b8b2a8ba98a2988297)) = box30612_3_gram13_run0 := by decide +kernel

private theorem box30612_3_gram13_run : box30612_3_gram12_left.bind (run row30612Orientation.signs 5 0xa2b8b2a8ba98a2988297) = box30612_3_gram13_run0 :=
  box30612_3_gram13_run0_eq

def box30612_3_gram13 : Tree 12 := .close 5 0xa2b8b2a8ba98a2988297
private theorem box30612_3_gram13_checked : box30612_3_gram13.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box30612_3_gram13_run (by decide +kernel)

private def box30612_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram12_right.bind (run row30612Orientation.signs 32 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184b68376318160316063b973857184b68380635341816086a7816431648063406376a25462316086b963b986a7a2874287b695423073b982b932b995b853b8b398))).map Grid.toRows)
private def box30612_3_gram14_run0 : Option (Grid 12) := box30612_3_gram14_run0Rows.map Grid.ofRows
private theorem box30612_3_gram14_run0_eq : (box30612_3_gram12_right.bind (run row30612Orientation.signs 32 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184b68376318160316063b973857184b68380635341816086a7816431648063406376a25462316086b963b986a7a2874287b695423073b982b932b995b853b8b398)) = box30612_3_gram14_run0 := by decide +kernel

private def box30612_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram14_run0.bind (run row30612Orientation.signs 32 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184))).map Grid.toRows)
private def box30612_3_gram14_run32 : Option (Grid 12) := box30612_3_gram14_run32Rows.map Grid.ofRows
private theorem box30612_3_gram14_run32_eq : (box30612_3_gram14_run0.bind (run row30612Orientation.signs 32 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184)) = box30612_3_gram14_run32 := by decide +kernel

private def box30612_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram14_run32.bind (run row30612Orientation.signs 12 0x532121303120321031b8b1a8b175817521657584a1847184))).map Grid.toRows)
private def box30612_3_gram14_run64 : Option (Grid 12) := box30612_3_gram14_run64Rows.map Grid.ofRows
private theorem box30612_3_gram14_run64_eq : (box30612_3_gram14_run32.bind (run row30612Orientation.signs 12 0x532121303120321031b8b1a8b175817521657584a1847184)) = box30612_3_gram14_run64 := by decide +kernel

private theorem box30612_3_gram14_run : box30612_3_gram12_right.bind (run row30612Orientation.signs 76 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184b68376318160316063b973857184b68380635341816086a7816431648063406376a25462316086b963b986a7a2874287b695423073b982b932b995b853b8b398) = box30612_3_gram14_run64 :=
  run_from_eq row30612Orientation.signs 32 44 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184b68376318160316063b973857184b68380635341816086a7816431648063406376a25462316086b963b986a7a2874287b695423073b982b932b995b853b8b398 box30612_3_gram14_run0_eq (run_from_eq row30612Orientation.signs 32 12 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184 box30612_3_gram14_run32_eq (box30612_3_gram14_run64_eq))

def box30612_3_gram14 : Tree 12 := .close 76 0x532121303120321031b8b1a8b175817521657584a1847184816421645463816386536453715361536143436153415431316063b9b6836143605250413160213063b986a7b68340635043534176315431316063b986a77184b68376318160316063b973857184b68380635341816086a7816431648063406376a25462316086b963b986a7a2874287b695423073b982b932b995b853b8b398
private theorem box30612_3_gram14_checked : box30612_3_gram14.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box30612_3_gram14_run (by decide +kernel)

def box30612_3_gram12 : Tree 12 := .split 4 0x85ba73a885a7a287 8 9 (91244018958479) box30612_3_gram13 box30612_3_gram14
private theorem box30612_3_gram12_checked : box30612_3_gram12.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box30612_3_gram12_run box30612_3_gram12_left_eq box30612_3_gram12_right_eq box30612_3_gram13_checked box30612_3_gram14_checked

def box30612_3_gram6 : Tree 12 := .split 0 0x0 8 10 (-92325316922573) box30612_3_gram7 box30612_3_gram12
private theorem box30612_3_gram6_checked : box30612_3_gram6.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box30612_3_gram6_run box30612_3_gram6_left_eq box30612_3_gram6_right_eq box30612_3_gram7_checked box30612_3_gram12_checked

def box30612_3_gram4 : Tree 12 := .split 3 0x829786a782a7 8 9 (68964585593736) box30612_3_gram5 box30612_3_gram6
private theorem box30612_3_gram4_checked : box30612_3_gram4.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box30612_3_gram4_run box30612_3_gram4_left_eq box30612_3_gram4_right_eq box30612_3_gram5_checked box30612_3_gram6_checked

private def box30612_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram3_right.bind (run row30612Orientation.signs 14 0x8653534186b953b986a985a995a8548798a5a874b68385ba74a886a4))).map Grid.toRows)
private def box30612_3_gram15_run0 : Option (Grid 12) := box30612_3_gram15_run0Rows.map Grid.ofRows
private theorem box30612_3_gram15_run0_eq : (box30612_3_gram3_right.bind (run row30612Orientation.signs 14 0x8653534186b953b986a985a995a8548798a5a874b68385ba74a886a4)) = box30612_3_gram15_run0 := by decide +kernel

private theorem box30612_3_gram15_run : box30612_3_gram3_right.bind (run row30612Orientation.signs 14 0x8653534186b953b986a985a995a8548798a5a874b68385ba74a886a4) = box30612_3_gram15_run0 :=
  box30612_3_gram15_run0_eq

def box30612_3_gram15 : Tree 12 := .close 14 0x8653534186b953b986a985a995a8548798a5a874b68385ba74a886a4
private theorem box30612_3_gram15_checked : box30612_3_gram15.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box30612_3_gram15_run (by decide +kernel)

def box30612_3_gram3 : Tree 12 := .split 4 0x423032b9b3988693 8 10 (-69685450903132) box30612_3_gram4 box30612_3_gram15
private theorem box30612_3_gram3_checked : box30612_3_gram3.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box30612_3_gram3_run box30612_3_gram3_left_eq box30612_3_gram3_right_eq box30612_3_gram4_checked box30612_3_gram15_checked

private def box30612_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram2_right.bind (run row30612Orientation.signs 3 0x869490649483))).map Grid.toRows)
private def box30612_3_gram16_run0 : Option (Grid 12) := box30612_3_gram16_run0Rows.map Grid.ofRows
private theorem box30612_3_gram16_run0_eq : (box30612_3_gram2_right.bind (run row30612Orientation.signs 3 0x869490649483)) = box30612_3_gram16_run0 := by decide +kernel

private theorem box30612_3_gram16_run : box30612_3_gram2_right.bind (run row30612Orientation.signs 3 0x869490649483) = box30612_3_gram16_run0 :=
  box30612_3_gram16_run0_eq

private def box30612_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram16_run0 0 0 8 10 (-69685450903132) false).map Grid.toRows)
private def box30612_3_gram16_left : Option (Grid 12) := box30612_3_gram16_leftRows.map Grid.ofRows
private theorem box30612_3_gram16_left_eq : splitChild? row30612Orientation.signs box30612_3_gram16_run0 0 0 8 10 (-69685450903132) false = box30612_3_gram16_left := by decide +kernel

private def box30612_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram16_run0 0 0 8 10 (-69685450903132) true).map Grid.toRows)
private def box30612_3_gram16_right : Option (Grid 12) := box30612_3_gram16_rightRows.map Grid.ofRows
private theorem box30612_3_gram16_right_eq : splitChild? row30612Orientation.signs box30612_3_gram16_run0 0 0 8 10 (-69685450903132) true = box30612_3_gram16_right := by decide +kernel

private def box30612_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram16_left.bind (run row30612Orientation.signs 3 0x809374a882a7))).map Grid.toRows)
private def box30612_3_gram17_run0 : Option (Grid 12) := box30612_3_gram17_run0Rows.map Grid.ofRows
private theorem box30612_3_gram17_run0_eq : (box30612_3_gram16_left.bind (run row30612Orientation.signs 3 0x809374a882a7)) = box30612_3_gram17_run0 := by decide +kernel

private theorem box30612_3_gram17_run : box30612_3_gram16_left.bind (run row30612Orientation.signs 3 0x809374a882a7) = box30612_3_gram17_run0 :=
  box30612_3_gram17_run0_eq

private def box30612_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram17_run0 0 0 8 9 (151587337712549) false).map Grid.toRows)
private def box30612_3_gram17_left : Option (Grid 12) := box30612_3_gram17_leftRows.map Grid.ofRows
private theorem box30612_3_gram17_left_eq : splitChild? row30612Orientation.signs box30612_3_gram17_run0 0 0 8 9 (151587337712549) false = box30612_3_gram17_left := by decide +kernel

private def box30612_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram17_run0 0 0 8 9 (151587337712549) true).map Grid.toRows)
private def box30612_3_gram17_right : Option (Grid 12) := box30612_3_gram17_rightRows.map Grid.ofRows
private theorem box30612_3_gram17_right_eq : splitChild? row30612Orientation.signs box30612_3_gram17_run0 0 0 8 9 (151587337712549) true = box30612_3_gram17_right := by decide +kernel

private def box30612_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram17_left.bind (run row30612Orientation.signs 32 0x71847084809374809064809370b294a2a2879064b093908394a2b092806181608640423082b932b992a68093a28782b992a6906494a2a2874287423082b932b992a6a28781647082816086b982b9b6a792a676a2a28782b9b398))).map Grid.toRows)
private def box30612_3_gram18_run0 : Option (Grid 12) := box30612_3_gram18_run0Rows.map Grid.ofRows
private theorem box30612_3_gram18_run0_eq : (box30612_3_gram17_left.bind (run row30612Orientation.signs 32 0x71847084809374809064809370b294a2a2879064b093908394a2b092806181608640423082b932b992a68093a28782b992a6906494a2a2874287423082b932b992a6a28781647082816086b982b9b6a792a676a2a28782b9b398)) = box30612_3_gram18_run0 := by decide +kernel

private def box30612_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram18_run0.bind (run row30612Orientation.signs 13 0x71847084809374809064809370b294a2a2879064b093908394a2))).map Grid.toRows)
private def box30612_3_gram18_run32 : Option (Grid 12) := box30612_3_gram18_run32Rows.map Grid.ofRows
private theorem box30612_3_gram18_run32_eq : (box30612_3_gram18_run0.bind (run row30612Orientation.signs 13 0x71847084809374809064809370b294a2a2879064b093908394a2)) = box30612_3_gram18_run32 := by decide +kernel

private theorem box30612_3_gram18_run : box30612_3_gram17_left.bind (run row30612Orientation.signs 45 0x71847084809374809064809370b294a2a2879064b093908394a2b092806181608640423082b932b992a68093a28782b992a6906494a2a2874287423082b932b992a6a28781647082816086b982b9b6a792a676a2a28782b9b398) = box30612_3_gram18_run32 :=
  run_from_eq row30612Orientation.signs 32 13 0x71847084809374809064809370b294a2a2879064b093908394a2b092806181608640423082b932b992a68093a28782b992a6906494a2a2874287423082b932b992a6a28781647082816086b982b9b6a792a676a2a28782b9b398 box30612_3_gram18_run0_eq (box30612_3_gram18_run32_eq)

private def box30612_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram18_run32 0 0 8 10 (-92325316922573) false).map Grid.toRows)
private def box30612_3_gram18_left : Option (Grid 12) := box30612_3_gram18_leftRows.map Grid.ofRows
private theorem box30612_3_gram18_left_eq : splitChild? row30612Orientation.signs box30612_3_gram18_run32 0 0 8 10 (-92325316922573) false = box30612_3_gram18_left := by decide +kernel

private def box30612_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_3_gram18_run32 0 0 8 10 (-92325316922573) true).map Grid.toRows)
private def box30612_3_gram18_right : Option (Grid 12) := box30612_3_gram18_rightRows.map Grid.ofRows
private theorem box30612_3_gram18_right_eq : splitChild? row30612Orientation.signs box30612_3_gram18_run32 0 0 8 10 (-92325316922573) true = box30612_3_gram18_right := by decide +kernel

private def box30612_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram18_left.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_3_gram19_run0 : Option (Grid 12) := box30612_3_gram19_run0Rows.map Grid.ofRows
private theorem box30612_3_gram19_run0_eq : (box30612_3_gram18_left.bind (run row30612Orientation.signs 1 0xa098)) = box30612_3_gram19_run0 := by decide +kernel

private theorem box30612_3_gram19_run : box30612_3_gram18_left.bind (run row30612Orientation.signs 1 0xa098) = box30612_3_gram19_run0 :=
  box30612_3_gram19_run0_eq

def box30612_3_gram19 : Tree 12 := .close 1 0xa098
private theorem box30612_3_gram19_checked : box30612_3_gram19.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box30612_3_gram19_run (by decide +kernel)

private def box30612_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram18_right.bind (run row30612Orientation.signs 18 0x431031b8b1a84096b17571849083b342b481806181ba94a8b1a8b175a184816071603240))).map Grid.toRows)
private def box30612_3_gram20_run0 : Option (Grid 12) := box30612_3_gram20_run0Rows.map Grid.ofRows
private theorem box30612_3_gram20_run0_eq : (box30612_3_gram18_right.bind (run row30612Orientation.signs 18 0x431031b8b1a84096b17571849083b342b481806181ba94a8b1a8b175a184816071603240)) = box30612_3_gram20_run0 := by decide +kernel

private theorem box30612_3_gram20_run : box30612_3_gram18_right.bind (run row30612Orientation.signs 18 0x431031b8b1a84096b17571849083b342b481806181ba94a8b1a8b175a184816071603240) = box30612_3_gram20_run0 :=
  box30612_3_gram20_run0_eq

def box30612_3_gram20 : Tree 12 := .close 18 0x431031b8b1a84096b17571849083b342b481806181ba94a8b1a8b175a184816071603240
private theorem box30612_3_gram20_checked : box30612_3_gram20.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30612_3_gram20_run (by decide +kernel)

def box30612_3_gram18 : Tree 12 := .split 45 0x71847084809374809064809370b294a2a2879064b093908394a2b092806181608640423082b932b992a68093a28782b992a6906494a2a2874287423082b932b992a6a28781647082816086b982b9b6a792a676a2a28782b9b398 8 10 (-92325316922573) box30612_3_gram19 box30612_3_gram20
private theorem box30612_3_gram18_checked : box30612_3_gram18.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30612_3_gram18_run box30612_3_gram18_left_eq box30612_3_gram18_right_eq box30612_3_gram19_checked box30612_3_gram20_checked

private def box30612_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram17_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_3_gram21_run0 : Option (Grid 12) := box30612_3_gram21_run0Rows.map Grid.ofRows
private theorem box30612_3_gram21_run0_eq : (box30612_3_gram17_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_3_gram21_run0 := by decide +kernel

private theorem box30612_3_gram21_run : box30612_3_gram17_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_3_gram21_run0 :=
  box30612_3_gram21_run0_eq

def box30612_3_gram21 : Tree 12 := .close 1 0xa098
private theorem box30612_3_gram21_checked : box30612_3_gram21.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box30612_3_gram21_run (by decide +kernel)

def box30612_3_gram17 : Tree 12 := .split 3 0x809374a882a7 8 9 (151587337712549) box30612_3_gram18 box30612_3_gram21
private theorem box30612_3_gram17_checked : box30612_3_gram17.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30612_3_gram17_run box30612_3_gram17_left_eq box30612_3_gram17_right_eq box30612_3_gram18_checked box30612_3_gram21_checked

private def box30612_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_3_gram16_right.bind (run row30612Orientation.signs 26 0x9853534185ba95b853b843b885a754a7a596b394a87498749583534198ba94b853b875a8b4a874a885a7b4a754a7a87485ba74a8))).map Grid.toRows)
private def box30612_3_gram22_run0 : Option (Grid 12) := box30612_3_gram22_run0Rows.map Grid.ofRows
private theorem box30612_3_gram22_run0_eq : (box30612_3_gram16_right.bind (run row30612Orientation.signs 26 0x9853534185ba95b853b843b885a754a7a596b394a87498749583534198ba94b853b875a8b4a874a885a7b4a754a7a87485ba74a8)) = box30612_3_gram22_run0 := by decide +kernel

private theorem box30612_3_gram22_run : box30612_3_gram16_right.bind (run row30612Orientation.signs 26 0x9853534185ba95b853b843b885a754a7a596b394a87498749583534198ba94b853b875a8b4a874a885a7b4a754a7a87485ba74a8) = box30612_3_gram22_run0 :=
  box30612_3_gram22_run0_eq

def box30612_3_gram22 : Tree 12 := .close 26 0x9853534185ba95b853b843b885a754a7a596b394a87498749583534198ba94b853b875a8b4a874a885a7b4a754a7a87485ba74a8
private theorem box30612_3_gram22_checked : box30612_3_gram22.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box30612_3_gram22_run (by decide +kernel)

def box30612_3_gram16 : Tree 12 := .split 3 0x869490649483 8 10 (-69685450903132) box30612_3_gram17 box30612_3_gram22
private theorem box30612_3_gram16_checked : box30612_3_gram16.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30612_3_gram16_run box30612_3_gram16_left_eq box30612_3_gram16_right_eq box30612_3_gram17_checked box30612_3_gram22_checked

def box30612_3_gram2 : Tree 12 := .split 2 0x42a774a8 8 9 (113523452323222) box30612_3_gram3 box30612_3_gram16
private theorem box30612_3_gram2_checked : box30612_3_gram2.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30612_3_gram2_run box30612_3_gram2_left_eq box30612_3_gram2_right_eq box30612_3_gram3_checked box30612_3_gram16_checked

def box30612_3_gram0 : Tree 12 := .split 12 0x42a776a295b7a2b7a897a29774a39463406395b240613160 8 10 (-114965182942013) box30612_3_gram1 box30612_3_gram2
private theorem box30612_3_gram0_checked : box30612_3_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_3_start = true :=
  Tree.checkToFrom_split_eq box30612_3_gram0_run box30612_3_gram0_left_eq box30612_3_gram0_right_eq box30612_3_gram1_checked box30612_3_gram2_checked

def box30612_3 : CoherenceTree 12 := .box box30612_3_gram0

theorem box30612_3_checked : box30612_3.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30612_3_gram0)
    box30612_3_start_eq box30612_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
