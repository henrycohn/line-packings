module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box21980_7_start : Option (Grid 12) := box21980_7_startRows.map Grid.ofRows
private theorem box21980_7_start_eq : (some (angleStart row21980Pattern row21980Cuts (207482242207841, 207851678114774))) = box21980_7_start := by decide +kernel

private def box21980_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_start.bind (run row21980Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21980_7_gram0_run0 : Option (Grid 12) := box21980_7_gram0_run0Rows.map Grid.ofRows
private theorem box21980_7_gram0_run0_eq : (box21980_7_start.bind (run row21980Orientation.signs 1 0x7385)) = box21980_7_gram0_run0 := by decide +kernel

private theorem box21980_7_gram0_run : box21980_7_start.bind (run row21980Orientation.signs 1 0x7385) = box21980_7_gram0_run0 :=
  box21980_7_gram0_run0_eq

private def box21980_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram0_run0 0 0 1 6 (-96909599455455) false).map Grid.toRows)
private def box21980_7_gram0_left : Option (Grid 12) := box21980_7_gram0_leftRows.map Grid.ofRows
private theorem box21980_7_gram0_left_eq : splitChild? row21980Orientation.signs box21980_7_gram0_run0 0 0 1 6 (-96909599455455) false = box21980_7_gram0_left := by decide +kernel

private def box21980_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram0_run0 0 0 1 6 (-96909599455455) true).map Grid.toRows)
private def box21980_7_gram0_right : Option (Grid 12) := box21980_7_gram0_rightRows.map Grid.ofRows
private theorem box21980_7_gram0_right_eq : splitChild? row21980Orientation.signs box21980_7_gram0_run0 0 0 1 6 (-96909599455455) true = box21980_7_gram0_right := by decide +kernel

private def box21980_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram0_left.bind (run row21980Orientation.signs 4 0x2130321021533210))).map Grid.toRows)
private def box21980_7_gram1_run0 : Option (Grid 12) := box21980_7_gram1_run0Rows.map Grid.ofRows
private theorem box21980_7_gram1_run0_eq : (box21980_7_gram0_left.bind (run row21980Orientation.signs 4 0x2130321021533210)) = box21980_7_gram1_run0 := by decide +kernel

private theorem box21980_7_gram1_run : box21980_7_gram0_left.bind (run row21980Orientation.signs 4 0x2130321021533210) = box21980_7_gram1_run0 :=
  box21980_7_gram1_run0_eq

private def box21980_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram1_run0 0 0 1 2 (84284520523387) false).map Grid.toRows)
private def box21980_7_gram1_left : Option (Grid 12) := box21980_7_gram1_leftRows.map Grid.ofRows
private theorem box21980_7_gram1_left_eq : splitChild? row21980Orientation.signs box21980_7_gram1_run0 0 0 1 2 (84284520523387) false = box21980_7_gram1_left := by decide +kernel

private def box21980_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram1_run0 0 0 1 2 (84284520523387) true).map Grid.toRows)
private def box21980_7_gram1_right : Option (Grid 12) := box21980_7_gram1_rightRows.map Grid.ofRows
private theorem box21980_7_gram1_right_eq : splitChild? row21980Orientation.signs box21980_7_gram1_run0 0 0 1 2 (84284520523387) true = box21980_7_gram1_right := by decide +kernel

private def box21980_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram1_left.bind (run row21980Orientation.signs 17 0xb352321063b9b1a52153b352a152b251b6415321b1a561a52153a152a14270323251))).map Grid.toRows)
private def box21980_7_gram2_run0 : Option (Grid 12) := box21980_7_gram2_run0Rows.map Grid.ofRows
private theorem box21980_7_gram2_run0_eq : (box21980_7_gram1_left.bind (run row21980Orientation.signs 17 0xb352321063b9b1a52153b352a152b251b6415321b1a561a52153a152a14270323251)) = box21980_7_gram2_run0 := by decide +kernel

private theorem box21980_7_gram2_run : box21980_7_gram1_left.bind (run row21980Orientation.signs 17 0xb352321063b9b1a52153b352a152b251b6415321b1a561a52153a152a14270323251) = box21980_7_gram2_run0 :=
  box21980_7_gram2_run0_eq

private def box21980_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram2_run0 0 0 1 6 (-132179528032909) false).map Grid.toRows)
private def box21980_7_gram2_left : Option (Grid 12) := box21980_7_gram2_leftRows.map Grid.ofRows
private theorem box21980_7_gram2_left_eq : splitChild? row21980Orientation.signs box21980_7_gram2_run0 0 0 1 6 (-132179528032909) false = box21980_7_gram2_left := by decide +kernel

private def box21980_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram2_run0 0 0 1 6 (-132179528032909) true).map Grid.toRows)
private def box21980_7_gram2_right : Option (Grid 12) := box21980_7_gram2_rightRows.map Grid.ofRows
private theorem box21980_7_gram2_right_eq : splitChild? row21980Orientation.signs box21980_7_gram2_run0 0 0 1 6 (-132179528032909) true = box21980_7_gram2_right := by decide +kernel

private def box21980_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram2_left.bind (run row21980Orientation.signs 7 0x653165b963b995636351b6416531))).map Grid.toRows)
private def box21980_7_gram3_run0 : Option (Grid 12) := box21980_7_gram3_run0Rows.map Grid.ofRows
private theorem box21980_7_gram3_run0_eq : (box21980_7_gram2_left.bind (run row21980Orientation.signs 7 0x653165b963b995636351b6416531)) = box21980_7_gram3_run0 := by decide +kernel

private theorem box21980_7_gram3_run : box21980_7_gram2_left.bind (run row21980Orientation.signs 7 0x653165b963b995636351b6416531) = box21980_7_gram3_run0 :=
  box21980_7_gram3_run0_eq

def box21980_7_gram3 : Tree 12 := .close 7 0x653165b963b995636351b6416531
private theorem box21980_7_gram3_checked : box21980_7_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram3_run (by decide +kernel)

private theorem box21980_7_gram4_run : box21980_7_gram2_right.bind (run row21980Orientation.signs 0 0x0) = box21980_7_gram2_right :=
  run_from_zero row21980Orientation.signs 0 box21980_7_gram2_right

private def box21980_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram2_right 0 0 1 6 (-114544563744182) false).map Grid.toRows)
private def box21980_7_gram4_left : Option (Grid 12) := box21980_7_gram4_leftRows.map Grid.ofRows
private theorem box21980_7_gram4_left_eq : splitChild? row21980Orientation.signs box21980_7_gram2_right 0 0 1 6 (-114544563744182) false = box21980_7_gram4_left := by decide +kernel

private def box21980_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram2_right 0 0 1 6 (-114544563744182) true).map Grid.toRows)
private def box21980_7_gram4_right : Option (Grid 12) := box21980_7_gram4_rightRows.map Grid.ofRows
private theorem box21980_7_gram4_right_eq : splitChild? row21980Orientation.signs box21980_7_gram2_right 0 0 1 6 (-114544563744182) true = box21980_7_gram4_right := by decide +kernel

private def box21980_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram4_left.bind (run row21980Orientation.signs 6 0x7062603163b954616351b641))).map Grid.toRows)
private def box21980_7_gram5_run0 : Option (Grid 12) := box21980_7_gram5_run0Rows.map Grid.ofRows
private theorem box21980_7_gram5_run0_eq : (box21980_7_gram4_left.bind (run row21980Orientation.signs 6 0x7062603163b954616351b641)) = box21980_7_gram5_run0 := by decide +kernel

private theorem box21980_7_gram5_run : box21980_7_gram4_left.bind (run row21980Orientation.signs 6 0x7062603163b954616351b641) = box21980_7_gram5_run0 :=
  box21980_7_gram5_run0_eq

private def box21980_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram5_run0 0 0 1 2 (69096919667399) false).map Grid.toRows)
private def box21980_7_gram5_left : Option (Grid 12) := box21980_7_gram5_leftRows.map Grid.ofRows
private theorem box21980_7_gram5_left_eq : splitChild? row21980Orientation.signs box21980_7_gram5_run0 0 0 1 2 (69096919667399) false = box21980_7_gram5_left := by decide +kernel

private def box21980_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram5_run0 0 0 1 2 (69096919667399) true).map Grid.toRows)
private def box21980_7_gram5_right : Option (Grid 12) := box21980_7_gram5_rightRows.map Grid.ofRows
private theorem box21980_7_gram5_right_eq : splitChild? row21980Orientation.signs box21980_7_gram5_run0 0 0 1 2 (69096919667399) true = box21980_7_gram5_right := by decide +kernel

private def box21980_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram5_left.bind (run row21980Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21980_7_gram6_run0 : Option (Grid 12) := box21980_7_gram6_run0Rows.map Grid.ofRows
private theorem box21980_7_gram6_run0_eq : (box21980_7_gram5_left.bind (run row21980Orientation.signs 2 0x31203251)) = box21980_7_gram6_run0 := by decide +kernel

private theorem box21980_7_gram6_run : box21980_7_gram5_left.bind (run row21980Orientation.signs 2 0x31203251) = box21980_7_gram6_run0 :=
  box21980_7_gram6_run0_eq

def box21980_7_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21980_7_gram6_checked : box21980_7_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram6_run (by decide +kernel)

private def box21980_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram5_right.bind (run row21980Orientation.signs 32 0x21a821a5a1648263a6328132827163b9a382b352813271328271b641b296b4a5b1a5867592637362a152a142753281327132b64165315431923163b98273426391637362b3524361b25163b9a2b5b1a5b352a152b251432171203210))).map Grid.toRows)
private def box21980_7_gram7_run0 : Option (Grid 12) := box21980_7_gram7_run0Rows.map Grid.ofRows
private theorem box21980_7_gram7_run0_eq : (box21980_7_gram5_right.bind (run row21980Orientation.signs 32 0x21a821a5a1648263a6328132827163b9a382b352813271328271b641b296b4a5b1a5867592637362a152a142753281327132b64165315431923163b98273426391637362b3524361b25163b9a2b5b1a5b352a152b251432171203210)) = box21980_7_gram7_run0 := by decide +kernel

private def box21980_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram7_run0.bind (run row21980Orientation.signs 14 0x21a821a5a1648263a6328132827163b9a382b352813271328271b641))).map Grid.toRows)
private def box21980_7_gram7_run32 : Option (Grid 12) := box21980_7_gram7_run32Rows.map Grid.ofRows
private theorem box21980_7_gram7_run32_eq : (box21980_7_gram7_run0.bind (run row21980Orientation.signs 14 0x21a821a5a1648263a6328132827163b9a382b352813271328271b641)) = box21980_7_gram7_run32 := by decide +kernel

private theorem box21980_7_gram7_run : box21980_7_gram5_right.bind (run row21980Orientation.signs 46 0x21a821a5a1648263a6328132827163b9a382b352813271328271b641b296b4a5b1a5867592637362a152a142753281327132b64165315431923163b98273426391637362b3524361b25163b9a2b5b1a5b352a152b251432171203210) = box21980_7_gram7_run32 :=
  run_from_eq row21980Orientation.signs 32 14 0x21a821a5a1648263a6328132827163b9a382b352813271328271b641b296b4a5b1a5867592637362a152a142753281327132b64165315431923163b98273426391637362b3524361b25163b9a2b5b1a5b352a152b251432171203210 box21980_7_gram7_run0_eq (box21980_7_gram7_run32_eq)

def box21980_7_gram7 : Tree 12 := .close 46 0x21a821a5a1648263a6328132827163b9a382b352813271328271b641b296b4a5b1a5867592637362a152a142753281327132b64165315431923163b98273426391637362b3524361b25163b9a2b5b1a5b352a152b251432171203210
private theorem box21980_7_gram7_checked : box21980_7_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21980_7_gram7_run (by decide +kernel)

def box21980_7_gram5 : Tree 12 := .split 6 0x7062603163b954616351b641 1 2 (69096919667399) box21980_7_gram6 box21980_7_gram7
private theorem box21980_7_gram5_checked : box21980_7_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21980_7_gram5_run box21980_7_gram5_left_eq box21980_7_gram5_right_eq box21980_7_gram6_checked box21980_7_gram7_checked

private def box21980_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram4_right.bind (run row21980Orientation.signs 5 0x70626031631063b9b641))).map Grid.toRows)
private def box21980_7_gram8_run0 : Option (Grid 12) := box21980_7_gram8_run0Rows.map Grid.ofRows
private theorem box21980_7_gram8_run0_eq : (box21980_7_gram4_right.bind (run row21980Orientation.signs 5 0x70626031631063b9b641)) = box21980_7_gram8_run0 := by decide +kernel

private theorem box21980_7_gram8_run : box21980_7_gram4_right.bind (run row21980Orientation.signs 5 0x70626031631063b9b641) = box21980_7_gram8_run0 :=
  box21980_7_gram8_run0_eq

private def box21980_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram8_run0 0 0 1 2 (69096919667399) false).map Grid.toRows)
private def box21980_7_gram8_left : Option (Grid 12) := box21980_7_gram8_leftRows.map Grid.ofRows
private theorem box21980_7_gram8_left_eq : splitChild? row21980Orientation.signs box21980_7_gram8_run0 0 0 1 2 (69096919667399) false = box21980_7_gram8_left := by decide +kernel

private def box21980_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram8_run0 0 0 1 2 (69096919667399) true).map Grid.toRows)
private def box21980_7_gram8_right : Option (Grid 12) := box21980_7_gram8_rightRows.map Grid.ofRows
private theorem box21980_7_gram8_right_eq : splitChild? row21980Orientation.signs box21980_7_gram8_run0 0 0 1 2 (69096919667399) true = box21980_7_gram8_right := by decide +kernel

private def box21980_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram8_left.bind (run row21980Orientation.signs 1 0x6321))).map Grid.toRows)
private def box21980_7_gram9_run0 : Option (Grid 12) := box21980_7_gram9_run0Rows.map Grid.ofRows
private theorem box21980_7_gram9_run0_eq : (box21980_7_gram8_left.bind (run row21980Orientation.signs 1 0x6321)) = box21980_7_gram9_run0 := by decide +kernel

private theorem box21980_7_gram9_run : box21980_7_gram8_left.bind (run row21980Orientation.signs 1 0x6321) = box21980_7_gram9_run0 :=
  box21980_7_gram9_run0_eq

def box21980_7_gram9 : Tree 12 := .close 1 0x6321
private theorem box21980_7_gram9_checked : box21980_7_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram9_run (by decide +kernel)

private def box21980_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram8_right.bind (run row21980Orientation.signs 29 0x316063b961b9b3a5b1a5b6939163a382a182a342813282714361b6416321631063b9a2b5b1a561727162a15281328271b251b321532171203210))).map Grid.toRows)
private def box21980_7_gram10_run0 : Option (Grid 12) := box21980_7_gram10_run0Rows.map Grid.ofRows
private theorem box21980_7_gram10_run0_eq : (box21980_7_gram8_right.bind (run row21980Orientation.signs 29 0x316063b961b9b3a5b1a5b6939163a382a182a342813282714361b6416321631063b9a2b5b1a561727162a15281328271b251b321532171203210)) = box21980_7_gram10_run0 := by decide +kernel

private theorem box21980_7_gram10_run : box21980_7_gram8_right.bind (run row21980Orientation.signs 29 0x316063b961b9b3a5b1a5b6939163a382a182a342813282714361b6416321631063b9a2b5b1a561727162a15281328271b251b321532171203210) = box21980_7_gram10_run0 :=
  box21980_7_gram10_run0_eq

def box21980_7_gram10 : Tree 12 := .close 29 0x316063b961b9b3a5b1a5b6939163a382a182a342813282714361b6416321631063b9a2b5b1a561727162a15281328271b251b321532171203210
private theorem box21980_7_gram10_checked : box21980_7_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box21980_7_gram10_run (by decide +kernel)

def box21980_7_gram8 : Tree 12 := .split 5 0x70626031631063b9b641 1 2 (69096919667399) box21980_7_gram9 box21980_7_gram10
private theorem box21980_7_gram8_checked : box21980_7_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21980_7_gram8_run box21980_7_gram8_left_eq box21980_7_gram8_right_eq box21980_7_gram9_checked box21980_7_gram10_checked

def box21980_7_gram4 : Tree 12 := .split 0 0x0 1 6 (-114544563744182) box21980_7_gram5 box21980_7_gram8
private theorem box21980_7_gram4_checked : box21980_7_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box21980_7_gram4_run box21980_7_gram4_left_eq box21980_7_gram4_right_eq box21980_7_gram5_checked box21980_7_gram8_checked

def box21980_7_gram2 : Tree 12 := .split 17 0xb352321063b9b1a52153b352a152b251b6415321b1a561a52153a152a14270323251 1 6 (-132179528032909) box21980_7_gram3 box21980_7_gram4
private theorem box21980_7_gram2_checked : box21980_7_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box21980_7_gram2_run box21980_7_gram2_left_eq box21980_7_gram2_right_eq box21980_7_gram3_checked box21980_7_gram4_checked

private def box21980_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram1_right.bind (run row21980Orientation.signs 21 0xb3215321432194603210a14270324051b241542150212130321021303210213032105432432121303210))).map Grid.toRows)
private def box21980_7_gram11_run0 : Option (Grid 12) := box21980_7_gram11_run0Rows.map Grid.ofRows
private theorem box21980_7_gram11_run0_eq : (box21980_7_gram1_right.bind (run row21980Orientation.signs 21 0xb3215321432194603210a14270324051b241542150212130321021303210213032105432432121303210)) = box21980_7_gram11_run0 := by decide +kernel

private theorem box21980_7_gram11_run : box21980_7_gram1_right.bind (run row21980Orientation.signs 21 0xb3215321432194603210a14270324051b241542150212130321021303210213032105432432121303210) = box21980_7_gram11_run0 :=
  box21980_7_gram11_run0_eq

private def box21980_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram11_run0 0 0 1 6 (-127199202733820) false).map Grid.toRows)
private def box21980_7_gram11_left : Option (Grid 12) := box21980_7_gram11_leftRows.map Grid.ofRows
private theorem box21980_7_gram11_left_eq : splitChild? row21980Orientation.signs box21980_7_gram11_run0 0 0 1 6 (-127199202733820) false = box21980_7_gram11_left := by decide +kernel

private def box21980_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram11_run0 0 0 1 6 (-127199202733820) true).map Grid.toRows)
private def box21980_7_gram11_right : Option (Grid 12) := box21980_7_gram11_rightRows.map Grid.ofRows
private theorem box21980_7_gram11_right_eq : splitChild? row21980Orientation.signs box21980_7_gram11_run0 0 0 1 6 (-127199202733820) true = box21980_7_gram11_right := by decide +kernel

private def box21980_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram11_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_7_gram12_run0 : Option (Grid 12) := box21980_7_gram12_run0Rows.map Grid.ofRows
private theorem box21980_7_gram12_run0_eq : (box21980_7_gram11_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_7_gram12_run0 := by decide +kernel

private theorem box21980_7_gram12_run : box21980_7_gram11_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_7_gram12_run0 :=
  box21980_7_gram12_run0_eq

def box21980_7_gram12 : Tree 12 := .close 1 0x6021
private theorem box21980_7_gram12_checked : box21980_7_gram12.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram12_run (by decide +kernel)

private def box21980_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram11_right.bind (run row21980Orientation.signs 2 0x63b9b641))).map Grid.toRows)
private def box21980_7_gram13_run0 : Option (Grid 12) := box21980_7_gram13_run0Rows.map Grid.ofRows
private theorem box21980_7_gram13_run0_eq : (box21980_7_gram11_right.bind (run row21980Orientation.signs 2 0x63b9b641)) = box21980_7_gram13_run0 := by decide +kernel

private theorem box21980_7_gram13_run : box21980_7_gram11_right.bind (run row21980Orientation.signs 2 0x63b9b641) = box21980_7_gram13_run0 :=
  box21980_7_gram13_run0_eq

private def box21980_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram13_run0 0 0 1 6 (-112054401094638) false).map Grid.toRows)
private def box21980_7_gram13_left : Option (Grid 12) := box21980_7_gram13_leftRows.map Grid.ofRows
private theorem box21980_7_gram13_left_eq : splitChild? row21980Orientation.signs box21980_7_gram13_run0 0 0 1 6 (-112054401094638) false = box21980_7_gram13_left := by decide +kernel

private def box21980_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram13_run0 0 0 1 6 (-112054401094638) true).map Grid.toRows)
private def box21980_7_gram13_right : Option (Grid 12) := box21980_7_gram13_rightRows.map Grid.ofRows
private theorem box21980_7_gram13_right_eq : splitChild? row21980Orientation.signs box21980_7_gram13_run0 0 0 1 6 (-112054401094638) true = box21980_7_gram13_right := by decide +kernel

private def box21980_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram13_left.bind (run row21980Orientation.signs 32 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b24063b9b0969043b05243614051b6416031b321946063b9b296b1a5a165924390436532543243614051b6416031b32163b9b1a5a1655432658154614361b6416321))).map Grid.toRows)
private def box21980_7_gram14_run0 : Option (Grid 12) := box21980_7_gram14_run0Rows.map Grid.ofRows
private theorem box21980_7_gram14_run0_eq : (box21980_7_gram13_left.bind (run row21980Orientation.signs 32 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b24063b9b0969043b05243614051b6416031b321946063b9b296b1a5a165924390436532543243614051b6416031b32163b9b1a5a1655432658154614361b6416321)) = box21980_7_gram14_run0 := by decide +kernel

private def box21980_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram14_run0.bind (run row21980Orientation.signs 32 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b240))).map Grid.toRows)
private def box21980_7_gram14_run32 : Option (Grid 12) := box21980_7_gram14_run32Rows.map Grid.ofRows
private theorem box21980_7_gram14_run32_eq : (box21980_7_gram14_run0.bind (run row21980Orientation.signs 32 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b240)) = box21980_7_gram14_run32 := by decide +kernel

private def box21980_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram14_run32.bind (run row21980Orientation.signs 32 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051))).map Grid.toRows)
private def box21980_7_gram14_run64 : Option (Grid 12) := box21980_7_gram14_run64Rows.map Grid.ofRows
private theorem box21980_7_gram14_run64_eq : (box21980_7_gram14_run32.bind (run row21980Orientation.signs 32 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051)) = box21980_7_gram14_run64 := by decide +kernel

private def box21980_7_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram14_run64.bind (run row21980Orientation.signs 7 0x63b5b365b39465325361654194b0))).map Grid.toRows)
private def box21980_7_gram14_run96 : Option (Grid 12) := box21980_7_gram14_run96Rows.map Grid.ofRows
private theorem box21980_7_gram14_run96_eq : (box21980_7_gram14_run64.bind (run row21980Orientation.signs 7 0x63b5b365b39465325361654194b0)) = box21980_7_gram14_run96 := by decide +kernel

private theorem box21980_7_gram14_run : box21980_7_gram13_left.bind (run row21980Orientation.signs 103 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b24063b9b0969043b05243614051b6416031b321946063b9b296b1a5a165924390436532543243614051b6416031b32163b9b1a5a1655432658154614361b6416321) = box21980_7_gram14_run96 :=
  run_from_eq row21980Orientation.signs 32 71 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b24063b9b0969043b05243614051b6416031b321946063b9b296b1a5a165924390436532543243614051b6416031b32163b9b1a5a1655432658154614361b6416321 box21980_7_gram14_run0_eq (run_from_eq row21980Orientation.signs 32 39 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b240 box21980_7_gram14_run32_eq (run_from_eq row21980Orientation.signs 32 7 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051 box21980_7_gram14_run64_eq (box21980_7_gram14_run96_eq)))

def box21980_7_gram14 : Tree 12 := .close 103 0x63b5b365b39465325361654194b0b690b4909460b64054ba63b9b065b0949043b352653253614361405194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265325432536143614051b641603194b0b6909460b24063b9b1a5a165b0949043b352b0526532543243614051b6419460b24063b9b1a5a165b0949043b352b0526532543243619460b24063b9b0969043b05243614051b6416031b321946063b9b296b1a5a165924390436532543243614051b6416031b32163b9b1a5a1655432658154614361b6416321
private theorem box21980_7_gram14_checked : box21980_7_gram14.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram14_run (by decide +kernel)

private def box21980_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram13_right.bind (run row21980Orientation.signs 7 0x946063104051603163b95461b641))).map Grid.toRows)
private def box21980_7_gram15_run0 : Option (Grid 12) := box21980_7_gram15_run0Rows.map Grid.ofRows
private theorem box21980_7_gram15_run0_eq : (box21980_7_gram13_right.bind (run row21980Orientation.signs 7 0x946063104051603163b95461b641)) = box21980_7_gram15_run0 := by decide +kernel

private theorem box21980_7_gram15_run : box21980_7_gram13_right.bind (run row21980Orientation.signs 7 0x946063104051603163b95461b641) = box21980_7_gram15_run0 :=
  box21980_7_gram15_run0_eq

private def box21980_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram15_run0 0 0 1 2 (94381462146798) false).map Grid.toRows)
private def box21980_7_gram15_left : Option (Grid 12) := box21980_7_gram15_leftRows.map Grid.ofRows
private theorem box21980_7_gram15_left_eq : splitChild? row21980Orientation.signs box21980_7_gram15_run0 0 0 1 2 (94381462146798) false = box21980_7_gram15_left := by decide +kernel

private def box21980_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram15_run0 0 0 1 2 (94381462146798) true).map Grid.toRows)
private def box21980_7_gram15_right : Option (Grid 12) := box21980_7_gram15_rightRows.map Grid.ofRows
private theorem box21980_7_gram15_right_eq : splitChild? row21980Orientation.signs box21980_7_gram15_run0 0 0 1 2 (94381462146798) true = box21980_7_gram15_right := by decide +kernel

private def box21980_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram15_left.bind (run row21980Orientation.signs 29 0x316063b9b352b640b210b065b09490436532436194b0b690946063b9b096b1a5b6939043b352a152b052a1424051b24154215321432150213210))).map Grid.toRows)
private def box21980_7_gram16_run0 : Option (Grid 12) := box21980_7_gram16_run0Rows.map Grid.ofRows
private theorem box21980_7_gram16_run0_eq : (box21980_7_gram15_left.bind (run row21980Orientation.signs 29 0x316063b9b352b640b210b065b09490436532436194b0b690946063b9b096b1a5b6939043b352a152b052a1424051b24154215321432150213210)) = box21980_7_gram16_run0 := by decide +kernel

private theorem box21980_7_gram16_run : box21980_7_gram15_left.bind (run row21980Orientation.signs 29 0x316063b9b352b640b210b065b09490436532436194b0b690946063b9b096b1a5b6939043b352a152b052a1424051b24154215321432150213210) = box21980_7_gram16_run0 :=
  box21980_7_gram16_run0_eq

def box21980_7_gram16 : Tree 12 := .close 29 0x316063b9b352b640b210b065b09490436532436194b0b690946063b9b096b1a5b6939043b352a152b052a1424051b24154215321432150213210
private theorem box21980_7_gram16_checked : box21980_7_gram16.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram16_run (by decide +kernel)

private def box21980_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram15_right.bind (run row21980Orientation.signs 32 0xb064b6936372b35240517321b210321063b9b396b065b094b69390436372b35265324361542173215321432194b09460b640b24021307120321063b9b096b352b0524051b24154215321502121303210))).map Grid.toRows)
private def box21980_7_gram17_run0 : Option (Grid 12) := box21980_7_gram17_run0Rows.map Grid.ofRows
private theorem box21980_7_gram17_run0_eq : (box21980_7_gram15_right.bind (run row21980Orientation.signs 32 0xb064b6936372b35240517321b210321063b9b396b065b094b69390436372b35265324361542173215321432194b09460b640b24021307120321063b9b096b352b0524051b24154215321502121303210)) = box21980_7_gram17_run0 := by decide +kernel

private def box21980_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram17_run0.bind (run row21980Orientation.signs 8 0xb064b6936372b35240517321b2103210))).map Grid.toRows)
private def box21980_7_gram17_run32 : Option (Grid 12) := box21980_7_gram17_run32Rows.map Grid.ofRows
private theorem box21980_7_gram17_run32_eq : (box21980_7_gram17_run0.bind (run row21980Orientation.signs 8 0xb064b6936372b35240517321b2103210)) = box21980_7_gram17_run32 := by decide +kernel

private theorem box21980_7_gram17_run : box21980_7_gram15_right.bind (run row21980Orientation.signs 40 0xb064b6936372b35240517321b210321063b9b396b065b094b69390436372b35265324361542173215321432194b09460b640b24021307120321063b9b096b352b0524051b24154215321502121303210) = box21980_7_gram17_run32 :=
  run_from_eq row21980Orientation.signs 32 8 0xb064b6936372b35240517321b210321063b9b396b065b094b69390436372b35265324361542173215321432194b09460b640b24021307120321063b9b096b352b0524051b24154215321502121303210 box21980_7_gram17_run0_eq (box21980_7_gram17_run32_eq)

def box21980_7_gram17 : Tree 12 := .close 40 0xb064b6936372b35240517321b210321063b9b396b065b094b69390436372b35265324361542173215321432194b09460b640b24021307120321063b9b096b352b0524051b24154215321502121303210
private theorem box21980_7_gram17_checked : box21980_7_gram17.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box21980_7_gram17_run (by decide +kernel)

def box21980_7_gram15 : Tree 12 := .split 7 0x946063104051603163b95461b641 1 2 (94381462146798) box21980_7_gram16 box21980_7_gram17
private theorem box21980_7_gram15_checked : box21980_7_gram15.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box21980_7_gram15_run box21980_7_gram15_left_eq box21980_7_gram15_right_eq box21980_7_gram16_checked box21980_7_gram17_checked

def box21980_7_gram13 : Tree 12 := .split 2 0x63b9b641 1 6 (-112054401094638) box21980_7_gram14 box21980_7_gram15
private theorem box21980_7_gram13_checked : box21980_7_gram13.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box21980_7_gram13_run box21980_7_gram13_left_eq box21980_7_gram13_right_eq box21980_7_gram14_checked box21980_7_gram15_checked

def box21980_7_gram11 : Tree 12 := .split 21 0xb3215321432194603210a14270324051b241542150212130321021303210213032105432432121303210 1 6 (-127199202733820) box21980_7_gram12 box21980_7_gram13
private theorem box21980_7_gram11_checked : box21980_7_gram11.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_7_gram11_run box21980_7_gram11_left_eq box21980_7_gram11_right_eq box21980_7_gram12_checked box21980_7_gram13_checked

def box21980_7_gram1 : Tree 12 := .split 4 0x2130321021533210 1 2 (84284520523387) box21980_7_gram2 box21980_7_gram11
private theorem box21980_7_gram1_checked : box21980_7_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_7_gram1_run box21980_7_gram1_left_eq box21980_7_gram1_right_eq box21980_7_gram2_checked box21980_7_gram11_checked

private def box21980_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram0_right.bind (run row21980Orientation.signs 5 0x21533210213063103210))).map Grid.toRows)
private def box21980_7_gram18_run0 : Option (Grid 12) := box21980_7_gram18_run0Rows.map Grid.ofRows
private theorem box21980_7_gram18_run0_eq : (box21980_7_gram0_right.bind (run row21980Orientation.signs 5 0x21533210213063103210)) = box21980_7_gram18_run0 := by decide +kernel

private theorem box21980_7_gram18_run : box21980_7_gram0_right.bind (run row21980Orientation.signs 5 0x21533210213063103210) = box21980_7_gram18_run0 :=
  box21980_7_gram18_run0_eq

private def box21980_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram18_run0 0 0 1 2 (84284520523387) false).map Grid.toRows)
private def box21980_7_gram18_left : Option (Grid 12) := box21980_7_gram18_leftRows.map Grid.ofRows
private theorem box21980_7_gram18_left_eq : splitChild? row21980Orientation.signs box21980_7_gram18_run0 0 0 1 2 (84284520523387) false = box21980_7_gram18_left := by decide +kernel

private def box21980_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram18_run0 0 0 1 2 (84284520523387) true).map Grid.toRows)
private def box21980_7_gram18_right : Option (Grid 12) := box21980_7_gram18_rightRows.map Grid.ofRows
private theorem box21980_7_gram18_right_eq : splitChild? row21980Orientation.signs box21980_7_gram18_run0 0 0 1 2 (84284520523387) true = box21980_7_gram18_right := by decide +kernel

private def box21980_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram18_left.bind (run row21980Orientation.signs 19 0x3172736271626132326163416321432132107164215371527432613232516341532143213210))).map Grid.toRows)
private def box21980_7_gram19_run0 : Option (Grid 12) := box21980_7_gram19_run0Rows.map Grid.ofRows
private theorem box21980_7_gram19_run0_eq : (box21980_7_gram18_left.bind (run row21980Orientation.signs 19 0x3172736271626132326163416321432132107164215371527432613232516341532143213210)) = box21980_7_gram19_run0 := by decide +kernel

private theorem box21980_7_gram19_run : box21980_7_gram18_left.bind (run row21980Orientation.signs 19 0x3172736271626132326163416321432132107164215371527432613232516341532143213210) = box21980_7_gram19_run0 :=
  box21980_7_gram19_run0_eq

def box21980_7_gram19 : Tree 12 := .close 19 0x3172736271626132326163416321432132107164215371527432613232516341532143213210
private theorem box21980_7_gram19_checked : box21980_7_gram19.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram19_run (by decide +kernel)

private def box21980_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram18_right.bind (run row21980Orientation.signs 15 0x432121303210213032106172213071203210713270322130321021303210))).map Grid.toRows)
private def box21980_7_gram20_run0 : Option (Grid 12) := box21980_7_gram20_run0Rows.map Grid.ofRows
private theorem box21980_7_gram20_run0_eq : (box21980_7_gram18_right.bind (run row21980Orientation.signs 15 0x432121303210213032106172213071203210713270322130321021303210)) = box21980_7_gram20_run0 := by decide +kernel

private theorem box21980_7_gram20_run : box21980_7_gram18_right.bind (run row21980Orientation.signs 15 0x432121303210213032106172213071203210713270322130321021303210) = box21980_7_gram20_run0 :=
  box21980_7_gram20_run0_eq

private def box21980_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram20_run0 0 0 1 6 (-68670994614978) false).map Grid.toRows)
private def box21980_7_gram20_left : Option (Grid 12) := box21980_7_gram20_leftRows.map Grid.ofRows
private theorem box21980_7_gram20_left_eq : splitChild? row21980Orientation.signs box21980_7_gram20_run0 0 0 1 6 (-68670994614978) false = box21980_7_gram20_left := by decide +kernel

private def box21980_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram20_run0 0 0 1 6 (-68670994614978) true).map Grid.toRows)
private def box21980_7_gram20_right : Option (Grid 12) := box21980_7_gram20_rightRows.map Grid.ofRows
private theorem box21980_7_gram20_right_eq : splitChild? row21980Orientation.signs box21980_7_gram20_run0 0 0 1 6 (-68670994614978) true = box21980_7_gram20_right := by decide +kernel

private def box21980_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram20_left.bind (run row21980Orientation.signs 4 0x7420403143616310))).map Grid.toRows)
private def box21980_7_gram21_run0 : Option (Grid 12) := box21980_7_gram21_run0Rows.map Grid.ofRows
private theorem box21980_7_gram21_run0_eq : (box21980_7_gram20_left.bind (run row21980Orientation.signs 4 0x7420403143616310)) = box21980_7_gram21_run0 := by decide +kernel

private theorem box21980_7_gram21_run : box21980_7_gram20_left.bind (run row21980Orientation.signs 4 0x7420403143616310) = box21980_7_gram21_run0 :=
  box21980_7_gram21_run0_eq

private def box21980_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram21_run0 0 0 1 6 (-82790297035217) false).map Grid.toRows)
private def box21980_7_gram21_left : Option (Grid 12) := box21980_7_gram21_leftRows.map Grid.ofRows
private theorem box21980_7_gram21_left_eq : splitChild? row21980Orientation.signs box21980_7_gram21_run0 0 0 1 6 (-82790297035217) false = box21980_7_gram21_left := by decide +kernel

private def box21980_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram21_run0 0 0 1 6 (-82790297035217) true).map Grid.toRows)
private def box21980_7_gram21_right : Option (Grid 12) := box21980_7_gram21_rightRows.map Grid.ofRows
private theorem box21980_7_gram21_right_eq : splitChild? row21980Orientation.signs box21980_7_gram21_run0 0 0 1 6 (-82790297035217) true = box21980_7_gram21_right := by decide +kernel

private theorem box21980_7_gram22_run : box21980_7_gram21_left.bind (run row21980Orientation.signs 0 0x0) = box21980_7_gram21_left :=
  run_from_zero row21980Orientation.signs 0 box21980_7_gram21_left

private def box21980_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram21_left 0 0 1 2 (94381462146798) false).map Grid.toRows)
private def box21980_7_gram22_left : Option (Grid 12) := box21980_7_gram22_leftRows.map Grid.ofRows
private theorem box21980_7_gram22_left_eq : splitChild? row21980Orientation.signs box21980_7_gram21_left 0 0 1 2 (94381462146798) false = box21980_7_gram22_left := by decide +kernel

private def box21980_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_7_gram21_left 0 0 1 2 (94381462146798) true).map Grid.toRows)
private def box21980_7_gram22_right : Option (Grid 12) := box21980_7_gram22_rightRows.map Grid.ofRows
private theorem box21980_7_gram22_right_eq : splitChild? row21980Orientation.signs box21980_7_gram21_left 0 0 1 2 (94381462146798) true = box21980_7_gram22_right := by decide +kernel

private def box21980_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram22_left.bind (run row21980Orientation.signs 4 0x6431632143213210))).map Grid.toRows)
private def box21980_7_gram23_run0 : Option (Grid 12) := box21980_7_gram23_run0Rows.map Grid.ofRows
private theorem box21980_7_gram23_run0_eq : (box21980_7_gram22_left.bind (run row21980Orientation.signs 4 0x6431632143213210)) = box21980_7_gram23_run0 := by decide +kernel

private theorem box21980_7_gram23_run : box21980_7_gram22_left.bind (run row21980Orientation.signs 4 0x6431632143213210) = box21980_7_gram23_run0 :=
  box21980_7_gram23_run0_eq

def box21980_7_gram23 : Tree 12 := .close 4 0x6431632143213210
private theorem box21980_7_gram23_checked : box21980_7_gram23.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box21980_7_gram23_run (by decide +kernel)

private def box21980_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram22_right.bind (run row21980Orientation.signs 8 0x76212130321071647162213071203210))).map Grid.toRows)
private def box21980_7_gram24_run0 : Option (Grid 12) := box21980_7_gram24_run0Rows.map Grid.ofRows
private theorem box21980_7_gram24_run0_eq : (box21980_7_gram22_right.bind (run row21980Orientation.signs 8 0x76212130321071647162213071203210)) = box21980_7_gram24_run0 := by decide +kernel

private theorem box21980_7_gram24_run : box21980_7_gram22_right.bind (run row21980Orientation.signs 8 0x76212130321071647162213071203210) = box21980_7_gram24_run0 :=
  box21980_7_gram24_run0_eq

def box21980_7_gram24 : Tree 12 := .close 8 0x76212130321071647162213071203210
private theorem box21980_7_gram24_checked : box21980_7_gram24.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box21980_7_gram24_run (by decide +kernel)

def box21980_7_gram22 : Tree 12 := .split 0 0x0 1 2 (94381462146798) box21980_7_gram23 box21980_7_gram24
private theorem box21980_7_gram22_checked : box21980_7_gram22.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box21980_7_gram22_run box21980_7_gram22_left_eq box21980_7_gram22_right_eq box21980_7_gram23_checked box21980_7_gram24_checked

private def box21980_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram21_right.bind (run row21980Orientation.signs 3 0x103232616341))).map Grid.toRows)
private def box21980_7_gram25_run0 : Option (Grid 12) := box21980_7_gram25_run0Rows.map Grid.ofRows
private theorem box21980_7_gram25_run0_eq : (box21980_7_gram21_right.bind (run row21980Orientation.signs 3 0x103232616341)) = box21980_7_gram25_run0 := by decide +kernel

private theorem box21980_7_gram25_run : box21980_7_gram21_right.bind (run row21980Orientation.signs 3 0x103232616341) = box21980_7_gram25_run0 :=
  box21980_7_gram25_run0_eq

def box21980_7_gram25 : Tree 12 := .close 3 0x103232616341
private theorem box21980_7_gram25_checked : box21980_7_gram25.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box21980_7_gram25_run (by decide +kernel)

def box21980_7_gram21 : Tree 12 := .split 4 0x7420403143616310 1 6 (-82790297035217) box21980_7_gram22 box21980_7_gram25
private theorem box21980_7_gram21_checked : box21980_7_gram21.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box21980_7_gram21_run box21980_7_gram21_left_eq box21980_7_gram21_right_eq box21980_7_gram22_checked box21980_7_gram25_checked

private def box21980_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_7_gram20_right.bind (run row21980Orientation.signs 2 0x64316321))).map Grid.toRows)
private def box21980_7_gram26_run0 : Option (Grid 12) := box21980_7_gram26_run0Rows.map Grid.ofRows
private theorem box21980_7_gram26_run0_eq : (box21980_7_gram20_right.bind (run row21980Orientation.signs 2 0x64316321)) = box21980_7_gram26_run0 := by decide +kernel

private theorem box21980_7_gram26_run : box21980_7_gram20_right.bind (run row21980Orientation.signs 2 0x64316321) = box21980_7_gram26_run0 :=
  box21980_7_gram26_run0_eq

def box21980_7_gram26 : Tree 12 := .close 2 0x64316321
private theorem box21980_7_gram26_checked : box21980_7_gram26.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box21980_7_gram26_run (by decide +kernel)

def box21980_7_gram20 : Tree 12 := .split 15 0x432121303210213032106172213071203210713270322130321021303210 1 6 (-68670994614978) box21980_7_gram21 box21980_7_gram26
private theorem box21980_7_gram20_checked : box21980_7_gram20.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box21980_7_gram20_run box21980_7_gram20_left_eq box21980_7_gram20_right_eq box21980_7_gram21_checked box21980_7_gram26_checked

def box21980_7_gram18 : Tree 12 := .split 5 0x21533210213063103210 1 2 (84284520523387) box21980_7_gram19 box21980_7_gram20
private theorem box21980_7_gram18_checked : box21980_7_gram18.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_7_gram18_run box21980_7_gram18_left_eq box21980_7_gram18_right_eq box21980_7_gram19_checked box21980_7_gram20_checked

def box21980_7_gram0 : Tree 12 := .split 1 0x7385 1 6 (-96909599455455) box21980_7_gram1 box21980_7_gram18
private theorem box21980_7_gram0_checked : box21980_7_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_7_start = true :=
  Tree.checkToFrom_split_eq box21980_7_gram0_run box21980_7_gram0_left_eq box21980_7_gram0_right_eq box21980_7_gram1_checked box21980_7_gram18_checked

def box21980_7 : CoherenceTree 12 := .box box21980_7_gram0

theorem box21980_7_checked : box21980_7.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21980_7_gram0)
    box21980_7_start_eq box21980_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
