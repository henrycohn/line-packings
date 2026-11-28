module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box21980_8_start : Option (Grid 12) := box21980_8_startRows.map Grid.ofRows
private theorem box21980_8_start_eq : (some (angleStart row21980Pattern row21980Cuts (207851678114774, 208221114021707))) = box21980_8_start := by decide +kernel

private def box21980_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_start.bind (run row21980Orientation.signs 2 0x73856185))).map Grid.toRows)
private def box21980_8_gram0_run0 : Option (Grid 12) := box21980_8_gram0_run0Rows.map Grid.ofRows
private theorem box21980_8_gram0_run0_eq : (box21980_8_start.bind (run row21980Orientation.signs 2 0x73856185)) = box21980_8_gram0_run0 := by decide +kernel

private theorem box21980_8_gram0_run : box21980_8_start.bind (run row21980Orientation.signs 2 0x73856185) = box21980_8_gram0_run0 :=
  box21980_8_gram0_run0_eq

private def box21980_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram0_run0 0 0 1 6 (-96423523435493) false).map Grid.toRows)
private def box21980_8_gram0_left : Option (Grid 12) := box21980_8_gram0_leftRows.map Grid.ofRows
private theorem box21980_8_gram0_left_eq : splitChild? row21980Orientation.signs box21980_8_gram0_run0 0 0 1 6 (-96423523435493) false = box21980_8_gram0_left := by decide +kernel

private def box21980_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram0_run0 0 0 1 6 (-96423523435493) true).map Grid.toRows)
private def box21980_8_gram0_right : Option (Grid 12) := box21980_8_gram0_rightRows.map Grid.ofRows
private theorem box21980_8_gram0_right_eq : splitChild? row21980Orientation.signs box21980_8_gram0_run0 0 0 1 6 (-96423523435493) true = box21980_8_gram0_right := by decide +kernel

private def box21980_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram0_left.bind (run row21980Orientation.signs 5 0x21303210215321303210))).map Grid.toRows)
private def box21980_8_gram1_run0 : Option (Grid 12) := box21980_8_gram1_run0Rows.map Grid.ofRows
private theorem box21980_8_gram1_run0_eq : (box21980_8_gram0_left.bind (run row21980Orientation.signs 5 0x21303210215321303210)) = box21980_8_gram1_run0 := by decide +kernel

private theorem box21980_8_gram1_run : box21980_8_gram0_left.bind (run row21980Orientation.signs 5 0x21303210215321303210) = box21980_8_gram1_run0 :=
  box21980_8_gram1_run0_eq

private def box21980_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram1_run0 0 0 1 2 (85062988364745) false).map Grid.toRows)
private def box21980_8_gram1_left : Option (Grid 12) := box21980_8_gram1_leftRows.map Grid.ofRows
private theorem box21980_8_gram1_left_eq : splitChild? row21980Orientation.signs box21980_8_gram1_run0 0 0 1 2 (85062988364745) false = box21980_8_gram1_left := by decide +kernel

private def box21980_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram1_run0 0 0 1 2 (85062988364745) true).map Grid.toRows)
private def box21980_8_gram1_right : Option (Grid 12) := box21980_8_gram1_rightRows.map Grid.ofRows
private theorem box21980_8_gram1_right_eq : splitChild? row21980Orientation.signs box21980_8_gram1_run0 0 0 1 2 (85062988364745) true = box21980_8_gram1_right := by decide +kernel

private def box21980_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram1_left.bind (run row21980Orientation.signs 13 0x2153b352b25153213210b1a52153a152703253212153a1423251))).map Grid.toRows)
private def box21980_8_gram2_run0 : Option (Grid 12) := box21980_8_gram2_run0Rows.map Grid.ofRows
private theorem box21980_8_gram2_run0_eq : (box21980_8_gram1_left.bind (run row21980Orientation.signs 13 0x2153b352b25153213210b1a52153a152703253212153a1423251)) = box21980_8_gram2_run0 := by decide +kernel

private theorem box21980_8_gram2_run : box21980_8_gram1_left.bind (run row21980Orientation.signs 13 0x2153b352b25153213210b1a52153a152703253212153a1423251) = box21980_8_gram2_run0 :=
  box21980_8_gram2_run0_eq

private def box21980_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram2_run0 0 0 1 6 (-131887299950690) false).map Grid.toRows)
private def box21980_8_gram2_left : Option (Grid 12) := box21980_8_gram2_leftRows.map Grid.ofRows
private theorem box21980_8_gram2_left_eq : splitChild? row21980Orientation.signs box21980_8_gram2_run0 0 0 1 6 (-131887299950690) false = box21980_8_gram2_left := by decide +kernel

private def box21980_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram2_run0 0 0 1 6 (-131887299950690) true).map Grid.toRows)
private def box21980_8_gram2_right : Option (Grid 12) := box21980_8_gram2_rightRows.map Grid.ofRows
private theorem box21980_8_gram2_right_eq : splitChild? row21980Orientation.signs box21980_8_gram2_run0 0 0 1 6 (-131887299950690) true = box21980_8_gram2_right := by decide +kernel

private def box21980_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram2_left.bind (run row21980Orientation.signs 6 0xa165a164a652653163b9b641))).map Grid.toRows)
private def box21980_8_gram3_run0 : Option (Grid 12) := box21980_8_gram3_run0Rows.map Grid.ofRows
private theorem box21980_8_gram3_run0_eq : (box21980_8_gram2_left.bind (run row21980Orientation.signs 6 0xa165a164a652653163b9b641)) = box21980_8_gram3_run0 := by decide +kernel

private theorem box21980_8_gram3_run : box21980_8_gram2_left.bind (run row21980Orientation.signs 6 0xa165a164a652653163b9b641) = box21980_8_gram3_run0 :=
  box21980_8_gram3_run0_eq

def box21980_8_gram3 : Tree 12 := .close 6 0xa165a164a652653163b9b641
private theorem box21980_8_gram3_checked : box21980_8_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram3_run (by decide +kernel)

private theorem box21980_8_gram4_run : box21980_8_gram2_right.bind (run row21980Orientation.signs 0 0x0) = box21980_8_gram2_right :=
  run_from_zero row21980Orientation.signs 0 box21980_8_gram2_right

private def box21980_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram2_right 0 0 1 6 (-114155411693092) false).map Grid.toRows)
private def box21980_8_gram4_left : Option (Grid 12) := box21980_8_gram4_leftRows.map Grid.ofRows
private theorem box21980_8_gram4_left_eq : splitChild? row21980Orientation.signs box21980_8_gram2_right 0 0 1 6 (-114155411693092) false = box21980_8_gram4_left := by decide +kernel

private def box21980_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram2_right 0 0 1 6 (-114155411693092) true).map Grid.toRows)
private def box21980_8_gram4_right : Option (Grid 12) := box21980_8_gram4_rightRows.map Grid.ofRows
private theorem box21980_8_gram4_right_eq : splitChild? row21980Orientation.signs box21980_8_gram2_right 0 0 1 6 (-114155411693092) true = box21980_8_gram4_right := by decide +kernel

private def box21980_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram4_left.bind (run row21980Orientation.signs 2 0x54616351))).map Grid.toRows)
private def box21980_8_gram5_run0 : Option (Grid 12) := box21980_8_gram5_run0Rows.map Grid.ofRows
private theorem box21980_8_gram5_run0_eq : (box21980_8_gram4_left.bind (run row21980Orientation.signs 2 0x54616351)) = box21980_8_gram5_run0 := by decide +kernel

private theorem box21980_8_gram5_run : box21980_8_gram4_left.bind (run row21980Orientation.signs 2 0x54616351) = box21980_8_gram5_run0 :=
  box21980_8_gram5_run0_eq

private def box21980_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram5_run0 0 0 1 2 (69939485011998) false).map Grid.toRows)
private def box21980_8_gram5_left : Option (Grid 12) := box21980_8_gram5_leftRows.map Grid.ofRows
private theorem box21980_8_gram5_left_eq : splitChild? row21980Orientation.signs box21980_8_gram5_run0 0 0 1 2 (69939485011998) false = box21980_8_gram5_left := by decide +kernel

private def box21980_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram5_run0 0 0 1 2 (69939485011998) true).map Grid.toRows)
private def box21980_8_gram5_right : Option (Grid 12) := box21980_8_gram5_rightRows.map Grid.ofRows
private theorem box21980_8_gram5_right_eq : splitChild? row21980Orientation.signs box21980_8_gram5_run0 0 0 1 2 (69939485011998) true = box21980_8_gram5_right := by decide +kernel

private def box21980_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram5_left.bind (run row21980Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21980_8_gram6_run0 : Option (Grid 12) := box21980_8_gram6_run0Rows.map Grid.ofRows
private theorem box21980_8_gram6_run0_eq : (box21980_8_gram5_left.bind (run row21980Orientation.signs 2 0x31203251)) = box21980_8_gram6_run0 := by decide +kernel

private theorem box21980_8_gram6_run : box21980_8_gram5_left.bind (run row21980Orientation.signs 2 0x31203251) = box21980_8_gram6_run0 :=
  box21980_8_gram6_run0_eq

def box21980_8_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21980_8_gram6_checked : box21980_8_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram6_run (by decide +kernel)

private def box21980_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram5_right.bind (run row21980Orientation.signs 18 0x904394609043946040515431436163b9b352b052b251b641b1a5a1525321432150213210))).map Grid.toRows)
private def box21980_8_gram7_run0 : Option (Grid 12) := box21980_8_gram7_run0Rows.map Grid.ofRows
private theorem box21980_8_gram7_run0_eq : (box21980_8_gram5_right.bind (run row21980Orientation.signs 18 0x904394609043946040515431436163b9b352b052b251b641b1a5a1525321432150213210)) = box21980_8_gram7_run0 := by decide +kernel

private theorem box21980_8_gram7_run : box21980_8_gram5_right.bind (run row21980Orientation.signs 18 0x904394609043946040515431436163b9b352b052b251b641b1a5a1525321432150213210) = box21980_8_gram7_run0 :=
  box21980_8_gram7_run0_eq

private def box21980_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram7_run0 0 0 1 6 (-123021355821891) false).map Grid.toRows)
private def box21980_8_gram7_left : Option (Grid 12) := box21980_8_gram7_leftRows.map Grid.ofRows
private theorem box21980_8_gram7_left_eq : splitChild? row21980Orientation.signs box21980_8_gram7_run0 0 0 1 6 (-123021355821891) false = box21980_8_gram7_left := by decide +kernel

private def box21980_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram7_run0 0 0 1 6 (-123021355821891) true).map Grid.toRows)
private def box21980_8_gram7_right : Option (Grid 12) := box21980_8_gram7_rightRows.map Grid.ofRows
private theorem box21980_8_gram7_right_eq : splitChild? row21980Orientation.signs box21980_8_gram7_run0 0 0 1 6 (-123021355821891) true = box21980_8_gram7_right := by decide +kernel

private def box21980_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram7_left.bind (run row21980Orientation.signs 11 0x635165b963b9b365b6939563b36153616351b6416531))).map Grid.toRows)
private def box21980_8_gram8_run0 : Option (Grid 12) := box21980_8_gram8_run0Rows.map Grid.ofRows
private theorem box21980_8_gram8_run0_eq : (box21980_8_gram7_left.bind (run row21980Orientation.signs 11 0x635165b963b9b365b6939563b36153616351b6416531)) = box21980_8_gram8_run0 := by decide +kernel

private theorem box21980_8_gram8_run : box21980_8_gram7_left.bind (run row21980Orientation.signs 11 0x635165b963b9b365b6939563b36153616351b6416531) = box21980_8_gram8_run0 :=
  box21980_8_gram8_run0_eq

def box21980_8_gram8 : Tree 12 := .close 11 0x635165b963b9b365b6939563b36153616351b6416531
private theorem box21980_8_gram8_checked : box21980_8_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram8_run (by decide +kernel)

private def box21980_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram7_right.bind (run row21980Orientation.signs 32 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0b69094609260712063b9b296b096b4a5924390437362706281328271436143514051b6415431603194609260712063b9b4a59043706254614361b64160319460))).map Grid.toRows)
private def box21980_8_gram9_run0 : Option (Grid 12) := box21980_8_gram9_run0Rows.map Grid.ofRows
private theorem box21980_8_gram9_run0_eq : (box21980_8_gram7_right.bind (run row21980Orientation.signs 32 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0b69094609260712063b9b296b096b4a5924390437362706281328271436143514051b6415431603194609260712063b9b4a59043706254614361b64160319460)) = box21980_8_gram9_run0 := by decide +kernel

private def box21980_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram9_run0.bind (run row21980Orientation.signs 32 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0))).map Grid.toRows)
private def box21980_8_gram9_run32 : Option (Grid 12) := box21980_8_gram9_run32Rows.map Grid.ofRows
private theorem box21980_8_gram9_run32_eq : (box21980_8_gram9_run0.bind (run row21980Orientation.signs 32 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0)) = box21980_8_gram9_run32 := by decide +kernel

private def box21980_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram9_run32.bind (run row21980Orientation.signs 32 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641))).map Grid.toRows)
private def box21980_8_gram9_run64 : Option (Grid 12) := box21980_8_gram9_run64Rows.map Grid.ofRows
private theorem box21980_8_gram9_run64_eq : (box21980_8_gram9_run32.bind (run row21980Orientation.signs 32 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641)) = box21980_8_gram9_run64 := by decide +kernel

private def box21980_8_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram9_run64.bind (run row21980Orientation.signs 5 0xa0838053804384a243a2))).map Grid.toRows)
private def box21980_8_gram9_run96 : Option (Grid 12) := box21980_8_gram9_run96Rows.map Grid.ofRows
private theorem box21980_8_gram9_run96_eq : (box21980_8_gram9_run64.bind (run row21980Orientation.signs 5 0xa0838053804384a243a2)) = box21980_8_gram9_run96 := by decide +kernel

private theorem box21980_8_gram9_run : box21980_8_gram7_right.bind (run row21980Orientation.signs 101 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0b69094609260712063b9b296b096b4a5924390437362706281328271436143514051b6415431603194609260712063b9b4a59043706254614361b64160319460) = box21980_8_gram9_run96 :=
  run_from_eq row21980Orientation.signs 32 69 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0b69094609260712063b9b296b096b4a5924390437362706281328271436143514051b6415431603194609260712063b9b4a59043706254614361b64160319460 box21980_8_gram9_run0_eq (run_from_eq row21980Orientation.signs 32 37 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0 box21980_8_gram9_run32_eq (run_from_eq row21980Orientation.signs 32 5 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641 box21980_8_gram9_run64_eq (box21980_8_gram9_run96_eq)))

def box21980_8_gram9 : Tree 12 := .close 101 0xa0838053804384a243a2a382a342a042827153614360713085ba63b940b9b4a5b865b065b8a34263a0638063a2539043a38273627062b352a3428132827154615361436143514051b641653154316031b690b4909460712063b9b296b096b4a58675b0658065b3944263924390437062b3528632753281328271536143614051b64165315431603194b0b69094609260712063b9b296b096b4a5924390437362706281328271436143514051b6415431603194609260712063b9b4a59043706254614361b64160319460
private theorem box21980_8_gram9_checked : box21980_8_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box21980_8_gram9_run (by decide +kernel)

def box21980_8_gram7 : Tree 12 := .split 18 0x904394609043946040515431436163b9b352b052b251b641b1a5a1525321432150213210 1 6 (-123021355821891) box21980_8_gram8 box21980_8_gram9
private theorem box21980_8_gram7_checked : box21980_8_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram7_run box21980_8_gram7_left_eq box21980_8_gram7_right_eq box21980_8_gram8_checked box21980_8_gram9_checked

def box21980_8_gram5 : Tree 12 := .split 2 0x54616351 1 2 (69939485011998) box21980_8_gram6 box21980_8_gram7
private theorem box21980_8_gram5_checked : box21980_8_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21980_8_gram5_run box21980_8_gram5_left_eq box21980_8_gram5_right_eq box21980_8_gram6_checked box21980_8_gram7_checked

private def box21980_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram4_right.bind (run row21980Orientation.signs 5 0x631063b954324361b641))).map Grid.toRows)
private def box21980_8_gram10_run0 : Option (Grid 12) := box21980_8_gram10_run0Rows.map Grid.ofRows
private theorem box21980_8_gram10_run0_eq : (box21980_8_gram4_right.bind (run row21980Orientation.signs 5 0x631063b954324361b641)) = box21980_8_gram10_run0 := by decide +kernel

private theorem box21980_8_gram10_run : box21980_8_gram4_right.bind (run row21980Orientation.signs 5 0x631063b954324361b641) = box21980_8_gram10_run0 :=
  box21980_8_gram10_run0_eq

private def box21980_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram10_run0 0 0 1 2 (69939485011998) false).map Grid.toRows)
private def box21980_8_gram10_left : Option (Grid 12) := box21980_8_gram10_leftRows.map Grid.ofRows
private theorem box21980_8_gram10_left_eq : splitChild? row21980Orientation.signs box21980_8_gram10_run0 0 0 1 2 (69939485011998) false = box21980_8_gram10_left := by decide +kernel

private def box21980_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram10_run0 0 0 1 2 (69939485011998) true).map Grid.toRows)
private def box21980_8_gram10_right : Option (Grid 12) := box21980_8_gram10_rightRows.map Grid.ofRows
private theorem box21980_8_gram10_right_eq : splitChild? row21980Orientation.signs box21980_8_gram10_run0 0 0 1 2 (69939485011998) true = box21980_8_gram10_right := by decide +kernel

private def box21980_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram10_left.bind (run row21980Orientation.signs 3 0x623163213210))).map Grid.toRows)
private def box21980_8_gram11_run0 : Option (Grid 12) := box21980_8_gram11_run0Rows.map Grid.ofRows
private theorem box21980_8_gram11_run0_eq : (box21980_8_gram10_left.bind (run row21980Orientation.signs 3 0x623163213210)) = box21980_8_gram11_run0 := by decide +kernel

private theorem box21980_8_gram11_run : box21980_8_gram10_left.bind (run row21980Orientation.signs 3 0x623163213210) = box21980_8_gram11_run0 :=
  box21980_8_gram11_run0_eq

def box21980_8_gram11 : Tree 12 := .close 3 0x623163213210
private theorem box21980_8_gram11_checked : box21980_8_gram11.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram11_run (by decide +kernel)

private def box21980_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram10_right.bind (run row21980Orientation.signs 32 0x61b9b6a5b1a5a164b6939163a6326532a132a640631063b9b6a5b3a5a043a342653240516031542163214321a640631063b94276b3a554a3a043a38274b1b781827140515421547665328132827174617451b7217162712063b97062b352a051603163b95421b3215321432150213210))).map Grid.toRows)
private def box21980_8_gram12_run0 : Option (Grid 12) := box21980_8_gram12_run0Rows.map Grid.ofRows
private theorem box21980_8_gram12_run0_eq : (box21980_8_gram10_right.bind (run row21980Orientation.signs 32 0x61b9b6a5b1a5a164b6939163a6326532a132a640631063b9b6a5b3a5a043a342653240516031542163214321a640631063b94276b3a554a3a043a38274b1b781827140515421547665328132827174617451b7217162712063b97062b352a051603163b95421b3215321432150213210)) = box21980_8_gram12_run0 := by decide +kernel

private def box21980_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram12_run0.bind (run row21980Orientation.signs 24 0x61b9b6a5b1a5a164b6939163a6326532a132a640631063b9b6a5b3a5a043a342653240516031542163214321a6406310))).map Grid.toRows)
private def box21980_8_gram12_run32 : Option (Grid 12) := box21980_8_gram12_run32Rows.map Grid.ofRows
private theorem box21980_8_gram12_run32_eq : (box21980_8_gram12_run0.bind (run row21980Orientation.signs 24 0x61b9b6a5b1a5a164b6939163a6326532a132a640631063b9b6a5b3a5a043a342653240516031542163214321a6406310)) = box21980_8_gram12_run32 := by decide +kernel

private theorem box21980_8_gram12_run : box21980_8_gram10_right.bind (run row21980Orientation.signs 56 0x61b9b6a5b1a5a164b6939163a6326532a132a640631063b9b6a5b3a5a043a342653240516031542163214321a640631063b94276b3a554a3a043a38274b1b781827140515421547665328132827174617451b7217162712063b97062b352a051603163b95421b3215321432150213210) = box21980_8_gram12_run32 :=
  run_from_eq row21980Orientation.signs 32 24 0x61b9b6a5b1a5a164b6939163a6326532a132a640631063b9b6a5b3a5a043a342653240516031542163214321a640631063b94276b3a554a3a043a38274b1b781827140515421547665328132827174617451b7217162712063b97062b352a051603163b95421b3215321432150213210 box21980_8_gram12_run0_eq (box21980_8_gram12_run32_eq)

def box21980_8_gram12 : Tree 12 := .close 56 0x61b9b6a5b1a5a164b6939163a6326532a132a640631063b9b6a5b3a5a043a342653240516031542163214321a640631063b94276b3a554a3a043a38274b1b781827140515421547665328132827174617451b7217162712063b97062b352a051603163b95421b3215321432150213210
private theorem box21980_8_gram12_checked : box21980_8_gram12.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box21980_8_gram12_run (by decide +kernel)

def box21980_8_gram10 : Tree 12 := .split 5 0x631063b954324361b641 1 2 (69939485011998) box21980_8_gram11 box21980_8_gram12
private theorem box21980_8_gram10_checked : box21980_8_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram10_run box21980_8_gram10_left_eq box21980_8_gram10_right_eq box21980_8_gram11_checked box21980_8_gram12_checked

def box21980_8_gram4 : Tree 12 := .split 0 0x0 1 6 (-114155411693092) box21980_8_gram5 box21980_8_gram10
private theorem box21980_8_gram4_checked : box21980_8_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram4_run box21980_8_gram4_left_eq box21980_8_gram4_right_eq box21980_8_gram5_checked box21980_8_gram10_checked

def box21980_8_gram2 : Tree 12 := .split 13 0x2153b352b25153213210b1a52153a152703253212153a1423251 1 6 (-131887299950690) box21980_8_gram3 box21980_8_gram4
private theorem box21980_8_gram2_checked : box21980_8_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box21980_8_gram2_run box21980_8_gram2_left_eq box21980_8_gram2_right_eq box21980_8_gram3_checked box21980_8_gram4_checked

private def box21980_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram1_right.bind (run row21980Orientation.signs 13 0x2130742032107032405154215021213032105432432121303210))).map Grid.toRows)
private def box21980_8_gram13_run0 : Option (Grid 12) := box21980_8_gram13_run0Rows.map Grid.ofRows
private theorem box21980_8_gram13_run0_eq : (box21980_8_gram1_right.bind (run row21980Orientation.signs 13 0x2130742032107032405154215021213032105432432121303210)) = box21980_8_gram13_run0 := by decide +kernel

private theorem box21980_8_gram13_run : box21980_8_gram1_right.bind (run row21980Orientation.signs 13 0x2130742032107032405154215021213032105432432121303210) = box21980_8_gram13_run0 :=
  box21980_8_gram13_run0_eq

private def box21980_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram13_run0 0 0 1 6 (-126043247540034) false).map Grid.toRows)
private def box21980_8_gram13_left : Option (Grid 12) := box21980_8_gram13_leftRows.map Grid.ofRows
private theorem box21980_8_gram13_left_eq : splitChild? row21980Orientation.signs box21980_8_gram13_run0 0 0 1 6 (-126043247540034) false = box21980_8_gram13_left := by decide +kernel

private def box21980_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram13_run0 0 0 1 6 (-126043247540034) true).map Grid.toRows)
private def box21980_8_gram13_right : Option (Grid 12) := box21980_8_gram13_rightRows.map Grid.ofRows
private theorem box21980_8_gram13_right_eq : splitChild? row21980Orientation.signs box21980_8_gram13_run0 0 0 1 6 (-126043247540034) true = box21980_8_gram13_right := by decide +kernel

private def box21980_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram13_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_8_gram14_run0 : Option (Grid 12) := box21980_8_gram14_run0Rows.map Grid.ofRows
private theorem box21980_8_gram14_run0_eq : (box21980_8_gram13_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_8_gram14_run0 := by decide +kernel

private theorem box21980_8_gram14_run : box21980_8_gram13_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_8_gram14_run0 :=
  box21980_8_gram14_run0_eq

def box21980_8_gram14 : Tree 12 := .close 1 0x6021
private theorem box21980_8_gram14_checked : box21980_8_gram14.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram14_run (by decide +kernel)

private theorem box21980_8_gram15_run : box21980_8_gram13_right.bind (run row21980Orientation.signs 0 0x0) = box21980_8_gram13_right :=
  run_from_zero row21980Orientation.signs 0 box21980_8_gram13_right

private def box21980_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram13_right 0 0 1 6 (-111233385487764) false).map Grid.toRows)
private def box21980_8_gram15_left : Option (Grid 12) := box21980_8_gram15_leftRows.map Grid.ofRows
private theorem box21980_8_gram15_left_eq : splitChild? row21980Orientation.signs box21980_8_gram13_right 0 0 1 6 (-111233385487764) false = box21980_8_gram15_left := by decide +kernel

private def box21980_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram13_right 0 0 1 6 (-111233385487764) true).map Grid.toRows)
private def box21980_8_gram15_right : Option (Grid 12) := box21980_8_gram15_rightRows.map Grid.ofRows
private theorem box21980_8_gram15_right_eq : splitChild? row21980Orientation.signs box21980_8_gram13_right 0 0 1 6 (-111233385487764) true = box21980_8_gram15_right := by decide +kernel

private def box21980_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram15_left.bind (run row21980Orientation.signs 2 0x5461b641))).map Grid.toRows)
private def box21980_8_gram16_run0 : Option (Grid 12) := box21980_8_gram16_run0Rows.map Grid.ofRows
private theorem box21980_8_gram16_run0_eq : (box21980_8_gram15_left.bind (run row21980Orientation.signs 2 0x5461b641)) = box21980_8_gram16_run0 := by decide +kernel

private theorem box21980_8_gram16_run : box21980_8_gram15_left.bind (run row21980Orientation.signs 2 0x5461b641) = box21980_8_gram16_run0 :=
  box21980_8_gram16_run0_eq

private def box21980_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram16_run0 0 0 1 2 (95131475307973) false).map Grid.toRows)
private def box21980_8_gram16_left : Option (Grid 12) := box21980_8_gram16_leftRows.map Grid.ofRows
private theorem box21980_8_gram16_left_eq : splitChild? row21980Orientation.signs box21980_8_gram16_run0 0 0 1 2 (95131475307973) false = box21980_8_gram16_left := by decide +kernel

private def box21980_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram16_run0 0 0 1 2 (95131475307973) true).map Grid.toRows)
private def box21980_8_gram16_right : Option (Grid 12) := box21980_8_gram16_rightRows.map Grid.ofRows
private theorem box21980_8_gram16_right_eq : splitChild? row21980Orientation.signs box21980_8_gram16_run0 0 0 1 2 (95131475307973) true = box21980_8_gram16_right := by decide +kernel

private def box21980_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram16_left.bind (run row21980Orientation.signs 32 0xb065b09490436532436194b0b690b490946063b9b065b094b6939043b3526532436194b0946063b9b396b296b693926392439043b352b0524361b251b641946063b9b1a5b352a152a1424051b2415421632153214321502192303210))).map Grid.toRows)
private def box21980_8_gram17_run0 : Option (Grid 12) := box21980_8_gram17_run0Rows.map Grid.ofRows
private theorem box21980_8_gram17_run0_eq : (box21980_8_gram16_left.bind (run row21980Orientation.signs 32 0xb065b09490436532436194b0b690b490946063b9b065b094b6939043b3526532436194b0946063b9b396b296b693926392439043b352b0524361b251b641946063b9b1a5b352a152a1424051b2415421632153214321502192303210)) = box21980_8_gram17_run0 := by decide +kernel

private def box21980_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram17_run0.bind (run row21980Orientation.signs 14 0xb065b09490436532436194b0b690b490946063b9b065b094b6939043))).map Grid.toRows)
private def box21980_8_gram17_run32 : Option (Grid 12) := box21980_8_gram17_run32Rows.map Grid.ofRows
private theorem box21980_8_gram17_run32_eq : (box21980_8_gram17_run0.bind (run row21980Orientation.signs 14 0xb065b09490436532436194b0b690b490946063b9b065b094b6939043)) = box21980_8_gram17_run32 := by decide +kernel

private theorem box21980_8_gram17_run : box21980_8_gram16_left.bind (run row21980Orientation.signs 46 0xb065b09490436532436194b0b690b490946063b9b065b094b6939043b3526532436194b0946063b9b396b296b693926392439043b352b0524361b251b641946063b9b1a5b352a152a1424051b2415421632153214321502192303210) = box21980_8_gram17_run32 :=
  run_from_eq row21980Orientation.signs 32 14 0xb065b09490436532436194b0b690b490946063b9b065b094b6939043b3526532436194b0946063b9b396b296b693926392439043b352b0524361b251b641946063b9b1a5b352a152a1424051b2415421632153214321502192303210 box21980_8_gram17_run0_eq (box21980_8_gram17_run32_eq)

def box21980_8_gram17 : Tree 12 := .close 46 0xb065b09490436532436194b0b690b490946063b9b065b094b6939043b3526532436194b0946063b9b396b296b693926392439043b352b0524361b251b641946063b9b1a5b352a152a1424051b2415421632153214321502192303210
private theorem box21980_8_gram17_checked : box21980_8_gram17.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram17_run (by decide +kernel)

private def box21980_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram16_right.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_8_gram18_run0 : Option (Grid 12) := box21980_8_gram18_run0Rows.map Grid.ofRows
private theorem box21980_8_gram18_run0_eq : (box21980_8_gram16_right.bind (run row21980Orientation.signs 1 0x6021)) = box21980_8_gram18_run0 := by decide +kernel

private theorem box21980_8_gram18_run : box21980_8_gram16_right.bind (run row21980Orientation.signs 1 0x6021) = box21980_8_gram18_run0 :=
  box21980_8_gram18_run0_eq

def box21980_8_gram18 : Tree 12 := .close 1 0x6021
private theorem box21980_8_gram18_checked : box21980_8_gram18.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box21980_8_gram18_run (by decide +kernel)

def box21980_8_gram16 : Tree 12 := .split 2 0x5461b641 1 2 (95131475307973) box21980_8_gram17 box21980_8_gram18
private theorem box21980_8_gram16_checked : box21980_8_gram16.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box21980_8_gram16_run box21980_8_gram16_left_eq box21980_8_gram16_right_eq box21980_8_gram17_checked box21980_8_gram18_checked

private def box21980_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram15_right.bind (run row21980Orientation.signs 2 0x7164b641))).map Grid.toRows)
private def box21980_8_gram19_run0 : Option (Grid 12) := box21980_8_gram19_run0Rows.map Grid.ofRows
private theorem box21980_8_gram19_run0_eq : (box21980_8_gram15_right.bind (run row21980Orientation.signs 2 0x7164b641)) = box21980_8_gram19_run0 := by decide +kernel

private theorem box21980_8_gram19_run : box21980_8_gram15_right.bind (run row21980Orientation.signs 2 0x7164b641) = box21980_8_gram19_run0 :=
  box21980_8_gram19_run0_eq

private def box21980_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram19_run0 0 0 1 2 (95131475307973) false).map Grid.toRows)
private def box21980_8_gram19_left : Option (Grid 12) := box21980_8_gram19_leftRows.map Grid.ofRows
private theorem box21980_8_gram19_left_eq : splitChild? row21980Orientation.signs box21980_8_gram19_run0 0 0 1 2 (95131475307973) false = box21980_8_gram19_left := by decide +kernel

private def box21980_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram19_run0 0 0 1 2 (95131475307973) true).map Grid.toRows)
private def box21980_8_gram19_right : Option (Grid 12) := box21980_8_gram19_rightRows.map Grid.ofRows
private theorem box21980_8_gram19_right_eq : splitChild? row21980Orientation.signs box21980_8_gram19_run0 0 0 1 2 (95131475307973) true = box21980_8_gram19_right := by decide +kernel

private def box21980_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram19_left.bind (run row21980Orientation.signs 32 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b096547690437362706275326532436160319460631063b990437362b352b052b2514051b641603154214321946063b94276b1a563726072b352a152a14274614051b241542153217021502171203210))).map Grid.toRows)
private def box21980_8_gram20_run0 : Option (Grid 12) := box21980_8_gram20_run0Rows.map Grid.ofRows
private theorem box21980_8_gram20_run0_eq : (box21980_8_gram19_left.bind (run row21980Orientation.signs 32 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b096547690437362706275326532436160319460631063b990437362b352b052b2514051b641603154214321946063b94276b1a563726072b352a152a14274614051b241542153217021502171203210)) = box21980_8_gram20_run0 := by decide +kernel

private def box21980_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram20_run0.bind (run row21980Orientation.signs 32 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b0965476904373627062753265324361))).map Grid.toRows)
private def box21980_8_gram20_run32 : Option (Grid 12) := box21980_8_gram20_run32Rows.map Grid.ofRows
private theorem box21980_8_gram20_run32_eq : (box21980_8_gram20_run0.bind (run row21980Orientation.signs 32 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b0965476904373627062753265324361)) = box21980_8_gram20_run32 := by decide +kernel

private def box21980_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram20_run32.bind (run row21980Orientation.signs 27 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476))).map Grid.toRows)
private def box21980_8_gram20_run64 : Option (Grid 12) := box21980_8_gram20_run64Rows.map Grid.ofRows
private theorem box21980_8_gram20_run64_eq : (box21980_8_gram20_run32.bind (run row21980Orientation.signs 27 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476)) = box21980_8_gram20_run64 := by decide +kernel

private theorem box21980_8_gram20_run : box21980_8_gram19_left.bind (run row21980Orientation.signs 91 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b096547690437362706275326532436160319460631063b990437362b352b052b2514051b641603154214321946063b94276b1a563726072b352a152a14274614051b241542153217021502171203210) = box21980_8_gram20_run64 :=
  run_from_eq row21980Orientation.signs 32 59 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b096547690437362706275326532436160319460631063b990437362b352b052b2514051b641603154214321946063b94276b1a563726072b352a152a14274614051b241542153217021502171203210 box21980_8_gram20_run0_eq (run_from_eq row21980Orientation.signs 32 27 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b0965476904373627062753265324361 box21980_8_gram20_run32_eq (box21980_8_gram20_run64_eq))

def box21980_8_gram20 : Tree 12 := .close 91 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b352653243614051603194b0b6909460b640b21063b95476b065b0949043b3527461405194b0b6909460b640b2405476b065b094904375327132746143614051b690946071206310b096547690437362706275326532436160319460631063b990437362b352b052b2514051b641603154214321946063b94276b1a563726072b352a152a14274614051b241542153217021502171203210
private theorem box21980_8_gram20_checked : box21980_8_gram20.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram20_run (by decide +kernel)

private def box21980_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram19_right.bind (run row21980Orientation.signs 32 0x316063b9b352b640b210b0949460b096904343614051603153214321502194602130321063b9b352b25140516031542153212130321063b94276b352b0527461b25153215021213071203210))).map Grid.toRows)
private def box21980_8_gram21_run0 : Option (Grid 12) := box21980_8_gram21_run0Rows.map Grid.ofRows
private theorem box21980_8_gram21_run0_eq : (box21980_8_gram19_right.bind (run row21980Orientation.signs 32 0x316063b9b352b640b210b0949460b096904343614051603153214321502194602130321063b9b352b25140516031542153212130321063b94276b352b0527461b25153215021213071203210)) = box21980_8_gram21_run0 := by decide +kernel

private def box21980_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram21_run0.bind (run row21980Orientation.signs 6 0x316063b9b352b640b210b094))).map Grid.toRows)
private def box21980_8_gram21_run32 : Option (Grid 12) := box21980_8_gram21_run32Rows.map Grid.ofRows
private theorem box21980_8_gram21_run32_eq : (box21980_8_gram21_run0.bind (run row21980Orientation.signs 6 0x316063b9b352b640b210b094)) = box21980_8_gram21_run32 := by decide +kernel

private theorem box21980_8_gram21_run : box21980_8_gram19_right.bind (run row21980Orientation.signs 38 0x316063b9b352b640b210b0949460b096904343614051603153214321502194602130321063b9b352b25140516031542153212130321063b94276b352b0527461b25153215021213071203210) = box21980_8_gram21_run32 :=
  run_from_eq row21980Orientation.signs 32 6 0x316063b9b352b640b210b0949460b096904343614051603153214321502194602130321063b9b352b25140516031542153212130321063b94276b352b0527461b25153215021213071203210 box21980_8_gram21_run0_eq (box21980_8_gram21_run32_eq)

def box21980_8_gram21 : Tree 12 := .close 38 0x316063b9b352b640b210b0949460b096904343614051603153214321502194602130321063b9b352b25140516031542153212130321063b94276b352b0527461b25153215021213071203210
private theorem box21980_8_gram21_checked : box21980_8_gram21.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box21980_8_gram21_run (by decide +kernel)

def box21980_8_gram19 : Tree 12 := .split 2 0x7164b641 1 2 (95131475307973) box21980_8_gram20 box21980_8_gram21
private theorem box21980_8_gram19_checked : box21980_8_gram19.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram19_run box21980_8_gram19_left_eq box21980_8_gram19_right_eq box21980_8_gram20_checked box21980_8_gram21_checked

def box21980_8_gram15 : Tree 12 := .split 0 0x0 1 6 (-111233385487764) box21980_8_gram16 box21980_8_gram19
private theorem box21980_8_gram15_checked : box21980_8_gram15.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram15_run box21980_8_gram15_left_eq box21980_8_gram15_right_eq box21980_8_gram16_checked box21980_8_gram19_checked

def box21980_8_gram13 : Tree 12 := .split 13 0x2130742032107032405154215021213032105432432121303210 1 6 (-126043247540034) box21980_8_gram14 box21980_8_gram15
private theorem box21980_8_gram13_checked : box21980_8_gram13.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram13_run box21980_8_gram13_left_eq box21980_8_gram13_right_eq box21980_8_gram14_checked box21980_8_gram15_checked

def box21980_8_gram1 : Tree 12 := .split 5 0x21303210215321303210 1 2 (85062988364745) box21980_8_gram2 box21980_8_gram13
private theorem box21980_8_gram1_checked : box21980_8_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_8_gram1_run box21980_8_gram1_left_eq box21980_8_gram1_right_eq box21980_8_gram2_checked box21980_8_gram13_checked

private def box21980_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram0_right.bind (run row21980Orientation.signs 10 0x2153321021532130321021533210213063103210))).map Grid.toRows)
private def box21980_8_gram22_run0 : Option (Grid 12) := box21980_8_gram22_run0Rows.map Grid.ofRows
private theorem box21980_8_gram22_run0_eq : (box21980_8_gram0_right.bind (run row21980Orientation.signs 10 0x2153321021532130321021533210213063103210)) = box21980_8_gram22_run0 := by decide +kernel

private theorem box21980_8_gram22_run : box21980_8_gram0_right.bind (run row21980Orientation.signs 10 0x2153321021532130321021533210213063103210) = box21980_8_gram22_run0 :=
  box21980_8_gram22_run0_eq

private def box21980_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram22_run0 0 0 1 2 (85062988364745) false).map Grid.toRows)
private def box21980_8_gram22_left : Option (Grid 12) := box21980_8_gram22_leftRows.map Grid.ofRows
private theorem box21980_8_gram22_left_eq : splitChild? row21980Orientation.signs box21980_8_gram22_run0 0 0 1 2 (85062988364745) false = box21980_8_gram22_left := by decide +kernel

private def box21980_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram22_run0 0 0 1 2 (85062988364745) true).map Grid.toRows)
private def box21980_8_gram22_right : Option (Grid 12) := box21980_8_gram22_rightRows.map Grid.ofRows
private theorem box21980_8_gram22_right_eq : splitChild? row21980Orientation.signs box21980_8_gram22_run0 0 0 1 2 (85062988364745) true = box21980_8_gram22_right := by decide +kernel

private def box21980_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram22_left.bind (run row21980Orientation.signs 18 0x217671626132326163416321432132107164215371527432613232516341532143213210))).map Grid.toRows)
private def box21980_8_gram23_run0 : Option (Grid 12) := box21980_8_gram23_run0Rows.map Grid.ofRows
private theorem box21980_8_gram23_run0_eq : (box21980_8_gram22_left.bind (run row21980Orientation.signs 18 0x217671626132326163416321432132107164215371527432613232516341532143213210)) = box21980_8_gram23_run0 := by decide +kernel

private theorem box21980_8_gram23_run : box21980_8_gram22_left.bind (run row21980Orientation.signs 18 0x217671626132326163416321432132107164215371527432613232516341532143213210) = box21980_8_gram23_run0 :=
  box21980_8_gram23_run0_eq

def box21980_8_gram23 : Tree 12 := .close 18 0x217671626132326163416321432132107164215371527432613232516341532143213210
private theorem box21980_8_gram23_checked : box21980_8_gram23.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram23_run (by decide +kernel)

private def box21980_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram22_right.bind (run row21980Orientation.signs 14 0x43216172213071203210637271327032213032105432432121303210))).map Grid.toRows)
private def box21980_8_gram24_run0 : Option (Grid 12) := box21980_8_gram24_run0Rows.map Grid.ofRows
private theorem box21980_8_gram24_run0_eq : (box21980_8_gram22_right.bind (run row21980Orientation.signs 14 0x43216172213071203210637271327032213032105432432121303210)) = box21980_8_gram24_run0 := by decide +kernel

private theorem box21980_8_gram24_run : box21980_8_gram22_right.bind (run row21980Orientation.signs 14 0x43216172213071203210637271327032213032105432432121303210) = box21980_8_gram24_run0 :=
  box21980_8_gram24_run0_eq

private def box21980_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram24_run0 0 0 1 6 (-68434677222704) false).map Grid.toRows)
private def box21980_8_gram24_left : Option (Grid 12) := box21980_8_gram24_leftRows.map Grid.ofRows
private theorem box21980_8_gram24_left_eq : splitChild? row21980Orientation.signs box21980_8_gram24_run0 0 0 1 6 (-68434677222704) false = box21980_8_gram24_left := by decide +kernel

private def box21980_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram24_run0 0 0 1 6 (-68434677222704) true).map Grid.toRows)
private def box21980_8_gram24_right : Option (Grid 12) := box21980_8_gram24_rightRows.map Grid.ofRows
private theorem box21980_8_gram24_right_eq : splitChild? row21980Orientation.signs box21980_8_gram24_run0 0 0 1 6 (-68434677222704) true = box21980_8_gram24_right := by decide +kernel

private def box21980_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram24_left.bind (run row21980Orientation.signs 4 0x7420403143616310))).map Grid.toRows)
private def box21980_8_gram25_run0 : Option (Grid 12) := box21980_8_gram25_run0Rows.map Grid.ofRows
private theorem box21980_8_gram25_run0_eq : (box21980_8_gram24_left.bind (run row21980Orientation.signs 4 0x7420403143616310)) = box21980_8_gram25_run0 := by decide +kernel

private theorem box21980_8_gram25_run : box21980_8_gram24_left.bind (run row21980Orientation.signs 4 0x7420403143616310) = box21980_8_gram25_run0 :=
  box21980_8_gram25_run0_eq

private def box21980_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram25_run0 0 0 1 6 (-82429100329099) false).map Grid.toRows)
private def box21980_8_gram25_left : Option (Grid 12) := box21980_8_gram25_leftRows.map Grid.ofRows
private theorem box21980_8_gram25_left_eq : splitChild? row21980Orientation.signs box21980_8_gram25_run0 0 0 1 6 (-82429100329099) false = box21980_8_gram25_left := by decide +kernel

private def box21980_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram25_run0 0 0 1 6 (-82429100329099) true).map Grid.toRows)
private def box21980_8_gram25_right : Option (Grid 12) := box21980_8_gram25_rightRows.map Grid.ofRows
private theorem box21980_8_gram25_right_eq : splitChild? row21980Orientation.signs box21980_8_gram25_run0 0 0 1 6 (-82429100329099) true = box21980_8_gram25_right := by decide +kernel

private def box21980_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram25_left.bind (run row21980Orientation.signs 4 0x4361631071646031))).map Grid.toRows)
private def box21980_8_gram26_run0 : Option (Grid 12) := box21980_8_gram26_run0Rows.map Grid.ofRows
private theorem box21980_8_gram26_run0_eq : (box21980_8_gram25_left.bind (run row21980Orientation.signs 4 0x4361631071646031)) = box21980_8_gram26_run0 := by decide +kernel

private theorem box21980_8_gram26_run : box21980_8_gram25_left.bind (run row21980Orientation.signs 4 0x4361631071646031) = box21980_8_gram26_run0 :=
  box21980_8_gram26_run0_eq

private def box21980_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram26_run0 0 0 1 2 (95131475307973) false).map Grid.toRows)
private def box21980_8_gram26_left : Option (Grid 12) := box21980_8_gram26_leftRows.map Grid.ofRows
private theorem box21980_8_gram26_left_eq : splitChild? row21980Orientation.signs box21980_8_gram26_run0 0 0 1 2 (95131475307973) false = box21980_8_gram26_left := by decide +kernel

private def box21980_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_8_gram26_run0 0 0 1 2 (95131475307973) true).map Grid.toRows)
private def box21980_8_gram26_right : Option (Grid 12) := box21980_8_gram26_rightRows.map Grid.ofRows
private theorem box21980_8_gram26_right_eq : splitChild? row21980Orientation.signs box21980_8_gram26_run0 0 0 1 2 (95131475307973) true = box21980_8_gram26_right := by decide +kernel

private def box21980_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram26_left.bind (run row21980Orientation.signs 4 0x6431632143213210))).map Grid.toRows)
private def box21980_8_gram27_run0 : Option (Grid 12) := box21980_8_gram27_run0Rows.map Grid.ofRows
private theorem box21980_8_gram27_run0_eq : (box21980_8_gram26_left.bind (run row21980Orientation.signs 4 0x6431632143213210)) = box21980_8_gram27_run0 := by decide +kernel

private theorem box21980_8_gram27_run : box21980_8_gram26_left.bind (run row21980Orientation.signs 4 0x6431632143213210) = box21980_8_gram27_run0 :=
  box21980_8_gram27_run0_eq

def box21980_8_gram27 : Tree 12 := .close 4 0x6431632143213210
private theorem box21980_8_gram27_checked : box21980_8_gram27.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box21980_8_gram27_run (by decide +kernel)

private def box21980_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram26_right.bind (run row21980Orientation.signs 32 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b6402130712063103210b096b6939043637240516031542153214321b02150219460b64021303210427673856372b352b05275327461b25140516541542153215021213071203210))).map Grid.toRows)
private def box21980_8_gram28_run0 : Option (Grid 12) := box21980_8_gram28_run0Rows.map Grid.ofRows
private theorem box21980_8_gram28_run0_eq : (box21980_8_gram26_right.bind (run row21980Orientation.signs 32 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b6402130712063103210b096b6939043637240516031542153214321b02150219460b64021303210427673856372b352b05275327461b25140516541542153215021213071203210)) = box21980_8_gram28_run0 := by decide +kernel

private def box21980_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram28_run0.bind (run row21980Orientation.signs 32 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b640213071206310))).map Grid.toRows)
private def box21980_8_gram28_run32 : Option (Grid 12) := box21980_8_gram28_run32Rows.map Grid.ofRows
private theorem box21980_8_gram28_run32_eq : (box21980_8_gram28_run0.bind (run row21980Orientation.signs 32 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b640213071206310)) = box21980_8_gram28_run32 := by decide +kernel

private def box21980_8_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram28_run32.bind (run row21980Orientation.signs 14 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043))).map Grid.toRows)
private def box21980_8_gram28_run64 : Option (Grid 12) := box21980_8_gram28_run64Rows.map Grid.ofRows
private theorem box21980_8_gram28_run64_eq : (box21980_8_gram28_run32.bind (run row21980Orientation.signs 14 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043)) = box21980_8_gram28_run64 := by decide +kernel

private theorem box21980_8_gram28_run : box21980_8_gram26_right.bind (run row21980Orientation.signs 78 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b6402130712063103210b096b6939043637240516031542153214321b02150219460b64021303210427673856372b352b05275327461b25140516541542153215021213071203210) = box21980_8_gram28_run64 :=
  run_from_eq row21980Orientation.signs 32 46 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b6402130712063103210b096b6939043637240516031542153214321b02150219460b64021303210427673856372b352b05275327461b25140516541542153215021213071203210 box21980_8_gram28_run0_eq (run_from_eq row21980Orientation.signs 32 14 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b640213071206310 box21980_8_gram28_run32_eq (box21980_8_gram28_run64_eq))

def box21980_8_gram28 : Tree 12 := .close 78 0x43b9b396b3524361532194b09460b6406310b2103210b065b0949043653243614051603154214321502194b0b690946021306310321063b9b0964276b0659043b352653274614361b251405160315421b6909460b6402130712063103210b096b6939043637240516031542153214321b02150219460b64021303210427673856372b352b05275327461b25140516541542153215021213071203210
private theorem box21980_8_gram28_checked : box21980_8_gram28.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box21980_8_gram28_run (by decide +kernel)

def box21980_8_gram26 : Tree 12 := .split 4 0x4361631071646031 1 2 (95131475307973) box21980_8_gram27 box21980_8_gram28
private theorem box21980_8_gram26_checked : box21980_8_gram26.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box21980_8_gram26_run box21980_8_gram26_left_eq box21980_8_gram26_right_eq box21980_8_gram27_checked box21980_8_gram28_checked

private def box21980_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram25_right.bind (run row21980Orientation.signs 4 0x3162613263416321))).map Grid.toRows)
private def box21980_8_gram29_run0 : Option (Grid 12) := box21980_8_gram29_run0Rows.map Grid.ofRows
private theorem box21980_8_gram29_run0_eq : (box21980_8_gram25_right.bind (run row21980Orientation.signs 4 0x3162613263416321)) = box21980_8_gram29_run0 := by decide +kernel

private theorem box21980_8_gram29_run : box21980_8_gram25_right.bind (run row21980Orientation.signs 4 0x3162613263416321) = box21980_8_gram29_run0 :=
  box21980_8_gram29_run0_eq

def box21980_8_gram29 : Tree 12 := .close 4 0x3162613263416321
private theorem box21980_8_gram29_checked : box21980_8_gram29.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box21980_8_gram29_run (by decide +kernel)

def box21980_8_gram25 : Tree 12 := .split 4 0x7420403143616310 1 6 (-82429100329099) box21980_8_gram26 box21980_8_gram29
private theorem box21980_8_gram25_checked : box21980_8_gram25.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box21980_8_gram25_run box21980_8_gram25_left_eq box21980_8_gram25_right_eq box21980_8_gram26_checked box21980_8_gram29_checked

private def box21980_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_8_gram24_right.bind (run row21980Orientation.signs 2 0x64316321))).map Grid.toRows)
private def box21980_8_gram30_run0 : Option (Grid 12) := box21980_8_gram30_run0Rows.map Grid.ofRows
private theorem box21980_8_gram30_run0_eq : (box21980_8_gram24_right.bind (run row21980Orientation.signs 2 0x64316321)) = box21980_8_gram30_run0 := by decide +kernel

private theorem box21980_8_gram30_run : box21980_8_gram24_right.bind (run row21980Orientation.signs 2 0x64316321) = box21980_8_gram30_run0 :=
  box21980_8_gram30_run0_eq

def box21980_8_gram30 : Tree 12 := .close 2 0x64316321
private theorem box21980_8_gram30_checked : box21980_8_gram30.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box21980_8_gram30_run (by decide +kernel)

def box21980_8_gram24 : Tree 12 := .split 14 0x43216172213071203210637271327032213032105432432121303210 1 6 (-68434677222704) box21980_8_gram25 box21980_8_gram30
private theorem box21980_8_gram24_checked : box21980_8_gram24.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram24_run box21980_8_gram24_left_eq box21980_8_gram24_right_eq box21980_8_gram25_checked box21980_8_gram30_checked

def box21980_8_gram22 : Tree 12 := .split 10 0x2153321021532130321021533210213063103210 1 2 (85062988364745) box21980_8_gram23 box21980_8_gram24
private theorem box21980_8_gram22_checked : box21980_8_gram22.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_8_gram22_run box21980_8_gram22_left_eq box21980_8_gram22_right_eq box21980_8_gram23_checked box21980_8_gram24_checked

def box21980_8_gram0 : Tree 12 := .split 2 0x73856185 1 6 (-96423523435493) box21980_8_gram1 box21980_8_gram22
private theorem box21980_8_gram0_checked : box21980_8_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_8_start = true :=
  Tree.checkToFrom_split_eq box21980_8_gram0_run box21980_8_gram0_left_eq box21980_8_gram0_right_eq box21980_8_gram1_checked box21980_8_gram22_checked

def box21980_8 : CoherenceTree 12 := .box box21980_8_gram0

theorem box21980_8_checked : box21980_8.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21980_8_gram0)
    box21980_8_start_eq box21980_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
