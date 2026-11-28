module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13176_11_start : Option (Grid 12) := box13176_11_startRows.map Grid.ofRows
private theorem box13176_11_start_eq : (some (angleStart row13176Pattern row13176Cuts (208959985835573, 209329421742506))) = box13176_11_start := by decide +kernel

private def box13176_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_start.bind (run row13176Orientation.signs 24 0x4251213061baa154b05470544031327084b54375b174517464b953b854b754a7b1a751a7a9b6a8b597b451a4a1746372))).map Grid.toRows)
private def box13176_11_gram0_run0 : Option (Grid 12) := box13176_11_gram0_run0Rows.map Grid.ofRows
private theorem box13176_11_gram0_run0_eq : (box13176_11_start.bind (run row13176Orientation.signs 24 0x4251213061baa154b05470544031327084b54375b174517464b953b854b754a7b1a751a7a9b6a8b597b451a4a1746372)) = box13176_11_gram0_run0 := by decide +kernel

private theorem box13176_11_gram0_run : box13176_11_start.bind (run row13176Orientation.signs 24 0x4251213061baa154b05470544031327084b54375b174517464b953b854b754a7b1a751a7a9b6a8b597b451a4a1746372) = box13176_11_gram0_run0 :=
  box13176_11_gram0_run0_eq

private def box13176_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram0_run0 0 0 3 9 (149055085043382) false).map Grid.toRows)
private def box13176_11_gram0_left : Option (Grid 12) := box13176_11_gram0_leftRows.map Grid.ofRows
private theorem box13176_11_gram0_left_eq : splitChild? row13176Orientation.signs box13176_11_gram0_run0 0 0 3 9 (149055085043382) false = box13176_11_gram0_left := by decide +kernel

private def box13176_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram0_run0 0 0 3 9 (149055085043382) true).map Grid.toRows)
private def box13176_11_gram0_right : Option (Grid 12) := box13176_11_gram0_rightRows.map Grid.ofRows
private theorem box13176_11_gram0_right_eq : splitChild? row13176Orientation.signs box13176_11_gram0_run0 0 0 3 9 (149055085043382) true = box13176_11_gram0_right := by decide +kernel

private def box13176_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8))).map Grid.toRows)
private def box13176_11_gram1_run0 : Option (Grid 12) := box13176_11_gram1_run0Rows.map Grid.ofRows
private theorem box13176_11_gram1_run0_eq : (box13176_11_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8)) = box13176_11_gram1_run0 := by decide +kernel

private theorem box13176_11_gram1_run : box13176_11_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8) = box13176_11_gram1_run0 :=
  box13176_11_gram1_run0_eq

private def box13176_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram1_run0 0 0 1 6 (21799214429326) false).map Grid.toRows)
private def box13176_11_gram1_left : Option (Grid 12) := box13176_11_gram1_leftRows.map Grid.ofRows
private theorem box13176_11_gram1_left_eq : splitChild? row13176Orientation.signs box13176_11_gram1_run0 0 0 1 6 (21799214429326) false = box13176_11_gram1_left := by decide +kernel

private def box13176_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram1_run0 0 0 1 6 (21799214429326) true).map Grid.toRows)
private def box13176_11_gram1_right : Option (Grid 12) := box13176_11_gram1_rightRows.map Grid.ofRows
private theorem box13176_11_gram1_right_eq : splitChild? row13176Orientation.signs box13176_11_gram1_run0 0 0 1 6 (21799214429326) true = box13176_11_gram1_right := by decide +kernel

private def box13176_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram1_left.bind (run row13176Orientation.signs 22 0x312021a551747183a28681a582655174718386a165a1a86181a682a581a5a285a875617464a787b676a17651))).map Grid.toRows)
private def box13176_11_gram2_run0 : Option (Grid 12) := box13176_11_gram2_run0Rows.map Grid.ofRows
private theorem box13176_11_gram2_run0_eq : (box13176_11_gram1_left.bind (run row13176Orientation.signs 22 0x312021a551747183a28681a582655174718386a165a1a86181a682a581a5a285a875617464a787b676a17651)) = box13176_11_gram2_run0 := by decide +kernel

private theorem box13176_11_gram2_run : box13176_11_gram1_left.bind (run row13176Orientation.signs 22 0x312021a551747183a28681a582655174718386a165a1a86181a682a581a5a285a875617464a787b676a17651) = box13176_11_gram2_run0 :=
  box13176_11_gram2_run0_eq

def box13176_11_gram2 : Tree 12 := .close 22 0x312021a551747183a28681a582655174718386a165a1a86181a682a581a5a285a875617464a787b676a17651
private theorem box13176_11_gram2_checked : box13176_11_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box13176_11_gram2_run (by decide +kernel)

private def box13176_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram1_right.bind (run row13176Orientation.signs 3 0x97b676a164a1))).map Grid.toRows)
private def box13176_11_gram3_run0 : Option (Grid 12) := box13176_11_gram3_run0Rows.map Grid.ofRows
private theorem box13176_11_gram3_run0_eq : (box13176_11_gram1_right.bind (run row13176Orientation.signs 3 0x97b676a164a1)) = box13176_11_gram3_run0 := by decide +kernel

private theorem box13176_11_gram3_run : box13176_11_gram1_right.bind (run row13176Orientation.signs 3 0x97b676a164a1) = box13176_11_gram3_run0 :=
  box13176_11_gram3_run0_eq

private def box13176_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram3_run0 0 0 0 9 (-49532591472286) false).map Grid.toRows)
private def box13176_11_gram3_left : Option (Grid 12) := box13176_11_gram3_leftRows.map Grid.ofRows
private theorem box13176_11_gram3_left_eq : splitChild? row13176Orientation.signs box13176_11_gram3_run0 0 0 0 9 (-49532591472286) false = box13176_11_gram3_left := by decide +kernel

private def box13176_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram3_run0 0 0 0 9 (-49532591472286) true).map Grid.toRows)
private def box13176_11_gram3_right : Option (Grid 12) := box13176_11_gram3_rightRows.map Grid.ofRows
private theorem box13176_11_gram3_right_eq : splitChild? row13176Orientation.signs box13176_11_gram3_run0 0 0 0 9 (-49532591472286) true = box13176_11_gram3_right := by decide +kernel

private def box13176_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram3_left.bind (run row13176Orientation.signs 1 0xb093))).map Grid.toRows)
private def box13176_11_gram4_run0 : Option (Grid 12) := box13176_11_gram4_run0Rows.map Grid.ofRows
private theorem box13176_11_gram4_run0_eq : (box13176_11_gram3_left.bind (run row13176Orientation.signs 1 0xb093)) = box13176_11_gram4_run0 := by decide +kernel

private theorem box13176_11_gram4_run : box13176_11_gram3_left.bind (run row13176Orientation.signs 1 0xb093) = box13176_11_gram4_run0 :=
  box13176_11_gram4_run0_eq

private def box13176_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram4_run0 0 0 2 4 (-35469883587862) false).map Grid.toRows)
private def box13176_11_gram4_left : Option (Grid 12) := box13176_11_gram4_leftRows.map Grid.ofRows
private theorem box13176_11_gram4_left_eq : splitChild? row13176Orientation.signs box13176_11_gram4_run0 0 0 2 4 (-35469883587862) false = box13176_11_gram4_left := by decide +kernel

private def box13176_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram4_run0 0 0 2 4 (-35469883587862) true).map Grid.toRows)
private def box13176_11_gram4_right : Option (Grid 12) := box13176_11_gram4_rightRows.map Grid.ofRows
private theorem box13176_11_gram4_right_eq : splitChild? row13176Orientation.signs box13176_11_gram4_run0 0 0 2 4 (-35469883587862) true = box13176_11_gram4_right := by decide +kernel

private def box13176_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram4_left.bind (run row13176Orientation.signs 14 0x928082b992b692a6b29682b5b254a254924342a6a276a25432544372))).map Grid.toRows)
private def box13176_11_gram5_run0 : Option (Grid 12) := box13176_11_gram5_run0Rows.map Grid.ofRows
private theorem box13176_11_gram5_run0_eq : (box13176_11_gram4_left.bind (run row13176Orientation.signs 14 0x928082b992b692a6b29682b5b254a254924342a6a276a25432544372)) = box13176_11_gram5_run0 := by decide +kernel

private theorem box13176_11_gram5_run : box13176_11_gram4_left.bind (run row13176Orientation.signs 14 0x928082b992b692a6b29682b5b254a254924342a6a276a25432544372) = box13176_11_gram5_run0 :=
  box13176_11_gram5_run0_eq

def box13176_11_gram5 : Tree 12 := .close 14 0x928082b992b692a6b29682b5b254a254924342a6a276a25432544372
private theorem box13176_11_gram5_checked : box13176_11_gram5.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box13176_11_gram5_run (by decide +kernel)

private def box13176_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram4_right.bind (run row13176Orientation.signs 9 0xa162615265a1a25121306120321060b82154))).map Grid.toRows)
private def box13176_11_gram6_run0 : Option (Grid 12) := box13176_11_gram6_run0Rows.map Grid.ofRows
private theorem box13176_11_gram6_run0_eq : (box13176_11_gram4_right.bind (run row13176Orientation.signs 9 0xa162615265a1a25121306120321060b82154)) = box13176_11_gram6_run0 := by decide +kernel

private theorem box13176_11_gram6_run : box13176_11_gram4_right.bind (run row13176Orientation.signs 9 0xa162615265a1a25121306120321060b82154) = box13176_11_gram6_run0 :=
  box13176_11_gram6_run0_eq

def box13176_11_gram6 : Tree 12 := .close 9 0xa162615265a1a25121306120321060b82154
private theorem box13176_11_gram6_checked : box13176_11_gram6.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box13176_11_gram6_run (by decide +kernel)

def box13176_11_gram4 : Tree 12 := .split 1 0xb093 2 4 (-35469883587862) box13176_11_gram5 box13176_11_gram6
private theorem box13176_11_gram4_checked : box13176_11_gram4.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box13176_11_gram4_run box13176_11_gram4_left_eq box13176_11_gram4_right_eq box13176_11_gram5_checked box13176_11_gram6_checked

private def box13176_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram3_right.bind (run row13176Orientation.signs 28 0x81a5a894819490849130409884759084874040988475a9618740913040988475849087409084847587408490213090b8b074407132707093))).map Grid.toRows)
private def box13176_11_gram7_run0 : Option (Grid 12) := box13176_11_gram7_run0Rows.map Grid.ofRows
private theorem box13176_11_gram7_run0_eq : (box13176_11_gram3_right.bind (run row13176Orientation.signs 28 0x81a5a894819490849130409884759084874040988475a9618740913040988475849087409084847587408490213090b8b074407132707093)) = box13176_11_gram7_run0 := by decide +kernel

private theorem box13176_11_gram7_run : box13176_11_gram3_right.bind (run row13176Orientation.signs 28 0x81a5a894819490849130409884759084874040988475a9618740913040988475849087409084847587408490213090b8b074407132707093) = box13176_11_gram7_run0 :=
  box13176_11_gram7_run0_eq

private def box13176_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram7_run0 0 0 7 8 (128183826121690) false).map Grid.toRows)
private def box13176_11_gram7_left : Option (Grid 12) := box13176_11_gram7_leftRows.map Grid.ofRows
private theorem box13176_11_gram7_left_eq : splitChild? row13176Orientation.signs box13176_11_gram7_run0 0 0 7 8 (128183826121690) false = box13176_11_gram7_left := by decide +kernel

private def box13176_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_11_gram7_run0 0 0 7 8 (128183826121690) true).map Grid.toRows)
private def box13176_11_gram7_right : Option (Grid 12) := box13176_11_gram7_rightRows.map Grid.ofRows
private theorem box13176_11_gram7_right_eq : splitChild? row13176Orientation.signs box13176_11_gram7_run0 0 0 7 8 (128183826121690) true = box13176_11_gram7_right := by decide +kernel

private def box13176_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram7_left.bind (run row13176Orientation.signs 2 0x80748754))).map Grid.toRows)
private def box13176_11_gram8_run0 : Option (Grid 12) := box13176_11_gram8_run0Rows.map Grid.ofRows
private theorem box13176_11_gram8_run0_eq : (box13176_11_gram7_left.bind (run row13176Orientation.signs 2 0x80748754)) = box13176_11_gram8_run0 := by decide +kernel

private theorem box13176_11_gram8_run : box13176_11_gram7_left.bind (run row13176Orientation.signs 2 0x80748754) = box13176_11_gram8_run0 :=
  box13176_11_gram8_run0_eq

def box13176_11_gram8 : Tree 12 := .close 2 0x80748754
private theorem box13176_11_gram8_checked : box13176_11_gram8.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box13176_11_gram8_run (by decide +kernel)

private def box13176_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram7_right.bind (run row13176Orientation.signs 32 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130431093b853b881a5a985b87595a48194908453745174a8548754a15471837043407191304310a9b893b8409881a5b875a8758475819451745074875471839130))).map Grid.toRows)
private def box13176_11_gram9_run0 : Option (Grid 12) := box13176_11_gram9_run0Rows.map Grid.ofRows
private theorem box13176_11_gram9_run0_eq : (box13176_11_gram7_right.bind (run row13176Orientation.signs 32 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130431093b853b881a5a985b87595a48194908453745174a8548754a15471837043407191304310a9b893b8409881a5b875a8758475819451745074875471839130)) = box13176_11_gram9_run0 := by decide +kernel

private def box13176_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram9_run0.bind (run row13176Orientation.signs 32 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130))).map Grid.toRows)
private def box13176_11_gram9_run32 : Option (Grid 12) := box13176_11_gram9_run32Rows.map Grid.ofRows
private theorem box13176_11_gram9_run32_eq : (box13176_11_gram9_run0.bind (run row13176Orientation.signs 32 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130)) = box13176_11_gram9_run32 := by decide +kernel

private def box13176_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram9_run32.bind (run row13176Orientation.signs 10 0x8094409390529271407170415041803121709740))).map Grid.toRows)
private def box13176_11_gram9_run64 : Option (Grid 12) := box13176_11_gram9_run64Rows.map Grid.ofRows
private theorem box13176_11_gram9_run64_eq : (box13176_11_gram9_run32.bind (run row13176Orientation.signs 10 0x8094409390529271407170415041803121709740)) = box13176_11_gram9_run64 := by decide +kernel

private theorem box13176_11_gram9_run : box13176_11_gram7_right.bind (run row13176Orientation.signs 74 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130431093b853b881a5a985b87595a48194908453745174a8548754a15471837043407191304310a9b893b8409881a5b875a8758475819451745074875471839130) = box13176_11_gram9_run64 :=
  run_from_eq row13176Orientation.signs 32 42 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130431093b853b881a5a985b87595a48194908453745174a8548754a15471837043407191304310a9b893b8409881a5b875a8758475819451745074875471839130 box13176_11_gram9_run0_eq (run_from_eq row13176Orientation.signs 32 10 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130 box13176_11_gram9_run32_eq (box13176_11_gram9_run64_eq))

def box13176_11_gram9 : Tree 12 := .close 74 0x8094409390529271407170415041803121709740431093b84098b3a792a681a5a9859785b875a3754375a1b4b9a495a4819480949184a974a3745374b1745174a8548754a35471834071a2519741704184909130431093b853b881a5a985b87595a48194908453745174a8548754a15471837043407191304310a9b893b8409881a5b875a8758475819451745074875471839130
private theorem box13176_11_gram9_checked : box13176_11_gram9.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box13176_11_gram9_run (by decide +kernel)

def box13176_11_gram7 : Tree 12 := .split 28 0x81a5a894819490849130409884759084874040988475a9618740913040988475849087409084847587408490213090b8b074407132707093 7 8 (128183826121690) box13176_11_gram8 box13176_11_gram9
private theorem box13176_11_gram7_checked : box13176_11_gram7.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13176_11_gram7_run box13176_11_gram7_left_eq box13176_11_gram7_right_eq box13176_11_gram8_checked box13176_11_gram9_checked

def box13176_11_gram3 : Tree 12 := .split 3 0x97b676a164a1 0 9 (-49532591472286) box13176_11_gram4 box13176_11_gram7
private theorem box13176_11_gram3_checked : box13176_11_gram3.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box13176_11_gram3_run box13176_11_gram3_left_eq box13176_11_gram3_right_eq box13176_11_gram4_checked box13176_11_gram7_checked

def box13176_11_gram1 : Tree 12 := .split 5 0x86b986b3908363b993b8 1 6 (21799214429326) box13176_11_gram2 box13176_11_gram3
private theorem box13176_11_gram1_checked : box13176_11_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13176_11_gram1_run box13176_11_gram1_left_eq box13176_11_gram1_right_eq box13176_11_gram2_checked box13176_11_gram3_checked

private def box13176_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_11_gram0_right.bind (run row13176Orientation.signs 1 0xb398))).map Grid.toRows)
private def box13176_11_gram10_run0 : Option (Grid 12) := box13176_11_gram10_run0Rows.map Grid.ofRows
private theorem box13176_11_gram10_run0_eq : (box13176_11_gram0_right.bind (run row13176Orientation.signs 1 0xb398)) = box13176_11_gram10_run0 := by decide +kernel

private theorem box13176_11_gram10_run : box13176_11_gram0_right.bind (run row13176Orientation.signs 1 0xb398) = box13176_11_gram10_run0 :=
  box13176_11_gram10_run0_eq

def box13176_11_gram10 : Tree 12 := .close 1 0xb398
private theorem box13176_11_gram10_checked : box13176_11_gram10.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box13176_11_gram10_run (by decide +kernel)

def box13176_11_gram0 : Tree 12 := .split 24 0x4251213061baa154b05470544031327084b54375b174517464b953b854b754a7b1a751a7a9b6a8b597b451a4a1746372 3 9 (149055085043382) box13176_11_gram1 box13176_11_gram10
private theorem box13176_11_gram0_checked : box13176_11_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_11_start = true :=
  Tree.checkToFrom_split_eq box13176_11_gram0_run box13176_11_gram0_left_eq box13176_11_gram0_right_eq box13176_11_gram1_checked box13176_11_gram10_checked

def box13176_11 : CoherenceTree 12 := .box box13176_11_gram0

theorem box13176_11_checked : box13176_11.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13176_11_gram0)
    box13176_11_start_eq box13176_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
