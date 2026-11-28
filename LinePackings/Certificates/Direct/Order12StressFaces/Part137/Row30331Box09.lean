module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30331_9_start : Option (Grid 12) := box30331_9_startRows.map Grid.ofRows
private theorem box30331_9_start_eq : (some (angleStart row30331Pattern row30331Cuts (208959985835573, 209329421742506))) = box30331_9_start := by decide +kernel

private def box30331_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_start.bind (run row30331Orientation.signs 8 0xa894918492a6a9b481b481b9a9b8a1b4))).map Grid.toRows)
private def box30331_9_gram0_run0 : Option (Grid 12) := box30331_9_gram0_run0Rows.map Grid.ofRows
private theorem box30331_9_gram0_run0_eq : (box30331_9_start.bind (run row30331Orientation.signs 8 0xa894918492a6a9b481b481b9a9b8a1b4)) = box30331_9_gram0_run0 := by decide +kernel

private theorem box30331_9_gram0_run : box30331_9_start.bind (run row30331Orientation.signs 8 0xa894918492a6a9b481b481b9a9b8a1b4) = box30331_9_gram0_run0 :=
  box30331_9_gram0_run0_eq

private def box30331_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram0_run0 0 0 4 7 (-80461204317853) false).map Grid.toRows)
private def box30331_9_gram0_left : Option (Grid 12) := box30331_9_gram0_leftRows.map Grid.ofRows
private theorem box30331_9_gram0_left_eq : splitChild? row30331Orientation.signs box30331_9_gram0_run0 0 0 4 7 (-80461204317853) false = box30331_9_gram0_left := by decide +kernel

private def box30331_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram0_run0 0 0 4 7 (-80461204317853) true).map Grid.toRows)
private def box30331_9_gram0_right : Option (Grid 12) := box30331_9_gram0_rightRows.map Grid.ofRows
private theorem box30331_9_gram0_right_eq : splitChild? row30331Orientation.signs box30331_9_gram0_run0 0 0 4 7 (-80461204317853) true = box30331_9_gram0_right := by decide +kernel

private def box30331_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram0_left.bind (run row30331Orientation.signs 3 0x749371933197))).map Grid.toRows)
private def box30331_9_gram1_run0 : Option (Grid 12) := box30331_9_gram1_run0Rows.map Grid.ofRows
private theorem box30331_9_gram1_run0_eq : (box30331_9_gram0_left.bind (run row30331Orientation.signs 3 0x749371933197)) = box30331_9_gram1_run0 := by decide +kernel

private theorem box30331_9_gram1_run : box30331_9_gram0_left.bind (run row30331Orientation.signs 3 0x749371933197) = box30331_9_gram1_run0 :=
  box30331_9_gram1_run0_eq

private def box30331_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram1_run0 0 0 4 7 (-106275496208653) false).map Grid.toRows)
private def box30331_9_gram1_left : Option (Grid 12) := box30331_9_gram1_leftRows.map Grid.ofRows
private theorem box30331_9_gram1_left_eq : splitChild? row30331Orientation.signs box30331_9_gram1_run0 0 0 4 7 (-106275496208653) false = box30331_9_gram1_left := by decide +kernel

private def box30331_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram1_run0 0 0 4 7 (-106275496208653) true).map Grid.toRows)
private def box30331_9_gram1_right : Option (Grid 12) := box30331_9_gram1_rightRows.map Grid.ofRows
private theorem box30331_9_gram1_right_eq : splitChild? row30331Orientation.signs box30331_9_gram1_run0 0 0 4 7 (-106275496208653) true = box30331_9_gram1_right := by decide +kernel

private def box30331_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram1_left.bind (run row30331Orientation.signs 32 0xa09690844093605240b1a08790876087907680767093b0835083804390526052a0b140b1a05176a865a885b7a58795879276b17587b490b374937193b08350838573875397439543b043804393b843b876a853b7439787b471b47694b374))).map Grid.toRows)
private def box30331_9_gram2_run0 : Option (Grid 12) := box30331_9_gram2_run0Rows.map Grid.ofRows
private theorem box30331_9_gram2_run0_eq : (box30331_9_gram1_left.bind (run row30331Orientation.signs 32 0xa09690844093605240b1a08790876087907680767093b0835083804390526052a0b140b1a05176a865a885b7a58795879276b17587b490b374937193b08350838573875397439543b043804393b843b876a853b7439787b471b47694b374)) = box30331_9_gram2_run0 := by decide +kernel

private def box30331_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram2_run0.bind (run row30331Orientation.signs 15 0xa09690844093605240b1a08790876087907680767093b083508380439052))).map Grid.toRows)
private def box30331_9_gram2_run32 : Option (Grid 12) := box30331_9_gram2_run32Rows.map Grid.ofRows
private theorem box30331_9_gram2_run32_eq : (box30331_9_gram2_run0.bind (run row30331Orientation.signs 15 0xa09690844093605240b1a08790876087907680767093b083508380439052)) = box30331_9_gram2_run32 := by decide +kernel

private theorem box30331_9_gram2_run : box30331_9_gram1_left.bind (run row30331Orientation.signs 47 0xa09690844093605240b1a08790876087907680767093b0835083804390526052a0b140b1a05176a865a885b7a58795879276b17587b490b374937193b08350838573875397439543b043804393b843b876a853b7439787b471b47694b374) = box30331_9_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 15 0xa09690844093605240b1a08790876087907680767093b0835083804390526052a0b140b1a05176a865a885b7a58795879276b17587b490b374937193b08350838573875397439543b043804393b843b876a853b7439787b471b47694b374 box30331_9_gram2_run0_eq (box30331_9_gram2_run32_eq)

def box30331_9_gram2 : Tree 12 := .close 47 0xa09690844093605240b1a08790876087907680767093b0835083804390526052a0b140b1a05176a865a885b7a58795879276b17587b490b374937193b08350838573875397439543b043804393b843b876a853b7439787b471b47694b374
private theorem box30331_9_gram2_checked : box30331_9_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_9_gram2_run (by decide +kernel)

private def box30331_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram1_right.bind (run row30331Orientation.signs 10 0x4251219742a6a27664a954b792a6a9b497b4ba74))).map Grid.toRows)
private def box30331_9_gram3_run0 : Option (Grid 12) := box30331_9_gram3_run0Rows.map Grid.ofRows
private theorem box30331_9_gram3_run0_eq : (box30331_9_gram1_right.bind (run row30331Orientation.signs 10 0x4251219742a6a27664a954b792a6a9b497b4ba74)) = box30331_9_gram3_run0 := by decide +kernel

private theorem box30331_9_gram3_run : box30331_9_gram1_right.bind (run row30331Orientation.signs 10 0x4251219742a6a27664a954b792a6a9b497b4ba74) = box30331_9_gram3_run0 :=
  box30331_9_gram3_run0_eq

private def box30331_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram3_run0 0 0 4 7 (-93368350263253) false).map Grid.toRows)
private def box30331_9_gram3_left : Option (Grid 12) := box30331_9_gram3_leftRows.map Grid.ofRows
private theorem box30331_9_gram3_left_eq : splitChild? row30331Orientation.signs box30331_9_gram3_run0 0 0 4 7 (-93368350263253) false = box30331_9_gram3_left := by decide +kernel

private def box30331_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram3_run0 0 0 4 7 (-93368350263253) true).map Grid.toRows)
private def box30331_9_gram3_right : Option (Grid 12) := box30331_9_gram3_rightRows.map Grid.ofRows
private theorem box30331_9_gram3_right_eq : splitChild? row30331Orientation.signs box30331_9_gram3_run0 0 0 4 7 (-93368350263253) true = box30331_9_gram3_right := by decide +kernel

private def box30331_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram3_left.bind (run row30331Orientation.signs 25 0x42a7a29672b5b2a5b2a492a4b27442a7a587a296927442534251a54154b753b732972197b38792a6a9b497b487b48794ba74))).map Grid.toRows)
private def box30331_9_gram4_run0 : Option (Grid 12) := box30331_9_gram4_run0Rows.map Grid.ofRows
private theorem box30331_9_gram4_run0_eq : (box30331_9_gram3_left.bind (run row30331Orientation.signs 25 0x42a7a29672b5b2a5b2a492a4b27442a7a587a296927442534251a54154b753b732972197b38792a6a9b497b487b48794ba74)) = box30331_9_gram4_run0 := by decide +kernel

private theorem box30331_9_gram4_run : box30331_9_gram3_left.bind (run row30331Orientation.signs 25 0x42a7a29672b5b2a5b2a492a4b27442a7a587a296927442534251a54154b753b732972197b38792a6a9b497b487b48794ba74) = box30331_9_gram4_run0 :=
  box30331_9_gram4_run0_eq

def box30331_9_gram4 : Tree 12 := .close 25 0x42a7a29672b5b2a5b2a492a4b27442a7a587a296927442534251a54154b753b732972197b38792a6a9b497b487b48794ba74
private theorem box30331_9_gram4_checked : box30331_9_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30331_9_gram4_run (by decide +kernel)

private def box30331_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram3_right.bind (run row30331Orientation.signs 21 0x75b4547343515341312043b854b753b7329731972197b38792a6a9b497b487b471b48794ba7492747154))).map Grid.toRows)
private def box30331_9_gram5_run0 : Option (Grid 12) := box30331_9_gram5_run0Rows.map Grid.ofRows
private theorem box30331_9_gram5_run0_eq : (box30331_9_gram3_right.bind (run row30331Orientation.signs 21 0x75b4547343515341312043b854b753b7329731972197b38792a6a9b497b487b471b48794ba7492747154)) = box30331_9_gram5_run0 := by decide +kernel

private theorem box30331_9_gram5_run : box30331_9_gram3_right.bind (run row30331Orientation.signs 21 0x75b4547343515341312043b854b753b7329731972197b38792a6a9b497b487b471b48794ba7492747154) = box30331_9_gram5_run0 :=
  box30331_9_gram5_run0_eq

def box30331_9_gram5 : Tree 12 := .close 21 0x75b4547343515341312043b854b753b7329731972197b38792a6a9b497b487b471b48794ba7492747154
private theorem box30331_9_gram5_checked : box30331_9_gram5.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box30331_9_gram5_run (by decide +kernel)

def box30331_9_gram3 : Tree 12 := .split 10 0x4251219742a6a27664a954b792a6a9b497b4ba74 4 7 (-93368350263253) box30331_9_gram4 box30331_9_gram5
private theorem box30331_9_gram3_checked : box30331_9_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30331_9_gram3_run box30331_9_gram3_left_eq box30331_9_gram3_right_eq box30331_9_gram4_checked box30331_9_gram5_checked

def box30331_9_gram1 : Tree 12 := .split 3 0x749371933197 4 7 (-106275496208653) box30331_9_gram2 box30331_9_gram3
private theorem box30331_9_gram1_checked : box30331_9_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_9_gram1_run box30331_9_gram1_left_eq box30331_9_gram1_right_eq box30331_9_gram2_checked box30331_9_gram3_checked

private theorem box30331_9_gram6_run : box30331_9_gram0_right.bind (run row30331Orientation.signs 0 0x0) = box30331_9_gram0_right :=
  run_from_zero row30331Orientation.signs 0 box30331_9_gram0_right

private def box30331_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram0_right 0 0 4 7 (-54619783288282) false).map Grid.toRows)
private def box30331_9_gram6_left : Option (Grid 12) := box30331_9_gram6_leftRows.map Grid.ofRows
private theorem box30331_9_gram6_left_eq : splitChild? row30331Orientation.signs box30331_9_gram0_right 0 0 4 7 (-54619783288282) false = box30331_9_gram6_left := by decide +kernel

private def box30331_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_9_gram0_right 0 0 4 7 (-54619783288282) true).map Grid.toRows)
private def box30331_9_gram6_right : Option (Grid 12) := box30331_9_gram6_rightRows.map Grid.ofRows
private theorem box30331_9_gram6_right_eq : splitChild? row30331Orientation.signs box30331_9_gram0_right 0 0 4 7 (-54619783288282) true = box30331_9_gram6_right := by decide +kernel

private def box30331_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram6_left.bind (run row30331Orientation.signs 32 0xb17571b4b174719374a2425154312130312093b8329731972197a296b17571b492a47193b391425154312130312032972197a296b17592747193425121303120429732973197219771b4927471544253425193b843b854b753b732972197b38792a6a9b497b487b471a48794ba74))).map Grid.toRows)
private def box30331_9_gram7_run0 : Option (Grid 12) := box30331_9_gram7_run0Rows.map Grid.ofRows
private theorem box30331_9_gram7_run0_eq : (box30331_9_gram6_left.bind (run row30331Orientation.signs 32 0xb17571b4b174719374a2425154312130312093b8329731972197a296b17571b492a47193b391425154312130312032972197a296b17592747193425121303120429732973197219771b4927471544253425193b843b854b753b732972197b38792a6a9b497b487b471a48794ba74)) = box30331_9_gram7_run0 := by decide +kernel

private def box30331_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram7_run0.bind (run row30331Orientation.signs 23 0xb17571b4b174719374a2425154312130312093b8329731972197a296b17571b492a47193b3914251543121303120))).map Grid.toRows)
private def box30331_9_gram7_run32 : Option (Grid 12) := box30331_9_gram7_run32Rows.map Grid.ofRows
private theorem box30331_9_gram7_run32_eq : (box30331_9_gram7_run0.bind (run row30331Orientation.signs 23 0xb17571b4b174719374a2425154312130312093b8329731972197a296b17571b492a47193b3914251543121303120)) = box30331_9_gram7_run32 := by decide +kernel

private theorem box30331_9_gram7_run : box30331_9_gram6_left.bind (run row30331Orientation.signs 55 0xb17571b4b174719374a2425154312130312093b8329731972197a296b17571b492a47193b391425154312130312032972197a296b17592747193425121303120429732973197219771b4927471544253425193b843b854b753b732972197b38792a6a9b497b487b471a48794ba74) = box30331_9_gram7_run32 :=
  run_from_eq row30331Orientation.signs 32 23 0xb17571b4b174719374a2425154312130312093b8329731972197a296b17571b492a47193b391425154312130312032972197a296b17592747193425121303120429732973197219771b4927471544253425193b843b854b753b732972197b38792a6a9b497b487b471a48794ba74 box30331_9_gram7_run0_eq (box30331_9_gram7_run32_eq)

def box30331_9_gram7 : Tree 12 := .close 55 0xb17571b4b174719374a2425154312130312093b8329731972197a296b17571b492a47193b391425154312130312032972197a296b17592747193425121303120429732973197219771b4927471544253425193b843b854b753b732972197b38792a6a9b497b487b471a48794ba74
private theorem box30331_9_gram7_checked : box30331_9_gram7.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box30331_9_gram7_run (by decide +kernel)

private def box30331_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram6_right.bind (run row30331Orientation.signs 32 0x807380a2a072704270327291405150212130321082b992b842a8b29882974297329731972197a296729392738273b243321093b843b854b742a7b39731972197b387427597b487b471b471a48794))).map Grid.toRows)
private def box30331_9_gram8_run0 : Option (Grid 12) := box30331_9_gram8_run0Rows.map Grid.ofRows
private theorem box30331_9_gram8_run0_eq : (box30331_9_gram6_right.bind (run row30331Orientation.signs 32 0x807380a2a072704270327291405150212130321082b992b842a8b29882974297329731972197a296729392738273b243321093b843b854b742a7b39731972197b387427597b487b471b471a48794)) = box30331_9_gram8_run0 := by decide +kernel

private def box30331_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_9_gram8_run0.bind (run row30331Orientation.signs 7 0x807380a2a0727042703272914051))).map Grid.toRows)
private def box30331_9_gram8_run32 : Option (Grid 12) := box30331_9_gram8_run32Rows.map Grid.ofRows
private theorem box30331_9_gram8_run32_eq : (box30331_9_gram8_run0.bind (run row30331Orientation.signs 7 0x807380a2a0727042703272914051)) = box30331_9_gram8_run32 := by decide +kernel

private theorem box30331_9_gram8_run : box30331_9_gram6_right.bind (run row30331Orientation.signs 39 0x807380a2a072704270327291405150212130321082b992b842a8b29882974297329731972197a296729392738273b243321093b843b854b742a7b39731972197b387427597b487b471b471a48794) = box30331_9_gram8_run32 :=
  run_from_eq row30331Orientation.signs 32 7 0x807380a2a072704270327291405150212130321082b992b842a8b29882974297329731972197a296729392738273b243321093b843b854b742a7b39731972197b387427597b487b471b471a48794 box30331_9_gram8_run0_eq (box30331_9_gram8_run32_eq)

def box30331_9_gram8 : Tree 12 := .close 39 0x807380a2a072704270327291405150212130321082b992b842a8b29882974297329731972197a296729392738273b243321093b843b854b742a7b39731972197b387427597b487b471b471a48794
private theorem box30331_9_gram8_checked : box30331_9_gram8.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box30331_9_gram8_run (by decide +kernel)

def box30331_9_gram6 : Tree 12 := .split 0 0x0 4 7 (-54619783288282) box30331_9_gram7 box30331_9_gram8
private theorem box30331_9_gram6_checked : box30331_9_gram6.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30331_9_gram6_run box30331_9_gram6_left_eq box30331_9_gram6_right_eq box30331_9_gram7_checked box30331_9_gram8_checked

def box30331_9_gram0 : Tree 12 := .split 8 0xa894918492a6a9b481b481b9a9b8a1b4 4 7 (-80461204317853) box30331_9_gram1 box30331_9_gram6
private theorem box30331_9_gram0_checked : box30331_9_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_9_start = true :=
  Tree.checkToFrom_split_eq box30331_9_gram0_run box30331_9_gram0_left_eq box30331_9_gram0_right_eq box30331_9_gram1_checked box30331_9_gram6_checked

def box30331_9 : CoherenceTree 12 := .box box30331_9_gram0

theorem box30331_9_checked : box30331_9.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30331_9_gram0)
    box30331_9_start_eq box30331_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
