module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19925 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19925_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19925Pattern row19925Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box19925_8_start : Option (Grid 12) := box19925_8_startRows.map Grid.ofRows
private theorem box19925_8_start_eq : (some (angleStart row19925Pattern row19925Cuts (209329421742506, 209698857649439))) = box19925_8_start := by decide +kernel

private def box19925_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_start.bind (run row19925Orientation.signs 32 0x81a5a5b372a3a1732153a05150212130321093a863a8a387a153215354712130321086b9a5b895b8a3b8b9a863a792b682b5b2659574917485b375b3b08385735471))).map Grid.toRows)
private def box19925_8_gram0_run0 : Option (Grid 12) := box19925_8_gram0_run0Rows.map Grid.ofRows
private theorem box19925_8_gram0_run0_eq : (box19925_8_start.bind (run row19925Orientation.signs 32 0x81a5a5b372a3a1732153a05150212130321093a863a8a387a153215354712130321086b9a5b895b8a3b8b9a863a792b682b5b2659574917485b375b3b08385735471)) = box19925_8_gram0_run0 := by decide +kernel

private def box19925_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram0_run0.bind (run row19925Orientation.signs 1 0x81a5))).map Grid.toRows)
private def box19925_8_gram0_run32 : Option (Grid 12) := box19925_8_gram0_run32Rows.map Grid.ofRows
private theorem box19925_8_gram0_run32_eq : (box19925_8_gram0_run0.bind (run row19925Orientation.signs 1 0x81a5)) = box19925_8_gram0_run32 := by decide +kernel

private theorem box19925_8_gram0_run : box19925_8_start.bind (run row19925Orientation.signs 33 0x81a5a5b372a3a1732153a05150212130321093a863a8a387a153215354712130321086b9a5b895b8a3b8b9a863a792b682b5b2659574917485b375b3b08385735471) = box19925_8_gram0_run32 :=
  run_from_eq row19925Orientation.signs 32 1 0x81a5a5b372a3a1732153a05150212130321093a863a8a387a153215354712130321086b9a5b895b8a3b8b9a863a792b682b5b2659574917485b375b3b08385735471 box19925_8_gram0_run0_eq (box19925_8_gram0_run32_eq)

private def box19925_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram0_run32 0 0 0 9 (17401294195797) false).map Grid.toRows)
private def box19925_8_gram0_left : Option (Grid 12) := box19925_8_gram0_leftRows.map Grid.ofRows
private theorem box19925_8_gram0_left_eq : splitChild? row19925Orientation.signs box19925_8_gram0_run32 0 0 0 9 (17401294195797) false = box19925_8_gram0_left := by decide +kernel

private def box19925_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram0_run32 0 0 0 9 (17401294195797) true).map Grid.toRows)
private def box19925_8_gram0_right : Option (Grid 12) := box19925_8_gram0_rightRows.map Grid.ofRows
private theorem box19925_8_gram0_right_eq : splitChild? row19925Orientation.signs box19925_8_gram0_run32 0 0 0 9 (17401294195797) true = box19925_8_gram0_right := by decide +kernel

private def box19925_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram0_left.bind (run row19925Orientation.signs 16 0x502121303210b253a25321533210215321303210215321303210215321303210))).map Grid.toRows)
private def box19925_8_gram1_run0 : Option (Grid 12) := box19925_8_gram1_run0Rows.map Grid.ofRows
private theorem box19925_8_gram1_run0_eq : (box19925_8_gram0_left.bind (run row19925Orientation.signs 16 0x502121303210b253a25321533210215321303210215321303210215321303210)) = box19925_8_gram1_run0 := by decide +kernel

private theorem box19925_8_gram1_run : box19925_8_gram0_left.bind (run row19925Orientation.signs 16 0x502121303210b253a25321533210215321303210215321303210215321303210) = box19925_8_gram1_run0 :=
  box19925_8_gram1_run0_eq

private def box19925_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram1_run0 0 0 5 9 (-89960462196612) false).map Grid.toRows)
private def box19925_8_gram1_left : Option (Grid 12) := box19925_8_gram1_leftRows.map Grid.ofRows
private theorem box19925_8_gram1_left_eq : splitChild? row19925Orientation.signs box19925_8_gram1_run0 0 0 5 9 (-89960462196612) false = box19925_8_gram1_left := by decide +kernel

private def box19925_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram1_run0 0 0 5 9 (-89960462196612) true).map Grid.toRows)
private def box19925_8_gram1_right : Option (Grid 12) := box19925_8_gram1_rightRows.map Grid.ofRows
private theorem box19925_8_gram1_right_eq : splitChild? row19925Orientation.signs box19925_8_gram1_run0 0 0 5 9 (-89960462196612) true = box19925_8_gram1_right := by decide +kernel

private def box19925_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram1_left.bind (run row19925Orientation.signs 1 0x5497))).map Grid.toRows)
private def box19925_8_gram2_run0 : Option (Grid 12) := box19925_8_gram2_run0Rows.map Grid.ofRows
private theorem box19925_8_gram2_run0_eq : (box19925_8_gram1_left.bind (run row19925Orientation.signs 1 0x5497)) = box19925_8_gram2_run0 := by decide +kernel

private theorem box19925_8_gram2_run : box19925_8_gram1_left.bind (run row19925Orientation.signs 1 0x5497) = box19925_8_gram2_run0 :=
  box19925_8_gram2_run0_eq

private def box19925_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram2_run0 0 0 3 6 (-57283540594577) false).map Grid.toRows)
private def box19925_8_gram2_left : Option (Grid 12) := box19925_8_gram2_leftRows.map Grid.ofRows
private theorem box19925_8_gram2_left_eq : splitChild? row19925Orientation.signs box19925_8_gram2_run0 0 0 3 6 (-57283540594577) false = box19925_8_gram2_left := by decide +kernel

private def box19925_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram2_run0 0 0 3 6 (-57283540594577) true).map Grid.toRows)
private def box19925_8_gram2_right : Option (Grid 12) := box19925_8_gram2_rightRows.map Grid.ofRows
private theorem box19925_8_gram2_right_eq : splitChild? row19925Orientation.signs box19925_8_gram2_run0 0 0 3 6 (-57283540594577) true = box19925_8_gram2_right := by decide +kernel

private def box19925_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram2_left.bind (run row19925Orientation.signs 32 0x51969576917665b376a361a36352769161806598639861989576917586a376a3605265986398957686a376a365986398957686a376a365986398957686a376a3639886a3639886b776a3639886b765b376a361a3))).map Grid.toRows)
private def box19925_8_gram3_run0 : Option (Grid 12) := box19925_8_gram3_run0Rows.map Grid.ofRows
private theorem box19925_8_gram3_run0_eq : (box19925_8_gram2_left.bind (run row19925Orientation.signs 32 0x51969576917665b376a361a36352769161806598639861989576917586a376a3605265986398957686a376a365986398957686a376a365986398957686a376a3639886a3639886b776a3639886b765b376a361a3)) = box19925_8_gram3_run0 := by decide +kernel

private def box19925_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram3_run0.bind (run row19925Orientation.signs 10 0x51969576917665b376a361a36352769161806598))).map Grid.toRows)
private def box19925_8_gram3_run32 : Option (Grid 12) := box19925_8_gram3_run32Rows.map Grid.ofRows
private theorem box19925_8_gram3_run32_eq : (box19925_8_gram3_run0.bind (run row19925Orientation.signs 10 0x51969576917665b376a361a36352769161806598)) = box19925_8_gram3_run32 := by decide +kernel

private theorem box19925_8_gram3_run : box19925_8_gram2_left.bind (run row19925Orientation.signs 42 0x51969576917665b376a361a36352769161806598639861989576917586a376a3605265986398957686a376a365986398957686a376a365986398957686a376a3639886a3639886b776a3639886b765b376a361a3) = box19925_8_gram3_run32 :=
  run_from_eq row19925Orientation.signs 32 10 0x51969576917665b376a361a36352769161806598639861989576917586a376a3605265986398957686a376a365986398957686a376a365986398957686a376a3639886a3639886b776a3639886b765b376a361a3 box19925_8_gram3_run0_eq (box19925_8_gram3_run32_eq)

def box19925_8_gram3 : Tree 12 := .close 42 0x51969576917665b376a361a36352769161806598639861989576917586a376a3605265986398957686a376a365986398957686a376a365986398957686a376a3639886a3639886b776a3639886b765b376a361a3
private theorem box19925_8_gram3_checked : box19925_8_gram3.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box19925_8_gram3_run (by decide +kernel)

private def box19925_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram2_right.bind (run row19925Orientation.signs 10 0x4321213042a632a643a5647576a3a563a2636532))).map Grid.toRows)
private def box19925_8_gram4_run0 : Option (Grid 12) := box19925_8_gram4_run0Rows.map Grid.ofRows
private theorem box19925_8_gram4_run0_eq : (box19925_8_gram2_right.bind (run row19925Orientation.signs 10 0x4321213042a632a643a5647576a3a563a2636532)) = box19925_8_gram4_run0 := by decide +kernel

private theorem box19925_8_gram4_run : box19925_8_gram2_right.bind (run row19925Orientation.signs 10 0x4321213042a632a643a5647576a3a563a2636532) = box19925_8_gram4_run0 :=
  box19925_8_gram4_run0_eq

def box19925_8_gram4 : Tree 12 := .close 10 0x4321213042a632a643a5647576a3a563a2636532
private theorem box19925_8_gram4_checked : box19925_8_gram4.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box19925_8_gram4_run (by decide +kernel)

def box19925_8_gram2 : Tree 12 := .split 1 0x5497 3 6 (-57283540594577) box19925_8_gram3 box19925_8_gram4
private theorem box19925_8_gram2_checked : box19925_8_gram2.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box19925_8_gram2_run box19925_8_gram2_left_eq box19925_8_gram2_right_eq box19925_8_gram3_checked box19925_8_gram4_checked

private def box19925_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram1_right.bind (run row19925Orientation.signs 14 0xb092b96292b0b290b9a8b0a892a6a094a98393b29052b9a892a6a975))).map Grid.toRows)
private def box19925_8_gram5_run0 : Option (Grid 12) := box19925_8_gram5_run0Rows.map Grid.ofRows
private theorem box19925_8_gram5_run0_eq : (box19925_8_gram1_right.bind (run row19925Orientation.signs 14 0xb092b96292b0b290b9a8b0a892a6a094a98393b29052b9a892a6a975)) = box19925_8_gram5_run0 := by decide +kernel

private theorem box19925_8_gram5_run : box19925_8_gram1_right.bind (run row19925Orientation.signs 14 0xb092b96292b0b290b9a8b0a892a6a094a98393b29052b9a892a6a975) = box19925_8_gram5_run0 :=
  box19925_8_gram5_run0_eq

def box19925_8_gram5 : Tree 12 := .close 14 0xb092b96292b0b290b9a8b0a892a6a094a98393b29052b9a892a6a975
private theorem box19925_8_gram5_checked : box19925_8_gram5.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box19925_8_gram5_run (by decide +kernel)

def box19925_8_gram1 : Tree 12 := .split 16 0x502121303210b253a25321533210215321303210215321303210215321303210 5 9 (-89960462196612) box19925_8_gram2 box19925_8_gram5
private theorem box19925_8_gram1_checked : box19925_8_gram1.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19925_8_gram1_run box19925_8_gram1_left_eq box19925_8_gram1_right_eq box19925_8_gram2_checked box19925_8_gram5_checked

private def box19925_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram0_right.bind (run row19925Orientation.signs 26 0x321072b382a3b253a253215363b221303210215321303210b2532153213032102153213032102153502121303210215321303210))).map Grid.toRows)
private def box19925_8_gram6_run0 : Option (Grid 12) := box19925_8_gram6_run0Rows.map Grid.ofRows
private theorem box19925_8_gram6_run0_eq : (box19925_8_gram0_right.bind (run row19925Orientation.signs 26 0x321072b382a3b253a253215363b221303210215321303210b2532153213032102153213032102153502121303210215321303210)) = box19925_8_gram6_run0 := by decide +kernel

private theorem box19925_8_gram6_run : box19925_8_gram0_right.bind (run row19925Orientation.signs 26 0x321072b382a3b253a253215363b221303210215321303210b2532153213032102153213032102153502121303210215321303210) = box19925_8_gram6_run0 :=
  box19925_8_gram6_run0_eq

private def box19925_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram6_run0 0 0 5 9 (-86023137825651) false).map Grid.toRows)
private def box19925_8_gram6_left : Option (Grid 12) := box19925_8_gram6_leftRows.map Grid.ofRows
private theorem box19925_8_gram6_left_eq : splitChild? row19925Orientation.signs box19925_8_gram6_run0 0 0 5 9 (-86023137825651) false = box19925_8_gram6_left := by decide +kernel

private def box19925_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram6_run0 0 0 5 9 (-86023137825651) true).map Grid.toRows)
private def box19925_8_gram6_right : Option (Grid 12) := box19925_8_gram6_rightRows.map Grid.ofRows
private theorem box19925_8_gram6_right_eq : splitChild? row19925Orientation.signs box19925_8_gram6_run0 0 0 5 9 (-86023137825651) true = box19925_8_gram6_right := by decide +kernel

private def box19925_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram6_left.bind (run row19925Orientation.signs 5 0xb4a8849084a590319175))).map Grid.toRows)
private def box19925_8_gram7_run0 : Option (Grid 12) := box19925_8_gram7_run0Rows.map Grid.ofRows
private theorem box19925_8_gram7_run0_eq : (box19925_8_gram6_left.bind (run row19925Orientation.signs 5 0xb4a8849084a590319175)) = box19925_8_gram7_run0 := by decide +kernel

private theorem box19925_8_gram7_run : box19925_8_gram6_left.bind (run row19925Orientation.signs 5 0xb4a8849084a590319175) = box19925_8_gram7_run0 :=
  box19925_8_gram7_run0_eq

private def box19925_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram7_run0 0 0 3 6 (-57283540594577) false).map Grid.toRows)
private def box19925_8_gram7_left : Option (Grid 12) := box19925_8_gram7_leftRows.map Grid.ofRows
private theorem box19925_8_gram7_left_eq : splitChild? row19925Orientation.signs box19925_8_gram7_run0 0 0 3 6 (-57283540594577) false = box19925_8_gram7_left := by decide +kernel

private def box19925_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_8_gram7_run0 0 0 3 6 (-57283540594577) true).map Grid.toRows)
private def box19925_8_gram7_right : Option (Grid 12) := box19925_8_gram7_rightRows.map Grid.ofRows
private theorem box19925_8_gram7_right_eq : splitChild? row19925Orientation.signs box19925_8_gram7_run0 0 0 3 6 (-57283540594577) true = box19925_8_gram7_right := by decide +kernel

private def box19925_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram7_left.bind (run row19925Orientation.signs 32 0x7296927676957295928576a3958282406598639893a692a642a6a2969576928586a376a3a98342314031849095408240931043ba659863989576b476917586a376a3904142314031954043ba639886b742a69576b47676a36480639886b765b376a36032))).map Grid.toRows)
private def box19925_8_gram8_run0 : Option (Grid 12) := box19925_8_gram8_run0Rows.map Grid.ofRows
private theorem box19925_8_gram8_run0_eq : (box19925_8_gram7_left.bind (run row19925Orientation.signs 32 0x7296927676957295928576a3958282406598639893a692a642a6a2969576928586a376a3a98342314031849095408240931043ba659863989576b476917586a376a3904142314031954043ba639886b742a69576b47676a36480639886b765b376a36032)) = box19925_8_gram8_run0 := by decide +kernel

private def box19925_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram8_run0.bind (run row19925Orientation.signs 18 0x7296927676957295928576a3958282406598639893a692a642a6a2969576928586a376a3))).map Grid.toRows)
private def box19925_8_gram8_run32 : Option (Grid 12) := box19925_8_gram8_run32Rows.map Grid.ofRows
private theorem box19925_8_gram8_run32_eq : (box19925_8_gram8_run0.bind (run row19925Orientation.signs 18 0x7296927676957295928576a3958282406598639893a692a642a6a2969576928586a376a3)) = box19925_8_gram8_run32 := by decide +kernel

private theorem box19925_8_gram8_run : box19925_8_gram7_left.bind (run row19925Orientation.signs 50 0x7296927676957295928576a3958282406598639893a692a642a6a2969576928586a376a3a98342314031849095408240931043ba659863989576b476917586a376a3904142314031954043ba639886b742a69576b47676a36480639886b765b376a36032) = box19925_8_gram8_run32 :=
  run_from_eq row19925Orientation.signs 32 18 0x7296927676957295928576a3958282406598639893a692a642a6a2969576928586a376a3a98342314031849095408240931043ba659863989576b476917586a376a3904142314031954043ba639886b742a69576b47676a36480639886b765b376a36032 box19925_8_gram8_run0_eq (box19925_8_gram8_run32_eq)

def box19925_8_gram8 : Tree 12 := .close 50 0x7296927676957295928576a3958282406598639893a692a642a6a2969576928586a376a3a98342314031849095408240931043ba659863989576b476917586a376a3904142314031954043ba639886b742a69576b47676a36480639886b765b376a36032
private theorem box19925_8_gram8_checked : box19925_8_gram8.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box19925_8_gram8_run (by decide +kernel)

private def box19925_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram7_right.bind (run row19925Orientation.signs 10 0x4321213042a632a643a5647576a3a563a2636532))).map Grid.toRows)
private def box19925_8_gram9_run0 : Option (Grid 12) := box19925_8_gram9_run0Rows.map Grid.ofRows
private theorem box19925_8_gram9_run0_eq : (box19925_8_gram7_right.bind (run row19925Orientation.signs 10 0x4321213042a632a643a5647576a3a563a2636532)) = box19925_8_gram9_run0 := by decide +kernel

private theorem box19925_8_gram9_run : box19925_8_gram7_right.bind (run row19925Orientation.signs 10 0x4321213042a632a643a5647576a3a563a2636532) = box19925_8_gram9_run0 :=
  box19925_8_gram9_run0_eq

def box19925_8_gram9 : Tree 12 := .close 10 0x4321213042a632a643a5647576a3a563a2636532
private theorem box19925_8_gram9_checked : box19925_8_gram9.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box19925_8_gram9_run (by decide +kernel)

def box19925_8_gram7 : Tree 12 := .split 5 0xb4a8849084a590319175 3 6 (-57283540594577) box19925_8_gram8 box19925_8_gram9
private theorem box19925_8_gram7_checked : box19925_8_gram7.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box19925_8_gram7_run box19925_8_gram7_left_eq box19925_8_gram7_right_eq box19925_8_gram8_checked box19925_8_gram9_checked

private def box19925_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_8_gram6_right.bind (run row19925Orientation.signs 26 0x9271724142312130321032b9219792a642a6a29691a492b3b983a98393b264a9b9a892a643a592b3b983a98393b2b9a892a6a975))).map Grid.toRows)
private def box19925_8_gram10_run0 : Option (Grid 12) := box19925_8_gram10_run0Rows.map Grid.ofRows
private theorem box19925_8_gram10_run0_eq : (box19925_8_gram6_right.bind (run row19925Orientation.signs 26 0x9271724142312130321032b9219792a642a6a29691a492b3b983a98393b264a9b9a892a643a592b3b983a98393b2b9a892a6a975)) = box19925_8_gram10_run0 := by decide +kernel

private theorem box19925_8_gram10_run : box19925_8_gram6_right.bind (run row19925Orientation.signs 26 0x9271724142312130321032b9219792a642a6a29691a492b3b983a98393b264a9b9a892a643a592b3b983a98393b2b9a892a6a975) = box19925_8_gram10_run0 :=
  box19925_8_gram10_run0_eq

def box19925_8_gram10 : Tree 12 := .close 26 0x9271724142312130321032b9219792a642a6a29691a492b3b983a98393b264a9b9a892a643a592b3b983a98393b2b9a892a6a975
private theorem box19925_8_gram10_checked : box19925_8_gram10.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box19925_8_gram10_run (by decide +kernel)

def box19925_8_gram6 : Tree 12 := .split 26 0x321072b382a3b253a253215363b221303210215321303210b2532153213032102153213032102153502121303210215321303210 5 9 (-86023137825651) box19925_8_gram7 box19925_8_gram10
private theorem box19925_8_gram6_checked : box19925_8_gram6.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box19925_8_gram6_run box19925_8_gram6_left_eq box19925_8_gram6_right_eq box19925_8_gram7_checked box19925_8_gram10_checked

def box19925_8_gram0 : Tree 12 := .split 33 0x81a5a5b372a3a1732153a05150212130321093a863a8a387a153215354712130321086b9a5b895b8a3b8b9a863a792b682b5b2659574917485b375b3b08385735471 0 9 (17401294195797) box19925_8_gram1 box19925_8_gram6
private theorem box19925_8_gram0_checked : box19925_8_gram0.checkToFrom row19925Orientation.signs (fun _ => false) box19925_8_start = true :=
  Tree.checkToFrom_split_eq box19925_8_gram0_run box19925_8_gram0_left_eq box19925_8_gram0_right_eq box19925_8_gram1_checked box19925_8_gram6_checked

def box19925_8 : CoherenceTree 12 := .box box19925_8_gram0

theorem box19925_8_checked : box19925_8.withAngles row19925Pattern row19925Orientation.signs row19925Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19925Pattern) (s := row19925Orientation.signs) (cuts := row19925Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box19925_8_gram0)
    box19925_8_start_eq box19925_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
