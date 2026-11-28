module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

/-! # Gram checks for row 11663 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram28_right.bind (run row11663Orientation.signs 2 0xa3b763b7))).map Grid.toRows)
private def box11663_10_gram126_run0 : Option (Grid 12) := box11663_10_gram126_run0Rows.map Grid.ofRows
private theorem box11663_10_gram126_run0_eq : (box11663_10_gram28_right.bind (run row11663Orientation.signs 2 0xa3b763b7)) = box11663_10_gram126_run0 := by decide +kernel

private theorem box11663_10_gram126_run : box11663_10_gram28_right.bind (run row11663Orientation.signs 2 0xa3b763b7) = box11663_10_gram126_run0 :=
  box11663_10_gram126_run0_eq

private def box11663_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram126_run0 0 0 0 11 (136429311912781) false).map Grid.toRows)
private def box11663_10_gram126_left : Option (Grid 12) := box11663_10_gram126_leftRows.map Grid.ofRows
private theorem box11663_10_gram126_left_eq : splitChild? row11663Orientation.signs box11663_10_gram126_run0 0 0 0 11 (136429311912781) false = box11663_10_gram126_left := by decide +kernel

private def box11663_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram126_run0 0 0 0 11 (136429311912781) true).map Grid.toRows)
private def box11663_10_gram126_right : Option (Grid 12) := box11663_10_gram126_rightRows.map Grid.ofRows
private theorem box11663_10_gram126_right_eq : splitChild? row11663Orientation.signs box11663_10_gram126_run0 0 0 0 11 (136429311912781) true = box11663_10_gram126_right := by decide +kernel

private theorem box11663_10_gram127_run : box11663_10_gram126_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram126_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram126_left

private def box11663_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram126_left 0 0 3 11 (156095772865351) false).map Grid.toRows)
private def box11663_10_gram127_left : Option (Grid 12) := box11663_10_gram127_leftRows.map Grid.ofRows
private theorem box11663_10_gram127_left_eq : splitChild? row11663Orientation.signs box11663_10_gram126_left 0 0 3 11 (156095772865351) false = box11663_10_gram127_left := by decide +kernel

private def box11663_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram126_left 0 0 3 11 (156095772865351) true).map Grid.toRows)
private def box11663_10_gram127_right : Option (Grid 12) := box11663_10_gram127_rightRows.map Grid.ofRows
private theorem box11663_10_gram127_right_eq : splitChild? row11663Orientation.signs box11663_10_gram126_left 0 0 3 11 (156095772865351) true = box11663_10_gram127_right := by decide +kernel

private def box11663_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram127_left.bind (run row11663Orientation.signs 6 0x609890b6908396b893b6b863))).map Grid.toRows)
private def box11663_10_gram128_run0 : Option (Grid 12) := box11663_10_gram128_run0Rows.map Grid.ofRows
private theorem box11663_10_gram128_run0_eq : (box11663_10_gram127_left.bind (run row11663Orientation.signs 6 0x609890b6908396b893b6b863)) = box11663_10_gram128_run0 := by decide +kernel

private theorem box11663_10_gram128_run : box11663_10_gram127_left.bind (run row11663Orientation.signs 6 0x609890b6908396b893b6b863) = box11663_10_gram128_run0 :=
  box11663_10_gram128_run0_eq

private def box11663_10_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram128_run0 0 0 8 11 (-61350302048834) false).map Grid.toRows)
private def box11663_10_gram128_left : Option (Grid 12) := box11663_10_gram128_leftRows.map Grid.ofRows
private theorem box11663_10_gram128_left_eq : splitChild? row11663Orientation.signs box11663_10_gram128_run0 0 0 8 11 (-61350302048834) false = box11663_10_gram128_left := by decide +kernel

private def box11663_10_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram128_run0 0 0 8 11 (-61350302048834) true).map Grid.toRows)
private def box11663_10_gram128_right : Option (Grid 12) := box11663_10_gram128_rightRows.map Grid.ofRows
private theorem box11663_10_gram128_right_eq : splitChild? row11663Orientation.signs box11663_10_gram128_run0 0 0 8 11 (-61350302048834) true = box11663_10_gram128_right := by decide +kernel

private def box11663_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram128_left.bind (run row11663Orientation.signs 32 0xb2639386b37676b3b37676b3b37676b3b37676b3b37676b3b37676b3916332606198609890b6b37676b381b361b3a073807360323260b130913096b890b8609890b6b37687b376b370b3b083))).map Grid.toRows)
private def box11663_10_gram129_run0 : Option (Grid 12) := box11663_10_gram129_run0Rows.map Grid.ofRows
private theorem box11663_10_gram129_run0_eq : (box11663_10_gram128_left.bind (run row11663Orientation.signs 32 0xb2639386b37676b3b37676b3b37676b3b37676b3b37676b3b37676b3916332606198609890b6b37676b381b361b3a073807360323260b130913096b890b8609890b6b37687b376b370b3b083)) = box11663_10_gram129_run0 := by decide +kernel

private def box11663_10_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram129_run0.bind (run row11663Orientation.signs 6 0xb2639386b37676b3b37676b3))).map Grid.toRows)
private def box11663_10_gram129_run32 : Option (Grid 12) := box11663_10_gram129_run32Rows.map Grid.ofRows
private theorem box11663_10_gram129_run32_eq : (box11663_10_gram129_run0.bind (run row11663Orientation.signs 6 0xb2639386b37676b3b37676b3)) = box11663_10_gram129_run32 := by decide +kernel

private theorem box11663_10_gram129_run : box11663_10_gram128_left.bind (run row11663Orientation.signs 38 0xb2639386b37676b3b37676b3b37676b3b37676b3b37676b3b37676b3916332606198609890b6b37676b381b361b3a073807360323260b130913096b890b8609890b6b37687b376b370b3b083) = box11663_10_gram129_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0xb2639386b37676b3b37676b3b37676b3b37676b3b37676b3b37676b3916332606198609890b6b37676b381b361b3a073807360323260b130913096b890b8609890b6b37687b376b370b3b083 box11663_10_gram129_run0_eq (box11663_10_gram129_run32_eq)

private def box11663_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram129_run32 0 0 8 11 (-79804638125552) false).map Grid.toRows)
private def box11663_10_gram129_left : Option (Grid 12) := box11663_10_gram129_leftRows.map Grid.ofRows
private theorem box11663_10_gram129_left_eq : splitChild? row11663Orientation.signs box11663_10_gram129_run32 0 0 8 11 (-79804638125552) false = box11663_10_gram129_left := by decide +kernel

private def box11663_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram129_run32 0 0 8 11 (-79804638125552) true).map Grid.toRows)
private def box11663_10_gram129_right : Option (Grid 12) := box11663_10_gram129_rightRows.map Grid.ofRows
private theorem box11663_10_gram129_right_eq : splitChild? row11663Orientation.signs box11663_10_gram129_run32 0 0 8 11 (-79804638125552) true = box11663_10_gram129_right := by decide +kernel

private def box11663_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram129_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_10_gram130_run0 : Option (Grid 12) := box11663_10_gram130_run0Rows.map Grid.ofRows
private theorem box11663_10_gram130_run0_eq : (box11663_10_gram129_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_10_gram130_run0 := by decide +kernel

private theorem box11663_10_gram130_run : box11663_10_gram129_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_10_gram130_run0 :=
  box11663_10_gram130_run0_eq

def box11663_10_gram130 : Tree 12 := .close 1 0xb083
private theorem box11663_10_gram130_checked : box11663_10_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram129_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram130_run (by decide +kernel)

private def box11663_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram129_right.bind (run row11663Orientation.signs 32 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b37687b376b381b3a0b370b3649390837083ba738073436182b032b06170b13064b996b8a3b893b890b86198b286b37687b376b381b370b36032439182b032b0b130))).map Grid.toRows)
private def box11663_10_gram131_run0 : Option (Grid 12) := box11663_10_gram131_run0Rows.map Grid.ofRows
private theorem box11663_10_gram131_run0_eq : (box11663_10_gram129_right.bind (run row11663Orientation.signs 32 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b37687b376b381b3a0b370b3649390837083ba738073436182b032b06170b13064b996b8a3b893b890b86198b286b37687b376b381b370b36032439182b032b0b130)) = box11663_10_gram131_run0 := by decide +kernel

private def box11663_10_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram131_run0.bind (run row11663Orientation.signs 32 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b376))).map Grid.toRows)
private def box11663_10_gram131_run32 : Option (Grid 12) := box11663_10_gram131_run32Rows.map Grid.ofRows
private theorem box11663_10_gram131_run32_eq : (box11663_10_gram131_run0.bind (run row11663Orientation.signs 32 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b376)) = box11663_10_gram131_run32 := by decide +kernel

private def box11663_10_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram131_run32.bind (run row11663Orientation.signs 23 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a07190414031))).map Grid.toRows)
private def box11663_10_gram131_run64 : Option (Grid 12) := box11663_10_gram131_run64Rows.map Grid.ofRows
private theorem box11663_10_gram131_run64_eq : (box11663_10_gram131_run32.bind (run row11663Orientation.signs 23 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a07190414031)) = box11663_10_gram131_run64 := by decide +kernel

private theorem box11663_10_gram131_run : box11663_10_gram129_right.bind (run row11663Orientation.signs 87 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b37687b376b381b3a0b370b3649390837083ba738073436182b032b06170b13064b996b8a3b893b890b86198b286b37687b376b381b370b36032439182b032b0b130) = box11663_10_gram131_run64 :=
  run_from_eq row11663Orientation.signs 32 55 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b37687b376b381b3a0b370b3649390837083ba738073436182b032b06170b13064b996b8a3b893b890b86198b286b37687b376b381b370b36032439182b032b0b130 box11663_10_gram131_run0_eq (run_from_eq row11663Orientation.signs 32 23 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b376 box11663_10_gram131_run32_eq (box11663_10_gram131_run64_eq))

def box11663_10_gram131 : Tree 12 := .close 87 0x42a5a254426332b0a490a290b260431064b9609892b690b6b286b376a49576b3b4634063a0926032a0719041403182b032b0a290b43043104210609892b690b6b286b37676b370b36493a183908380737163406360324361403182b032b0617021306198609893b69386b286b37687b376b381b3a0b370b3649390837083ba738073436182b032b06170b13064b996b8a3b893b890b86198b286b37687b376b381b370b36032439182b032b0b130
private theorem box11663_10_gram131_checked : box11663_10_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram129_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram131_run (by decide +kernel)

def box11663_10_gram129 : Tree 12 := .split 38 0xb2639386b37676b3b37676b3b37676b3b37676b3b37676b3b37676b3916332606198609890b6b37676b381b361b3a073807360323260b130913096b890b8609890b6b37687b376b370b3b083 8 11 (-79804638125552) box11663_10_gram130 box11663_10_gram131
private theorem box11663_10_gram129_checked : box11663_10_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram128_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram129_run box11663_10_gram129_left_eq box11663_10_gram129_right_eq box11663_10_gram130_checked box11663_10_gram131_checked

private def box11663_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram128_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_10_gram132_run0 : Option (Grid 12) := box11663_10_gram132_run0Rows.map Grid.ofRows
private theorem box11663_10_gram132_run0_eq : (box11663_10_gram128_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_10_gram132_run0 := by decide +kernel

private theorem box11663_10_gram132_run : box11663_10_gram128_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_10_gram132_run0 :=
  box11663_10_gram132_run0_eq

def box11663_10_gram132 : Tree 12 := .close 1 0xb986
private theorem box11663_10_gram132_checked : box11663_10_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram128_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram132_run (by decide +kernel)

def box11663_10_gram128 : Tree 12 := .split 6 0x609890b6908396b893b6b863 8 11 (-61350302048834) box11663_10_gram129 box11663_10_gram132
private theorem box11663_10_gram128_checked : box11663_10_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram127_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram128_run box11663_10_gram128_left_eq box11663_10_gram128_right_eq box11663_10_gram129_checked box11663_10_gram132_checked

private def box11663_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram127_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_10_gram133_run0 : Option (Grid 12) := box11663_10_gram133_run0Rows.map Grid.ofRows
private theorem box11663_10_gram133_run0_eq : (box11663_10_gram127_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_10_gram133_run0 := by decide +kernel

private theorem box11663_10_gram133_run : box11663_10_gram127_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_10_gram133_run0 :=
  box11663_10_gram133_run0_eq

def box11663_10_gram133 : Tree 12 := .close 1 0xb083
private theorem box11663_10_gram133_checked : box11663_10_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram127_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram133_run (by decide +kernel)

def box11663_10_gram127 : Tree 12 := .split 0 0x0 3 11 (156095772865351) box11663_10_gram128 box11663_10_gram133
private theorem box11663_10_gram127_checked : box11663_10_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram127_run box11663_10_gram127_left_eq box11663_10_gram127_right_eq box11663_10_gram128_checked box11663_10_gram133_checked

private theorem box11663_10_gram134_run : box11663_10_gram126_right.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram126_right :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram126_right

private def box11663_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram126_right 0 0 3 11 (161990188302143) false).map Grid.toRows)
private def box11663_10_gram134_left : Option (Grid 12) := box11663_10_gram134_leftRows.map Grid.ofRows
private theorem box11663_10_gram134_left_eq : splitChild? row11663Orientation.signs box11663_10_gram126_right 0 0 3 11 (161990188302143) false = box11663_10_gram134_left := by decide +kernel

private def box11663_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram126_right 0 0 3 11 (161990188302143) true).map Grid.toRows)
private def box11663_10_gram134_right : Option (Grid 12) := box11663_10_gram134_rightRows.map Grid.ofRows
private theorem box11663_10_gram134_right_eq : splitChild? row11663Orientation.signs box11663_10_gram126_right 0 0 3 11 (161990188302143) true = box11663_10_gram134_right := by decide +kernel

private theorem box11663_10_gram135_run : box11663_10_gram134_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram134_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram134_left

private def box11663_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram134_left 0 0 8 11 (-62607967039008) false).map Grid.toRows)
private def box11663_10_gram135_left : Option (Grid 12) := box11663_10_gram135_leftRows.map Grid.ofRows
private theorem box11663_10_gram135_left_eq : splitChild? row11663Orientation.signs box11663_10_gram134_left 0 0 8 11 (-62607967039008) false = box11663_10_gram135_left := by decide +kernel

private def box11663_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram134_left 0 0 8 11 (-62607967039008) true).map Grid.toRows)
private def box11663_10_gram135_right : Option (Grid 12) := box11663_10_gram135_rightRows.map Grid.ofRows
private theorem box11663_10_gram135_right_eq : splitChild? row11663Orientation.signs box11663_10_gram134_left 0 0 8 11 (-62607967039008) true = box11663_10_gram135_right := by decide +kernel

private theorem box11663_10_gram136_run : box11663_10_gram135_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram135_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram135_left

private def box11663_10_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram135_left 0 0 0 11 (172140495013777) false).map Grid.toRows)
private def box11663_10_gram136_left : Option (Grid 12) := box11663_10_gram136_leftRows.map Grid.ofRows
private theorem box11663_10_gram136_left_eq : splitChild? row11663Orientation.signs box11663_10_gram135_left 0 0 0 11 (172140495013777) false = box11663_10_gram136_left := by decide +kernel

private def box11663_10_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram135_left 0 0 0 11 (172140495013777) true).map Grid.toRows)
private def box11663_10_gram136_right : Option (Grid 12) := box11663_10_gram136_rightRows.map Grid.ofRows
private theorem box11663_10_gram136_right_eq : splitChild? row11663Orientation.signs box11663_10_gram135_left 0 0 0 11 (172140495013777) true = box11663_10_gram136_right := by decide +kernel

private theorem box11663_10_gram137_run : box11663_10_gram136_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram136_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram136_left

private def box11663_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram136_left 0 0 3 11 (139059443395827) false).map Grid.toRows)
private def box11663_10_gram137_left : Option (Grid 12) := box11663_10_gram137_leftRows.map Grid.ofRows
private theorem box11663_10_gram137_left_eq : splitChild? row11663Orientation.signs box11663_10_gram136_left 0 0 3 11 (139059443395827) false = box11663_10_gram137_left := by decide +kernel

private def box11663_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram136_left 0 0 3 11 (139059443395827) true).map Grid.toRows)
private def box11663_10_gram137_right : Option (Grid 12) := box11663_10_gram137_rightRows.map Grid.ofRows
private theorem box11663_10_gram137_right_eq : splitChild? row11663Orientation.signs box11663_10_gram136_left 0 0 3 11 (139059443395827) true = box11663_10_gram137_right := by decide +kernel

private def box11663_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram137_left.bind (run row11663Orientation.signs 32 0x96b8a3b8b37676b3b863b263913232b0213093b692b69386b37676b3b26332b096b8b37676b3b26332b0b37676b3b26332b0b37676b3b37676b3b863b26332b0b37676b3b37676b3b26332b074a9b37676b3b37676b3b263b37676b332b0))).map Grid.toRows)
private def box11663_10_gram138_run0 : Option (Grid 12) := box11663_10_gram138_run0Rows.map Grid.ofRows
private theorem box11663_10_gram138_run0_eq : (box11663_10_gram137_left.bind (run row11663Orientation.signs 32 0x96b8a3b8b37676b3b863b263913232b0213093b692b69386b37676b3b26332b096b8b37676b3b26332b0b37676b3b26332b0b37676b3b37676b3b863b26332b0b37676b3b37676b3b26332b074a9b37676b3b37676b3b263b37676b332b0)) = box11663_10_gram138_run0 := by decide +kernel

private def box11663_10_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram138_run0.bind (run row11663Orientation.signs 15 0x96b8a3b8b37676b3b863b263913232b0213093b692b69386b37676b3b263))).map Grid.toRows)
private def box11663_10_gram138_run32 : Option (Grid 12) := box11663_10_gram138_run32Rows.map Grid.ofRows
private theorem box11663_10_gram138_run32_eq : (box11663_10_gram138_run0.bind (run row11663Orientation.signs 15 0x96b8a3b8b37676b3b863b263913232b0213093b692b69386b37676b3b263)) = box11663_10_gram138_run32 := by decide +kernel

private theorem box11663_10_gram138_run : box11663_10_gram137_left.bind (run row11663Orientation.signs 47 0x96b8a3b8b37676b3b863b263913232b0213093b692b69386b37676b3b26332b096b8b37676b3b26332b0b37676b3b26332b0b37676b3b37676b3b863b26332b0b37676b3b37676b3b26332b074a9b37676b3b37676b3b263b37676b332b0) = box11663_10_gram138_run32 :=
  run_from_eq row11663Orientation.signs 32 15 0x96b8a3b8b37676b3b863b263913232b0213093b692b69386b37676b3b26332b096b8b37676b3b26332b0b37676b3b26332b0b37676b3b37676b3b863b26332b0b37676b3b37676b3b26332b074a9b37676b3b37676b3b263b37676b332b0 box11663_10_gram138_run0_eq (box11663_10_gram138_run32_eq)

private def box11663_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram138_run32 0 0 0 11 (154284903463279) false).map Grid.toRows)
private def box11663_10_gram138_left : Option (Grid 12) := box11663_10_gram138_leftRows.map Grid.ofRows
private theorem box11663_10_gram138_left_eq : splitChild? row11663Orientation.signs box11663_10_gram138_run32 0 0 0 11 (154284903463279) false = box11663_10_gram138_left := by decide +kernel

private def box11663_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram138_run32 0 0 0 11 (154284903463279) true).map Grid.toRows)
private def box11663_10_gram138_right : Option (Grid 12) := box11663_10_gram138_rightRows.map Grid.ofRows
private theorem box11663_10_gram138_right_eq : splitChild? row11663Orientation.signs box11663_10_gram138_run32 0 0 0 11 (154284903463279) true = box11663_10_gram138_right := by decide +kernel

private def box11663_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram138_left.bind (run row11663Orientation.signs 32 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b26340634361403143216430213042106493216364326132603240314321402132b0213064b942a54293a273b26372632163439132b0619892b681b3b263913232b0b130))).map Grid.toRows)
private def box11663_10_gram139_run0 : Option (Grid 12) := box11663_10_gram139_run0Rows.map Grid.ofRows
private theorem box11663_10_gram139_run0_eq : (box11663_10_gram138_left.bind (run row11663Orientation.signs 32 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b26340634361403143216430213042106493216364326132603240314321402132b0213064b942a54293a273b26372632163439132b0619892b681b3b263913232b0b130)) = box11663_10_gram139_run0 := by decide +kernel

private def box11663_10_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram139_run0.bind (run row11663Orientation.signs 32 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b2634063))).map Grid.toRows)
private def box11663_10_gram139_run32 : Option (Grid 12) := box11663_10_gram139_run32Rows.map Grid.ofRows
private theorem box11663_10_gram139_run32_eq : (box11663_10_gram139_run0.bind (run row11663Orientation.signs 32 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b2634063)) = box11663_10_gram139_run32 := by decide +kernel

private def box11663_10_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram139_run32.bind (run row11663Orientation.signs 1 0x6432))).map Grid.toRows)
private def box11663_10_gram139_run64 : Option (Grid 12) := box11663_10_gram139_run64Rows.map Grid.ofRows
private theorem box11663_10_gram139_run64_eq : (box11663_10_gram139_run32.bind (run row11663Orientation.signs 1 0x6432)) = box11663_10_gram139_run64 := by decide +kernel

private theorem box11663_10_gram139_run : box11663_10_gram138_left.bind (run row11663Orientation.signs 65 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b26340634361403143216430213042106493216364326132603240314321402132b0213064b942a54293a273b26372632163439132b0619892b681b3b263913232b0b130) = box11663_10_gram139_run64 :=
  run_from_eq row11663Orientation.signs 32 33 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b26340634361403143216430213042106493216364326132603240314321402132b0213064b942a54293a273b26372632163439132b0619892b681b3b263913232b0b130 box11663_10_gram139_run0_eq (run_from_eq row11663Orientation.signs 32 1 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b2634063 box11663_10_gram139_run32_eq (box11663_10_gram139_run64_eq))

def box11663_10_gram139 : Tree 12 := .close 65 0x643232b0431064b942a5a254a483b463b26342634063a452a27140312140b4304310421084b96493b4637263426371634063403132b0b43043106493a183b26340634361403143216430213042106493216364326132603240314321402132b0213064b942a54293a273b26372632163439132b0619892b681b3b263913232b0b130
private theorem box11663_10_gram139_checked : box11663_10_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram139_run (by decide +kernel)

private def box11663_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram138_right.bind (run row11663Orientation.signs 32 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432913281326132603240314321402132b0b230213064b921b8619893b692b682b672b69386b37642a576b381b34293a273b263926382637263439132b0b230b130))).map Grid.toRows)
private def box11663_10_gram140_run0 : Option (Grid 12) := box11663_10_gram140_run0Rows.map Grid.ofRows
private theorem box11663_10_gram140_run0_eq : (box11663_10_gram138_right.bind (run row11663Orientation.signs 32 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432913281326132603240314321402132b0b230213064b921b8619893b692b682b672b69386b37642a576b381b34293a273b263926382637263439132b0b230b130)) = box11663_10_gram140_run0 := by decide +kernel

private def box11663_10_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram140_run0.bind (run row11663Orientation.signs 32 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432))).map Grid.toRows)
private def box11663_10_gram140_run32 : Option (Grid 12) := box11663_10_gram140_run32Rows.map Grid.ofRows
private theorem box11663_10_gram140_run32_eq : (box11663_10_gram140_run0.bind (run row11663Orientation.signs 32 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432)) = box11663_10_gram140_run32 := by decide +kernel

private def box11663_10_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram140_run32.bind (run row11663Orientation.signs 32 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba7143615341))).map Grid.toRows)
private def box11663_10_gram140_run64 : Option (Grid 12) := box11663_10_gram140_run64Rows.map Grid.ofRows
private theorem box11663_10_gram140_run64_eq : (box11663_10_gram140_run32.bind (run row11663Orientation.signs 32 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba7143615341)) = box11663_10_gram140_run64 := by decide +kernel

private def box11663_10_gram140_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram140_run64.bind (run row11663Orientation.signs 24 0x8351853185a0531053a751a780b6a1b571a5a095a0657564516450646493746371639063645395436543604385625062))).map Grid.toRows)
private def box11663_10_gram140_run96 : Option (Grid 12) := box11663_10_gram140_run96Rows.map Grid.ofRows
private theorem box11663_10_gram140_run96_eq : (box11663_10_gram140_run64.bind (run row11663Orientation.signs 24 0x8351853185a0531053a751a780b6a1b571a5a095a0657564516450646493746371639063645395436543604385625062)) = box11663_10_gram140_run96 := by decide +kernel

private theorem box11663_10_gram140_run : box11663_10_gram138_right.bind (run row11663Orientation.signs 120 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432913281326132603240314321402132b0b230213064b921b8619893b692b682b672b69386b37642a576b381b34293a273b263926382637263439132b0b230b130) = box11663_10_gram140_run96 :=
  run_from_eq row11663Orientation.signs 32 88 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432913281326132603240314321402132b0b230213064b921b8619893b692b682b672b69386b37642a576b381b34293a273b263926382637263439132b0b230b130 box11663_10_gram140_run0_eq (run_from_eq row11663Orientation.signs 32 56 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432 box11663_10_gram140_run32_eq (run_from_eq row11663Orientation.signs 32 24 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba7143615341 box11663_10_gram140_run64_eq (box11663_10_gram140_run96_eq)))

def box11663_10_gram140 : Tree 12 := .close 120 0x8351853185a0531053a751a780b6a1b571a5a095a06575645164506464937463716390636453954365436043856250625342504295326532603243614031932132b0643021304310421051ba90ba619853a792b6649342932183a673a073b2634063b582813261326032ba714361534182314031b52175219321432132b06430b23021304320619892b682b672b690b670b6b37642a5519476b370b360b364934293a1832183a273b263726371636432913281326132603240314321402132b0b230213064b921b8619893b692b682b672b69386b37642a576b381b34293a273b263926382637263439132b0b230b130
private theorem box11663_10_gram140_checked : box11663_10_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram140_run (by decide +kernel)

def box11663_10_gram138 : Tree 12 := .split 47 0x96b8a3b8b37676b3b863b263913232b0213093b692b69386b37676b3b26332b096b8b37676b3b26332b0b37676b3b26332b0b37676b3b37676b3b863b26332b0b37676b3b37676b3b26332b074a9b37676b3b37676b3b263b37676b332b0 0 11 (154284903463279) box11663_10_gram139 box11663_10_gram140
private theorem box11663_10_gram138_checked : box11663_10_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram137_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram138_run box11663_10_gram138_left_eq box11663_10_gram138_right_eq box11663_10_gram139_checked box11663_10_gram140_checked

private def box11663_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram137_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_10_gram141_run0 : Option (Grid 12) := box11663_10_gram141_run0Rows.map Grid.ofRows
private theorem box11663_10_gram141_run0_eq : (box11663_10_gram137_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_10_gram141_run0 := by decide +kernel

private theorem box11663_10_gram141_run : box11663_10_gram137_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_10_gram141_run0 :=
  box11663_10_gram141_run0_eq

def box11663_10_gram141 : Tree 12 := .close 1 0xb083
private theorem box11663_10_gram141_checked : box11663_10_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram137_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram141_run (by decide +kernel)

def box11663_10_gram137 : Tree 12 := .split 0 0x0 3 11 (139059443395827) box11663_10_gram138 box11663_10_gram141
private theorem box11663_10_gram137_checked : box11663_10_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram136_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram137_run box11663_10_gram137_left_eq box11663_10_gram137_right_eq box11663_10_gram138_checked box11663_10_gram141_checked

private theorem box11663_10_gram142_run : box11663_10_gram136_right.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram136_right :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram136_right

private def box11663_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram136_right 0 0 3 11 (139059443395827) false).map Grid.toRows)
private def box11663_10_gram142_left : Option (Grid 12) := box11663_10_gram142_leftRows.map Grid.ofRows
private theorem box11663_10_gram142_left_eq : splitChild? row11663Orientation.signs box11663_10_gram136_right 0 0 3 11 (139059443395827) false = box11663_10_gram142_left := by decide +kernel

private def box11663_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram136_right 0 0 3 11 (139059443395827) true).map Grid.toRows)
private def box11663_10_gram142_right : Option (Grid 12) := box11663_10_gram142_rightRows.map Grid.ofRows
private theorem box11663_10_gram142_right_eq : splitChild? row11663Orientation.signs box11663_10_gram136_right 0 0 3 11 (139059443395827) true = box11663_10_gram142_right := by decide +kernel

private def box11663_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram142_left.bind (run row11663Orientation.signs 32 0x3182813282312130321082b62183b2302130321082b6b37676b3218332b0b230213082b6b37676b381b3b263b063603232b0b230b37676b3b26332b0b230b130))).map Grid.toRows)
private def box11663_10_gram143_run0 : Option (Grid 12) := box11663_10_gram143_run0Rows.map Grid.ofRows
private theorem box11663_10_gram143_run0_eq : (box11663_10_gram142_left.bind (run row11663Orientation.signs 32 0x3182813282312130321082b62183b2302130321082b6b37676b3218332b0b230213082b6b37676b381b3b263b063603232b0b230b37676b3b26332b0b230b130)) = box11663_10_gram143_run0 := by decide +kernel

private theorem box11663_10_gram143_run : box11663_10_gram142_left.bind (run row11663Orientation.signs 32 0x3182813282312130321082b62183b2302130321082b6b37676b3218332b0b230213082b6b37676b381b3b263b063603232b0b230b37676b3b26332b0b230b130) = box11663_10_gram143_run0 :=
  box11663_10_gram143_run0_eq

def box11663_10_gram143 : Tree 12 := .close 32 0x3182813282312130321082b62183b2302130321082b6b37676b3218332b0b230213082b6b37676b381b3b263b063603232b0b230b37676b3b26332b0b230b130
private theorem box11663_10_gram143_checked : box11663_10_gram143.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram142_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram143_run (by decide +kernel)

private def box11663_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram142_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_10_gram144_run0 : Option (Grid 12) := box11663_10_gram144_run0Rows.map Grid.ofRows
private theorem box11663_10_gram144_run0_eq : (box11663_10_gram142_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_10_gram144_run0 := by decide +kernel

private theorem box11663_10_gram144_run : box11663_10_gram142_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_10_gram144_run0 :=
  box11663_10_gram144_run0_eq

def box11663_10_gram144 : Tree 12 := .close 1 0x63b7
private theorem box11663_10_gram144_checked : box11663_10_gram144.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram142_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram144_run (by decide +kernel)

def box11663_10_gram142 : Tree 12 := .split 0 0x0 3 11 (139059443395827) box11663_10_gram143 box11663_10_gram144
private theorem box11663_10_gram142_checked : box11663_10_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram136_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram142_run box11663_10_gram142_left_eq box11663_10_gram142_right_eq box11663_10_gram143_checked box11663_10_gram144_checked

def box11663_10_gram136 : Tree 12 := .split 0 0x0 0 11 (172140495013777) box11663_10_gram137 box11663_10_gram142
private theorem box11663_10_gram136_checked : box11663_10_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram135_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram136_run box11663_10_gram136_left_eq box11663_10_gram136_right_eq box11663_10_gram137_checked box11663_10_gram142_checked

private def box11663_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram135_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_10_gram145_run0 : Option (Grid 12) := box11663_10_gram145_run0Rows.map Grid.ofRows
private theorem box11663_10_gram145_run0_eq : (box11663_10_gram135_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_10_gram145_run0 := by decide +kernel

private theorem box11663_10_gram145_run : box11663_10_gram135_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_10_gram145_run0 :=
  box11663_10_gram145_run0_eq

def box11663_10_gram145 : Tree 12 := .close 1 0xb986
private theorem box11663_10_gram145_checked : box11663_10_gram145.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram145_run (by decide +kernel)

def box11663_10_gram135 : Tree 12 := .split 0 0x0 8 11 (-62607967039008) box11663_10_gram136 box11663_10_gram145
private theorem box11663_10_gram135_checked : box11663_10_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram135_run box11663_10_gram135_left_eq box11663_10_gram135_right_eq box11663_10_gram136_checked box11663_10_gram145_checked

private def box11663_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram134_right.bind (run row11663Orientation.signs 1 0x96b3))).map Grid.toRows)
private def box11663_10_gram146_run0 : Option (Grid 12) := box11663_10_gram146_run0Rows.map Grid.ofRows
private theorem box11663_10_gram146_run0_eq : (box11663_10_gram134_right.bind (run row11663Orientation.signs 1 0x96b3)) = box11663_10_gram146_run0 := by decide +kernel

private theorem box11663_10_gram146_run : box11663_10_gram134_right.bind (run row11663Orientation.signs 1 0x96b3) = box11663_10_gram146_run0 :=
  box11663_10_gram146_run0_eq

def box11663_10_gram146 : Tree 12 := .close 1 0x96b3
private theorem box11663_10_gram146_checked : box11663_10_gram146.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram134_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram146_run (by decide +kernel)

def box11663_10_gram134 : Tree 12 := .split 0 0x0 3 11 (161990188302143) box11663_10_gram135 box11663_10_gram146
private theorem box11663_10_gram134_checked : box11663_10_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram134_run box11663_10_gram134_left_eq box11663_10_gram134_right_eq box11663_10_gram135_checked box11663_10_gram146_checked

def box11663_10_gram126 : Tree 12 := .split 2 0xa3b763b7 0 11 (136429311912781) box11663_10_gram127 box11663_10_gram134
theorem box11663_10_gram126_checked : box11663_10_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram126_run box11663_10_gram126_left_eq box11663_10_gram126_right_eq box11663_10_gram127_checked box11663_10_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
