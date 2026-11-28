module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram64_right.bind (run row30498Orientation.signs 10 0x42a6712064bab49784a5ba75b76254a7b7a5b2a5))).map Grid.toRows)
private def box30498_9_gram84_run0 : Option (Grid 12) := box30498_9_gram84_run0Rows.map Grid.ofRows
private theorem box30498_9_gram84_run0_eq : (box30498_9_gram64_right.bind (run row30498Orientation.signs 10 0x42a6712064bab49784a5ba75b76254a7b7a5b2a5)) = box30498_9_gram84_run0 := by decide +kernel

private theorem box30498_9_gram84_run : box30498_9_gram64_right.bind (run row30498Orientation.signs 10 0x42a6712064bab49784a5ba75b76254a7b7a5b2a5) = box30498_9_gram84_run0 :=
  box30498_9_gram84_run0_eq

private def box30498_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram84_run0 0 0 2 10 (-80539250930689) false).map Grid.toRows)
private def box30498_9_gram84_left : Option (Grid 12) := box30498_9_gram84_leftRows.map Grid.ofRows
private theorem box30498_9_gram84_left_eq : splitChild? row30498Orientation.signs box30498_9_gram84_run0 0 0 2 10 (-80539250930689) false = box30498_9_gram84_left := by decide +kernel

private def box30498_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram84_run0 0 0 2 10 (-80539250930689) true).map Grid.toRows)
private def box30498_9_gram84_right : Option (Grid 12) := box30498_9_gram84_rightRows.map Grid.ofRows
private theorem box30498_9_gram84_right_eq : splitChild? row30498Orientation.signs box30498_9_gram84_run0 0 0 2 10 (-80539250930689) true = box30498_9_gram84_right := by decide +kernel

private def box30498_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram84_left.bind (run row30498Orientation.signs 13 0x60a460724051504164ba40ba76a254a2b0a250a2a082a072ba52))).map Grid.toRows)
private def box30498_9_gram85_run0 : Option (Grid 12) := box30498_9_gram85_run0Rows.map Grid.ofRows
private theorem box30498_9_gram85_run0_eq : (box30498_9_gram84_left.bind (run row30498Orientation.signs 13 0x60a460724051504164ba40ba76a254a2b0a250a2a082a072ba52)) = box30498_9_gram85_run0 := by decide +kernel

private theorem box30498_9_gram85_run : box30498_9_gram84_left.bind (run row30498Orientation.signs 13 0x60a460724051504164ba40ba76a254a2b0a250a2a082a072ba52) = box30498_9_gram85_run0 :=
  box30498_9_gram85_run0_eq

def box30498_9_gram85 : Tree 12 := .close 13 0x60a460724051504164ba40ba76a254a2b0a250a2a082a072ba52
private theorem box30498_9_gram85_checked : box30498_9_gram85.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram85_run (by decide +kernel)

private def box30498_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram84_right.bind (run row30498Orientation.signs 32 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a660824051648084a5807387a254a2541042a640a682b5b0a2a082608240516480b86040ba54a782b5b0524051b86075ba50a8b8a5807387a265a2b0a250a2a072ba62))).map Grid.toRows)
private def box30498_9_gram86_run0 : Option (Grid 12) := box30498_9_gram86_run0Rows.map Grid.ofRows
private theorem box30498_9_gram86_run0_eq : (box30498_9_gram84_right.bind (run row30498Orientation.signs 32 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a660824051648084a5807387a254a2541042a640a682b5b0a2a082608240516480b86040ba54a782b5b0524051b86075ba50a8b8a5807387a265a2b0a250a2a072ba62)) = box30498_9_gram86_run0 := by decide +kernel

private def box30498_9_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram86_run0.bind (run row30498Orientation.signs 32 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a66082))).map Grid.toRows)
private def box30498_9_gram86_run32 : Option (Grid 12) := box30498_9_gram86_run32Rows.map Grid.ofRows
private theorem box30498_9_gram86_run32_eq : (box30498_9_gram86_run0.bind (run row30498Orientation.signs 32 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a66082)) = box30498_9_gram86_run32 := by decide +kernel

private def box30498_9_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram86_run32.bind (run row30498Orientation.signs 23 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a6))).map Grid.toRows)
private def box30498_9_gram86_run64 : Option (Grid 12) := box30498_9_gram86_run64Rows.map Grid.ofRows
private theorem box30498_9_gram86_run64_eq : (box30498_9_gram86_run32.bind (run row30498Orientation.signs 23 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a6)) = box30498_9_gram86_run64 := by decide +kernel

private theorem box30498_9_gram86_run : box30498_9_gram84_right.bind (run row30498Orientation.signs 87 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a660824051648084a5807387a254a2541042a640a682b5b0a2a082608240516480b86040ba54a782b5b0524051b86075ba50a8b8a5807387a265a2b0a250a2a072ba62) = box30498_9_gram86_run64 :=
  run_from_eq row30498Orientation.signs 32 55 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a660824051648084a5807387a254a2541042a640a682b5b0a2a082608240516480b86040ba54a782b5b0524051b86075ba50a8b8a5807387a265a2b0a250a2a072ba62 box30498_9_gram86_run0_eq (run_from_eq row30498Orientation.signs 32 23 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a66082 box30498_9_gram86_run32_eq (box30498_9_gram86_run64_eq))

private def box30498_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram86_run64 0 0 5 10 (124008684224869) false).map Grid.toRows)
private def box30498_9_gram86_left : Option (Grid 12) := box30498_9_gram86_leftRows.map Grid.ofRows
private theorem box30498_9_gram86_left_eq : splitChild? row30498Orientation.signs box30498_9_gram86_run64 0 0 5 10 (124008684224869) false = box30498_9_gram86_left := by decide +kernel

private def box30498_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram86_run64 0 0 5 10 (124008684224869) true).map Grid.toRows)
private def box30498_9_gram86_right : Option (Grid 12) := box30498_9_gram86_rightRows.map Grid.ofRows
private theorem box30498_9_gram86_right_eq : splitChild? row30498Orientation.signs box30498_9_gram86_run64 0 0 5 10 (124008684224869) true = box30498_9_gram86_right := by decide +kernel

private def box30498_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram86_left.bind (run row30498Orientation.signs 32 0xa0858073a0425042405142a0541050a840a66052a0424051504164a042a050a840a687a56052a0424051504164a042a075a850a840a6807387a2a042428082b5b8a587a584a5547171b0))).map Grid.toRows)
private def box30498_9_gram87_run0 : Option (Grid 12) := box30498_9_gram87_run0Rows.map Grid.ofRows
private theorem box30498_9_gram87_run0_eq : (box30498_9_gram86_left.bind (run row30498Orientation.signs 32 0xa0858073a0425042405142a0541050a840a66052a0424051504164a042a050a840a687a56052a0424051504164a042a075a850a840a6807387a2a042428082b5b8a587a584a5547171b0)) = box30498_9_gram87_run0 := by decide +kernel

private def box30498_9_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram87_run0.bind (run row30498Orientation.signs 5 0xa0858073a04250424051))).map Grid.toRows)
private def box30498_9_gram87_run32 : Option (Grid 12) := box30498_9_gram87_run32Rows.map Grid.ofRows
private theorem box30498_9_gram87_run32_eq : (box30498_9_gram87_run0.bind (run row30498Orientation.signs 5 0xa0858073a04250424051)) = box30498_9_gram87_run32 := by decide +kernel

private theorem box30498_9_gram87_run : box30498_9_gram86_left.bind (run row30498Orientation.signs 37 0xa0858073a0425042405142a0541050a840a66052a0424051504164a042a050a840a687a56052a0424051504164a042a075a850a840a6807387a2a042428082b5b8a587a584a5547171b0) = box30498_9_gram87_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0xa0858073a0425042405142a0541050a840a66052a0424051504164a042a050a840a687a56052a0424051504164a042a075a850a840a6807387a2a042428082b5b8a587a584a5547171b0 box30498_9_gram87_run0_eq (box30498_9_gram87_run32_eq)

def box30498_9_gram87 : Tree 12 := .close 37 0xa0858073a0425042405142a0541050a840a66052a0424051504164a042a050a840a687a56052a0424051504164a042a075a850a840a6807387a2a042428082b5b8a587a584a5547171b0
private theorem box30498_9_gram87_checked : box30498_9_gram87.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram87_run (by decide +kernel)

private def box30498_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram86_right.bind (run row30498Orientation.signs 8 0x504140a654a250a2a0526052504164a0))).map Grid.toRows)
private def box30498_9_gram88_run0 : Option (Grid 12) := box30498_9_gram88_run0Rows.map Grid.ofRows
private theorem box30498_9_gram88_run0_eq : (box30498_9_gram86_right.bind (run row30498Orientation.signs 8 0x504140a654a250a2a0526052504164a0)) = box30498_9_gram88_run0 := by decide +kernel

private theorem box30498_9_gram88_run : box30498_9_gram86_right.bind (run row30498Orientation.signs 8 0x504140a654a250a2a0526052504164a0) = box30498_9_gram88_run0 :=
  box30498_9_gram88_run0_eq

def box30498_9_gram88 : Tree 12 := .close 8 0x504140a654a250a2a0526052504164a0
private theorem box30498_9_gram88_checked : box30498_9_gram88.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram86_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram88_run (by decide +kernel)

def box30498_9_gram86 : Tree 12 := .split 87 0x40a670a2a0826052504164a040a682b5a08260525041b8a064a040a682b5807387a2a082b05260525041b8a040a682b5a082b05260525041b8a064a040a682b5807387a2a0826082b05264a06480b8604051504140a682b584a554a2a082b05250416480b860541042a640a660824051648084a5807387a254a2541042a640a682b5b0a2a082608240516480b86040ba54a782b5b0524051b86075ba50a8b8a5807387a265a2b0a250a2a072ba62 5 10 (124008684224869) box30498_9_gram87 box30498_9_gram88
private theorem box30498_9_gram86_checked : box30498_9_gram86.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram86_run box30498_9_gram86_left_eq box30498_9_gram86_right_eq box30498_9_gram87_checked box30498_9_gram88_checked

def box30498_9_gram84 : Tree 12 := .split 10 0x42a6712064bab49784a5ba75b76254a7b7a5b2a5 2 10 (-80539250930689) box30498_9_gram85 box30498_9_gram86
theorem box30498_9_gram84_checked : box30498_9_gram84.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram84_run box30498_9_gram84_left_eq box30498_9_gram84_right_eq box30498_9_gram85_checked box30498_9_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
