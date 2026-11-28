module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram38_right.bind (run row30498Orientation.signs 1 0x8762))).map Grid.toRows)
private def box30498_10_gram50_run0 : Option (Grid 12) := box30498_10_gram50_run0Rows.map Grid.ofRows
private theorem box30498_10_gram50_run0_eq : (box30498_10_gram38_right.bind (run row30498Orientation.signs 1 0x8762)) = box30498_10_gram50_run0 := by decide +kernel

private theorem box30498_10_gram50_run : box30498_10_gram38_right.bind (run row30498Orientation.signs 1 0x8762) = box30498_10_gram50_run0 :=
  box30498_10_gram50_run0_eq

private def box30498_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram50_run0 0 0 2 10 (-81005383912853) false).map Grid.toRows)
private def box30498_10_gram50_left : Option (Grid 12) := box30498_10_gram50_leftRows.map Grid.ofRows
private theorem box30498_10_gram50_left_eq : splitChild? row30498Orientation.signs box30498_10_gram50_run0 0 0 2 10 (-81005383912853) false = box30498_10_gram50_left := by decide +kernel

private def box30498_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram50_run0 0 0 2 10 (-81005383912853) true).map Grid.toRows)
private def box30498_10_gram50_right : Option (Grid 12) := box30498_10_gram50_rightRows.map Grid.ofRows
private theorem box30498_10_gram50_right_eq : splitChild? row30498Orientation.signs box30498_10_gram50_run0 0 0 2 10 (-81005383912853) true = box30498_10_gram50_right := by decide +kernel

private def box30498_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram50_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072))).map Grid.toRows)
private def box30498_10_gram51_run0 : Option (Grid 12) := box30498_10_gram51_run0Rows.map Grid.ofRows
private theorem box30498_10_gram51_run0_eq : (box30498_10_gram50_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072)) = box30498_10_gram51_run0 := by decide +kernel

private theorem box30498_10_gram51_run : box30498_10_gram50_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072) = box30498_10_gram51_run0 :=
  box30498_10_gram51_run0_eq

private def box30498_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram51_run0 0 0 5 10 (89356806931702) false).map Grid.toRows)
private def box30498_10_gram51_left : Option (Grid 12) := box30498_10_gram51_leftRows.map Grid.ofRows
private theorem box30498_10_gram51_left_eq : splitChild? row30498Orientation.signs box30498_10_gram51_run0 0 0 5 10 (89356806931702) false = box30498_10_gram51_left := by decide +kernel

private def box30498_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram51_run0 0 0 5 10 (89356806931702) true).map Grid.toRows)
private def box30498_10_gram51_right : Option (Grid 12) := box30498_10_gram51_rightRows.map Grid.ofRows
private theorem box30498_10_gram51_right_eq : splitChild? row30498Orientation.signs box30498_10_gram51_run0 0 0 5 10 (89356806931702) true = box30498_10_gram51_right := by decide +kernel

private def box30498_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram51_left.bind (run row30498Orientation.signs 7 0x215050a2a082b762b7a5b2a582a5))).map Grid.toRows)
private def box30498_10_gram52_run0 : Option (Grid 12) := box30498_10_gram52_run0Rows.map Grid.ofRows
private theorem box30498_10_gram52_run0_eq : (box30498_10_gram51_left.bind (run row30498Orientation.signs 7 0x215050a2a082b762b7a5b2a582a5)) = box30498_10_gram52_run0 := by decide +kernel

private theorem box30498_10_gram52_run : box30498_10_gram51_left.bind (run row30498Orientation.signs 7 0x215050a2a082b762b7a5b2a582a5) = box30498_10_gram52_run0 :=
  box30498_10_gram52_run0_eq

private def box30498_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram52_run0 0 0 2 10 (-86665350417713) false).map Grid.toRows)
private def box30498_10_gram52_left : Option (Grid 12) := box30498_10_gram52_leftRows.map Grid.ofRows
private theorem box30498_10_gram52_left_eq : splitChild? row30498Orientation.signs box30498_10_gram52_run0 0 0 2 10 (-86665350417713) false = box30498_10_gram52_left := by decide +kernel

private def box30498_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram52_run0 0 0 2 10 (-86665350417713) true).map Grid.toRows)
private def box30498_10_gram52_right : Option (Grid 12) := box30498_10_gram52_rightRows.map Grid.ofRows
private theorem box30498_10_gram52_right_eq : splitChild? row30498Orientation.signs box30498_10_gram52_run0 0 0 2 10 (-86665350417713) true = box30498_10_gram52_right := by decide +kernel

private def box30498_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram52_left.bind (run row30498Orientation.signs 31 0xb0a4b4714051b041b497549740a674a56475b17560826072ba62b7627562b05254714051712095b754b7b497b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_10_gram53_run0 : Option (Grid 12) := box30498_10_gram53_run0Rows.map Grid.ofRows
private theorem box30498_10_gram53_run0_eq : (box30498_10_gram52_left.bind (run row30498Orientation.signs 31 0xb0a4b4714051b041b497549740a674a56475b17560826072ba62b7627562b05254714051712095b754b7b497b765b26576a275a265a270a250a2a082a072)) = box30498_10_gram53_run0 := by decide +kernel

private theorem box30498_10_gram53_run : box30498_10_gram52_left.bind (run row30498Orientation.signs 31 0xb0a4b4714051b041b497549740a674a56475b17560826072ba62b7627562b05254714051712095b754b7b497b765b26576a275a265a270a250a2a082a072) = box30498_10_gram53_run0 :=
  box30498_10_gram53_run0_eq

def box30498_10_gram53 : Tree 12 := .close 31 0xb0a4b4714051b041b497549740a674a56475b17560826072ba62b7627562b05254714051712095b754b7b497b765b26576a275a265a270a250a2a082a072
private theorem box30498_10_gram53_checked : box30498_10_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram53_run (by decide +kernel)

private def box30498_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram52_right.bind (run row30498Orientation.signs 27 0x50a440515041549774a540a554714051712095b7549774a5b76254712150712095b754b7b497b765b26576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_10_gram54_run0 : Option (Grid 12) := box30498_10_gram54_run0Rows.map Grid.ofRows
private theorem box30498_10_gram54_run0_eq : (box30498_10_gram52_right.bind (run row30498Orientation.signs 27 0x50a440515041549774a540a554714051712095b7549774a5b76254712150712095b754b7b497b765b26576a275a265a270a250a2a072)) = box30498_10_gram54_run0 := by decide +kernel

private theorem box30498_10_gram54_run : box30498_10_gram52_right.bind (run row30498Orientation.signs 27 0x50a440515041549774a540a554714051712095b7549774a5b76254712150712095b754b7b497b765b26576a275a265a270a250a2a072) = box30498_10_gram54_run0 :=
  box30498_10_gram54_run0_eq

def box30498_10_gram54 : Tree 12 := .close 27 0x50a440515041549774a540a554714051712095b7549774a5b76254712150712095b754b7b497b765b26576a275a265a270a250a2a072
private theorem box30498_10_gram54_checked : box30498_10_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram54_run (by decide +kernel)

def box30498_10_gram52 : Tree 12 := .split 7 0x215050a2a082b762b7a5b2a582a5 2 10 (-86665350417713) box30498_10_gram53 box30498_10_gram54
private theorem box30498_10_gram52_checked : box30498_10_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram52_run box30498_10_gram52_left_eq box30498_10_gram52_right_eq box30498_10_gram53_checked box30498_10_gram54_checked

private def box30498_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram51_right.bind (run row30498Orientation.signs 4 0xa082b762b7a5b2a5))).map Grid.toRows)
private def box30498_10_gram55_run0 : Option (Grid 12) := box30498_10_gram55_run0Rows.map Grid.ofRows
private theorem box30498_10_gram55_run0_eq : (box30498_10_gram51_right.bind (run row30498Orientation.signs 4 0xa082b762b7a5b2a5)) = box30498_10_gram55_run0 := by decide +kernel

private theorem box30498_10_gram55_run : box30498_10_gram51_right.bind (run row30498Orientation.signs 4 0xa082b762b7a5b2a5) = box30498_10_gram55_run0 :=
  box30498_10_gram55_run0_eq

private def box30498_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram55_run0 0 0 2 10 (-86665350417713) false).map Grid.toRows)
private def box30498_10_gram55_left : Option (Grid 12) := box30498_10_gram55_leftRows.map Grid.ofRows
private theorem box30498_10_gram55_left_eq : splitChild? row30498Orientation.signs box30498_10_gram55_run0 0 0 2 10 (-86665350417713) false = box30498_10_gram55_left := by decide +kernel

private def box30498_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram55_run0 0 0 2 10 (-86665350417713) true).map Grid.toRows)
private def box30498_10_gram55_right : Option (Grid 12) := box30498_10_gram55_rightRows.map Grid.ofRows
private theorem box30498_10_gram55_right_eq : splitChild? row30498Orientation.signs box30498_10_gram55_run0 0 0 2 10 (-86665350417713) true = box30498_10_gram55_right := by decide +kernel

private def box30498_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram55_left.bind (run row30498Orientation.signs 32 0x504154b7b497b7957495b475b794957497839842547192ba92a784a574a542a5b4757194a9545471ba60712040a691757194b05264a07150215040515041549792b642a640a6a9756475917554714051712095b7549787a270a2a08260826072b762215050a895b7b2a582a5b765b26576a275a265a250a2a072))).map Grid.toRows)
private def box30498_10_gram56_run0 : Option (Grid 12) := box30498_10_gram56_run0Rows.map Grid.ofRows
private theorem box30498_10_gram56_run0_eq : (box30498_10_gram55_left.bind (run row30498Orientation.signs 32 0x504154b7b497b7957495b475b794957497839842547192ba92a784a574a542a5b4757194a9545471ba60712040a691757194b05264a07150215040515041549792b642a640a6a9756475917554714051712095b7549787a270a2a08260826072b762215050a895b7b2a582a5b765b26576a275a265a250a2a072)) = box30498_10_gram56_run0 := by decide +kernel

private def box30498_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram56_run0.bind (run row30498Orientation.signs 29 0x504154b7b497b7957495b475b794957497839842547192ba92a784a574a542a5b4757194a9545471ba60712040a691757194b05264a071502150))).map Grid.toRows)
private def box30498_10_gram56_run32 : Option (Grid 12) := box30498_10_gram56_run32Rows.map Grid.ofRows
private theorem box30498_10_gram56_run32_eq : (box30498_10_gram56_run0.bind (run row30498Orientation.signs 29 0x504154b7b497b7957495b475b794957497839842547192ba92a784a574a542a5b4757194a9545471ba60712040a691757194b05264a071502150)) = box30498_10_gram56_run32 := by decide +kernel

private theorem box30498_10_gram56_run : box30498_10_gram55_left.bind (run row30498Orientation.signs 61 0x504154b7b497b7957495b475b794957497839842547192ba92a784a574a542a5b4757194a9545471ba60712040a691757194b05264a07150215040515041549792b642a640a6a9756475917554714051712095b7549787a270a2a08260826072b762215050a895b7b2a582a5b765b26576a275a265a250a2a072) = box30498_10_gram56_run32 :=
  run_from_eq row30498Orientation.signs 32 29 0x504154b7b497b7957495b475b794957497839842547192ba92a784a574a542a5b4757194a9545471ba60712040a691757194b05264a07150215040515041549792b642a640a6a9756475917554714051712095b7549787a270a2a08260826072b762215050a895b7b2a582a5b765b26576a275a265a250a2a072 box30498_10_gram56_run0_eq (box30498_10_gram56_run32_eq)

def box30498_10_gram56 : Tree 12 := .close 61 0x504154b7b497b7957495b475b794957497839842547192ba92a784a574a542a5b4757194a9545471ba60712040a691757194b05264a07150215040515041549792b642a640a6a9756475917554714051712095b7549787a270a2a08260826072b762215050a895b7b2a582a5b765b26576a275a265a250a2a072
private theorem box30498_10_gram56_checked : box30498_10_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram56_run (by decide +kernel)

private def box30498_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram55_right.bind (run row30498Orientation.signs 32 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471405150417120549742a640a664759175547171b02150712095b7807387a286a2b0a270a250a2a08260826072ba62b762215082a5b26576a275a265a250a2a072))).map Grid.toRows)
private def box30498_10_gram57_run0 : Option (Grid 12) := box30498_10_gram57_run0Rows.map Grid.ofRows
private theorem box30498_10_gram57_run0_eq : (box30498_10_gram55_right.bind (run row30498Orientation.signs 32 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471405150417120549742a640a664759175547171b02150712095b7807387a286a2b0a270a250a2a08260826072ba62b762215082a5b26576a275a265a250a2a072)) = box30498_10_gram57_run0 := by decide +kernel

private def box30498_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram57_run0.bind (run row30498Orientation.signs 32 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471))).map Grid.toRows)
private def box30498_10_gram57_run32 : Option (Grid 12) := box30498_10_gram57_run32Rows.map Grid.ofRows
private theorem box30498_10_gram57_run32_eq : (box30498_10_gram57_run0.bind (run row30498Orientation.signs 32 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471)) = box30498_10_gram57_run32 := by decide +kernel

private def box30498_10_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram57_run32.bind (run row30498Orientation.signs 3 0x917571942150))).map Grid.toRows)
private def box30498_10_gram57_run64 : Option (Grid 12) := box30498_10_gram57_run64Rows.map Grid.ofRows
private theorem box30498_10_gram57_run64_eq : (box30498_10_gram57_run32.bind (run row30498Orientation.signs 3 0x917571942150)) = box30498_10_gram57_run64 := by decide +kernel

private theorem box30498_10_gram57_run : box30498_10_gram55_right.bind (run row30498Orientation.signs 67 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471405150417120549742a640a664759175547171b02150712095b7807387a286a2b0a270a250a2a08260826072ba62b762215082a5b26576a275a265a250a2a072) = box30498_10_gram57_run64 :=
  run_from_eq row30498Orientation.signs 32 35 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471405150417120549742a640a664759175547171b02150712095b7807387a286a2b0a270a250a2a08260826072ba62b762215082a5b26576a275a265a250a2a072 box30498_10_gram57_run0_eq (run_from_eq row30498Orientation.signs 32 3 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471 box30498_10_gram57_run32_eq (box30498_10_gram57_run64_eq))

private def box30498_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram57_run64 0 0 5 10 (93996170365091) false).map Grid.toRows)
private def box30498_10_gram57_left : Option (Grid 12) := box30498_10_gram57_leftRows.map Grid.ofRows
private theorem box30498_10_gram57_left_eq : splitChild? row30498Orientation.signs box30498_10_gram57_run64 0 0 5 10 (93996170365091) false = box30498_10_gram57_left := by decide +kernel

private def box30498_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram57_run64 0 0 5 10 (93996170365091) true).map Grid.toRows)
private def box30498_10_gram57_right : Option (Grid 12) := box30498_10_gram57_rightRows.map Grid.ofRows
private theorem box30498_10_gram57_right_eq : splitChild? row30498Orientation.signs box30498_10_gram57_run64 0 0 5 10 (93996170365091) true = box30498_10_gram57_right := by decide +kernel

private def box30498_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram57_left.bind (run row30498Orientation.signs 14 0x821081a521a5a175a1b4a154547154b7b49774a5b175b76575a265a2))).map Grid.toRows)
private def box30498_10_gram58_run0 : Option (Grid 12) := box30498_10_gram58_run0Rows.map Grid.ofRows
private theorem box30498_10_gram58_run0_eq : (box30498_10_gram57_left.bind (run row30498Orientation.signs 14 0x821081a521a5a175a1b4a154547154b7b49774a5b175b76575a265a2)) = box30498_10_gram58_run0 := by decide +kernel

private theorem box30498_10_gram58_run : box30498_10_gram57_left.bind (run row30498Orientation.signs 14 0x821081a521a5a175a1b4a154547154b7b49774a5b175b76575a265a2) = box30498_10_gram58_run0 :=
  box30498_10_gram58_run0_eq

def box30498_10_gram58 : Tree 12 := .close 14 0x821081a521a5a175a1b4a154547154b7b49774a5b175b76575a265a2
private theorem box30498_10_gram58_checked : box30498_10_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram58_run (by decide +kernel)

private def box30498_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram57_right.bind (run row30498Orientation.signs 32 0x71a5a1957195a975917591a4719495749783a152a94298424281547121808120712092ba95b792a792b698a584a581a521a5a975a1759175a1b4a1947194a9548073b7625471712095b7b4975497b7a587a582a521a5ba75a975b475b175a17591752175b765b265719475a265a27120))).map Grid.toRows)
private def box30498_10_gram59_run0 : Option (Grid 12) := box30498_10_gram59_run0Rows.map Grid.ofRows
private theorem box30498_10_gram59_run0_eq : (box30498_10_gram57_right.bind (run row30498Orientation.signs 32 0x71a5a1957195a975917591a4719495749783a152a94298424281547121808120712092ba95b792a792b698a584a581a521a5a975a1759175a1b4a1947194a9548073b7625471712095b7b4975497b7a587a582a521a5ba75a975b475b175a17591752175b765b265719475a265a27120)) = box30498_10_gram59_run0 := by decide +kernel

private def box30498_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram59_run0.bind (run row30498Orientation.signs 24 0x71a5a1957195a975917591a4719495749783a152a94298424281547121808120712092ba95b792a792b698a584a581a5))).map Grid.toRows)
private def box30498_10_gram59_run32 : Option (Grid 12) := box30498_10_gram59_run32Rows.map Grid.ofRows
private theorem box30498_10_gram59_run32_eq : (box30498_10_gram59_run0.bind (run row30498Orientation.signs 24 0x71a5a1957195a975917591a4719495749783a152a94298424281547121808120712092ba95b792a792b698a584a581a5)) = box30498_10_gram59_run32 := by decide +kernel

private theorem box30498_10_gram59_run : box30498_10_gram57_right.bind (run row30498Orientation.signs 56 0x71a5a1957195a975917591a4719495749783a152a94298424281547121808120712092ba95b792a792b698a584a581a521a5a975a1759175a1b4a1947194a9548073b7625471712095b7b4975497b7a587a582a521a5ba75a975b475b175a17591752175b765b265719475a265a27120) = box30498_10_gram59_run32 :=
  run_from_eq row30498Orientation.signs 32 24 0x71a5a1957195a975917591a4719495749783a152a94298424281547121808120712092ba95b792a792b698a584a581a521a5a975a1759175a1b4a1947194a9548073b7625471712095b7b4975497b7a587a582a521a5ba75a975b475b175a17591752175b765b265719475a265a27120 box30498_10_gram59_run0_eq (box30498_10_gram59_run32_eq)

def box30498_10_gram59 : Tree 12 := .close 56 0x71a5a1957195a975917591a4719495749783a152a94298424281547121808120712092ba95b792a792b698a584a581a521a5a975a1759175a1b4a1947194a9548073b7625471712095b7b4975497b7a587a582a521a5ba75a975b475b175a17591752175b765b265719475a265a27120
private theorem box30498_10_gram59_checked : box30498_10_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram59_run (by decide +kernel)

def box30498_10_gram57 : Tree 12 := .split 67 0x91757194215071209175719450412150712040a691757194504164a064802150712040a684a591755471504164802150712040a684a5547150416480215084a5719484a25471405150417120549742a640a664759175547171b02150712095b7807387a286a2b0a270a250a2a08260826072ba62b762215082a5b26576a275a265a250a2a072 5 10 (93996170365091) box30498_10_gram58 box30498_10_gram59
private theorem box30498_10_gram57_checked : box30498_10_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram57_run box30498_10_gram57_left_eq box30498_10_gram57_right_eq box30498_10_gram58_checked box30498_10_gram59_checked

def box30498_10_gram55 : Tree 12 := .split 4 0xa082b762b7a5b2a5 2 10 (-86665350417713) box30498_10_gram56 box30498_10_gram57
private theorem box30498_10_gram55_checked : box30498_10_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram55_run box30498_10_gram55_left_eq box30498_10_gram55_right_eq box30498_10_gram56_checked box30498_10_gram57_checked

def box30498_10_gram51 : Tree 12 := .split 4 0x65a776a275a2a072 5 10 (89356806931702) box30498_10_gram52 box30498_10_gram55
private theorem box30498_10_gram51_checked : box30498_10_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram51_run box30498_10_gram51_left_eq box30498_10_gram51_right_eq box30498_10_gram52_checked box30498_10_gram55_checked

private def box30498_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram50_right.bind (run row30498Orientation.signs 3 0x65a775a2a072))).map Grid.toRows)
private def box30498_10_gram60_run0 : Option (Grid 12) := box30498_10_gram60_run0Rows.map Grid.ofRows
private theorem box30498_10_gram60_run0_eq : (box30498_10_gram50_right.bind (run row30498Orientation.signs 3 0x65a775a2a072)) = box30498_10_gram60_run0 := by decide +kernel

private theorem box30498_10_gram60_run : box30498_10_gram50_right.bind (run row30498Orientation.signs 3 0x65a775a2a072) = box30498_10_gram60_run0 :=
  box30498_10_gram60_run0_eq

private def box30498_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram60_run0 0 0 5 10 (89356806931702) false).map Grid.toRows)
private def box30498_10_gram60_left : Option (Grid 12) := box30498_10_gram60_leftRows.map Grid.ofRows
private theorem box30498_10_gram60_left_eq : splitChild? row30498Orientation.signs box30498_10_gram60_run0 0 0 5 10 (89356806931702) false = box30498_10_gram60_left := by decide +kernel

private def box30498_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram60_run0 0 0 5 10 (89356806931702) true).map Grid.toRows)
private def box30498_10_gram60_right : Option (Grid 12) := box30498_10_gram60_rightRows.map Grid.ofRows
private theorem box30498_10_gram60_right_eq : splitChild? row30498Orientation.signs box30498_10_gram60_run0 0 0 5 10 (89356806931702) true = box30498_10_gram60_right := by decide +kernel

private def box30498_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram60_left.bind (run row30498Orientation.signs 6 0x215050a2a082b76282a5b265))).map Grid.toRows)
private def box30498_10_gram61_run0 : Option (Grid 12) := box30498_10_gram61_run0Rows.map Grid.ofRows
private theorem box30498_10_gram61_run0_eq : (box30498_10_gram60_left.bind (run row30498Orientation.signs 6 0x215050a2a082b76282a5b265)) = box30498_10_gram61_run0 := by decide +kernel

private theorem box30498_10_gram61_run : box30498_10_gram60_left.bind (run row30498Orientation.signs 6 0x215050a2a082b76282a5b265) = box30498_10_gram61_run0 :=
  box30498_10_gram61_run0_eq

private def box30498_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram61_run0 0 0 2 10 (-75345417407993) false).map Grid.toRows)
private def box30498_10_gram61_left : Option (Grid 12) := box30498_10_gram61_leftRows.map Grid.ofRows
private theorem box30498_10_gram61_left_eq : splitChild? row30498Orientation.signs box30498_10_gram61_run0 0 0 2 10 (-75345417407993) false = box30498_10_gram61_left := by decide +kernel

private def box30498_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram61_run0 0 0 2 10 (-75345417407993) true).map Grid.toRows)
private def box30498_10_gram61_right : Option (Grid 12) := box30498_10_gram61_rightRows.map Grid.ofRows
private theorem box30498_10_gram61_right_eq : splitChild? row30498Orientation.signs box30498_10_gram61_run0 0 0 2 10 (-75345417407993) true = box30498_10_gram61_right := by decide +kernel

private def box30498_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram61_left.bind (run row30498Orientation.signs 32 0x50a440815471845150418120549774a581a571a521a540a5a1b454715041b497549784a574a571a540a5b475b175a19450a2a08254714051712095b7549774a521a5a975a1759175a154807387a2ba62b76254712150712095b754b7b49782a5b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_10_gram62_run0 : Option (Grid 12) := box30498_10_gram62_run0Rows.map Grid.ofRows
private theorem box30498_10_gram62_run0_eq : (box30498_10_gram61_left.bind (run row30498Orientation.signs 32 0x50a440815471845150418120549774a581a571a521a540a5a1b454715041b497549784a574a571a540a5b475b175a19450a2a08254714051712095b7549774a521a5a975a1759175a154807387a2ba62b76254712150712095b754b7b49782a5b765b26576a275a265a270a250a2a082a072)) = box30498_10_gram62_run0 := by decide +kernel

private def box30498_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram62_run0.bind (run row30498Orientation.signs 25 0x50a440815471845150418120549774a581a571a521a540a5a1b454715041b497549784a574a571a540a5b475b175a19450a2))).map Grid.toRows)
private def box30498_10_gram62_run32 : Option (Grid 12) := box30498_10_gram62_run32Rows.map Grid.ofRows
private theorem box30498_10_gram62_run32_eq : (box30498_10_gram62_run0.bind (run row30498Orientation.signs 25 0x50a440815471845150418120549774a581a571a521a540a5a1b454715041b497549784a574a571a540a5b475b175a19450a2)) = box30498_10_gram62_run32 := by decide +kernel

private theorem box30498_10_gram62_run : box30498_10_gram61_left.bind (run row30498Orientation.signs 57 0x50a440815471845150418120549774a581a571a521a540a5a1b454715041b497549784a574a571a540a5b475b175a19450a2a08254714051712095b7549774a521a5a975a1759175a154807387a2ba62b76254712150712095b754b7b49782a5b765b26576a275a265a270a250a2a082a072) = box30498_10_gram62_run32 :=
  run_from_eq row30498Orientation.signs 32 25 0x50a440815471845150418120549774a581a571a521a540a5a1b454715041b497549784a574a571a540a5b475b175a19450a2a08254714051712095b7549774a521a5a975a1759175a154807387a2ba62b76254712150712095b754b7b49782a5b765b26576a275a265a270a250a2a082a072 box30498_10_gram62_run0_eq (box30498_10_gram62_run32_eq)

def box30498_10_gram62 : Tree 12 := .close 57 0x50a440815471845150418120549774a581a571a521a540a5a1b454715041b497549784a574a571a540a5b475b175a19450a2a08254714051712095b7549774a521a5a975a1759175a154807387a2ba62b76254712150712095b754b7b49782a5b765b26576a275a265a270a250a2a082a072
private theorem box30498_10_gram62_checked : box30498_10_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram62_run (by decide +kernel)

private def box30498_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram61_right.bind (run row30498Orientation.signs 32 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5a1947194a954a15450a2a08254714051712095b7549774a5a9759175b762756254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2))).map Grid.toRows)
private def box30498_10_gram63_run0 : Option (Grid 12) := box30498_10_gram63_run0Rows.map Grid.ofRows
private theorem box30498_10_gram63_run0_eq : (box30498_10_gram61_right.bind (run row30498Orientation.signs 32 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5a1947194a954a15450a2a08254714051712095b7549774a5a9759175b762756254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2)) = box30498_10_gram63_run0 := by decide +kernel

private def box30498_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram63_run0.bind (run row30498Orientation.signs 32 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5))).map Grid.toRows)
private def box30498_10_gram63_run32 : Option (Grid 12) := box30498_10_gram63_run32Rows.map Grid.ofRows
private theorem box30498_10_gram63_run32_eq : (box30498_10_gram63_run0.bind (run row30498Orientation.signs 32 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5)) = box30498_10_gram63_run32 := by decide +kernel

private def box30498_10_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram63_run32.bind (run row30498Orientation.signs 4 0x541050a854b7b497))).map Grid.toRows)
private def box30498_10_gram63_run64 : Option (Grid 12) := box30498_10_gram63_run64Rows.map Grid.ofRows
private theorem box30498_10_gram63_run64_eq : (box30498_10_gram63_run32.bind (run row30498Orientation.signs 4 0x541050a854b7b497)) = box30498_10_gram63_run64 := by decide +kernel

private theorem box30498_10_gram63_run : box30498_10_gram61_right.bind (run row30498Orientation.signs 68 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5a1947194a954a15450a2a08254714051712095b7549774a5a9759175b762756254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2) = box30498_10_gram63_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5a1947194a954a15450a2a08254714051712095b7549774a5a9759175b762756254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2 box30498_10_gram63_run0_eq (run_from_eq row30498Orientation.signs 32 4 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5 box30498_10_gram63_run32_eq (box30498_10_gram63_run64_eq))

def box30498_10_gram63 : Tree 12 := .close 68 0x541050a854b7b49774a540a5b7959574a054978354a298424051504192a042a04280549784a574a592a542a540a5a954a054547142514051504192a0549774a571a521a590a540a5a1947194a954a15450a2a08254714051712095b7549774a5a9759175b762756254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2
private theorem box30498_10_gram63_checked : box30498_10_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram63_run (by decide +kernel)

def box30498_10_gram61 : Tree 12 := .split 6 0x215050a2a082b76282a5b265 2 10 (-75345417407993) box30498_10_gram62 box30498_10_gram63
private theorem box30498_10_gram61_checked : box30498_10_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram61_run box30498_10_gram61_left_eq box30498_10_gram61_right_eq box30498_10_gram62_checked box30498_10_gram63_checked

private def box30498_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram60_right.bind (run row30498Orientation.signs 2 0x215050a2))).map Grid.toRows)
private def box30498_10_gram64_run0 : Option (Grid 12) := box30498_10_gram64_run0Rows.map Grid.ofRows
private theorem box30498_10_gram64_run0_eq : (box30498_10_gram60_right.bind (run row30498Orientation.signs 2 0x215050a2)) = box30498_10_gram64_run0 := by decide +kernel

private theorem box30498_10_gram64_run : box30498_10_gram60_right.bind (run row30498Orientation.signs 2 0x215050a2) = box30498_10_gram64_run0 :=
  box30498_10_gram64_run0_eq

private def box30498_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram64_run0 0 0 2 10 (-75345417407993) false).map Grid.toRows)
private def box30498_10_gram64_left : Option (Grid 12) := box30498_10_gram64_leftRows.map Grid.ofRows
private theorem box30498_10_gram64_left_eq : splitChild? row30498Orientation.signs box30498_10_gram64_run0 0 0 2 10 (-75345417407993) false = box30498_10_gram64_left := by decide +kernel

private def box30498_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram64_run0 0 0 2 10 (-75345417407993) true).map Grid.toRows)
private def box30498_10_gram64_right : Option (Grid 12) := box30498_10_gram64_rightRows.map Grid.ofRows
private theorem box30498_10_gram64_right_eq : splitChild? row30498Orientation.signs box30498_10_gram64_run0 0 0 2 10 (-75345417407993) true = box30498_10_gram64_right := by decide +kernel

private def box30498_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram64_left.bind (run row30498Orientation.signs 27 0x9175719491757194917571949175719491757120549742a6215095b7807387a270a250a2a082b76282a56475b26576a275a265a2a072))).map Grid.toRows)
private def box30498_10_gram65_run0 : Option (Grid 12) := box30498_10_gram65_run0Rows.map Grid.ofRows
private theorem box30498_10_gram65_run0_eq : (box30498_10_gram64_left.bind (run row30498Orientation.signs 27 0x9175719491757194917571949175719491757120549742a6215095b7807387a270a250a2a082b76282a56475b26576a275a265a2a072)) = box30498_10_gram65_run0 := by decide +kernel

private theorem box30498_10_gram65_run : box30498_10_gram64_left.bind (run row30498Orientation.signs 27 0x9175719491757194917571949175719491757120549742a6215095b7807387a270a250a2a082b76282a56475b26576a275a265a2a072) = box30498_10_gram65_run0 :=
  box30498_10_gram65_run0_eq

private def box30498_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram65_run0 0 0 5 10 (93996170365091) false).map Grid.toRows)
private def box30498_10_gram65_left : Option (Grid 12) := box30498_10_gram65_leftRows.map Grid.ofRows
private theorem box30498_10_gram65_left_eq : splitChild? row30498Orientation.signs box30498_10_gram65_run0 0 0 5 10 (93996170365091) false = box30498_10_gram65_left := by decide +kernel

private def box30498_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram65_run0 0 0 5 10 (93996170365091) true).map Grid.toRows)
private def box30498_10_gram65_right : Option (Grid 12) := box30498_10_gram65_rightRows.map Grid.ofRows
private theorem box30498_10_gram65_right_eq : splitChild? row30498Orientation.signs box30498_10_gram65_run0 0 0 5 10 (93996170365091) true = box30498_10_gram65_right := by decide +kernel

private def box30498_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram65_left.bind (run row30498Orientation.signs 27 0x50415021402121808120549774a542a581a521a540a5a175a1b4a19495b754b7b49774a582a5ba75a975b475b175b76575a265a25471))).map Grid.toRows)
private def box30498_10_gram66_run0 : Option (Grid 12) := box30498_10_gram66_run0Rows.map Grid.ofRows
private theorem box30498_10_gram66_run0_eq : (box30498_10_gram65_left.bind (run row30498Orientation.signs 27 0x50415021402121808120549774a542a581a521a540a5a175a1b4a19495b754b7b49774a582a5ba75a975b475b175b76575a265a25471)) = box30498_10_gram66_run0 := by decide +kernel

private theorem box30498_10_gram66_run : box30498_10_gram65_left.bind (run row30498Orientation.signs 27 0x50415021402121808120549774a542a581a521a540a5a175a1b4a19495b754b7b49774a582a5ba75a975b475b175b76575a265a25471) = box30498_10_gram66_run0 :=
  box30498_10_gram66_run0_eq

def box30498_10_gram66 : Tree 12 := .close 27 0x50415021402121808120549774a542a581a521a540a5a175a1b4a19495b754b7b49774a582a5ba75a975b475b175b76575a265a25471
private theorem box30498_10_gram66_checked : box30498_10_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram66_run (by decide +kernel)

private def box30498_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram65_right.bind (run row30498Orientation.signs 32 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a082547140515041712092ba549792b640a698a5a975967591757194a954807370a250a2a0826082215095b787a582a5ba75a97564759175b765b265719475a265a250a25471))).map Grid.toRows)
private def box30498_10_gram67_run0 : Option (Grid 12) := box30498_10_gram67_run0Rows.map Grid.ofRows
private theorem box30498_10_gram67_run0_eq : (box30498_10_gram65_right.bind (run row30498Orientation.signs 32 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a082547140515041712092ba549792b640a698a5a975967591757194a954807370a250a2a0826082215095b787a582a5ba75a97564759175b765b265719475a265a250a25471)) = box30498_10_gram67_run0 := by decide +kernel

private def box30498_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram67_run0.bind (run row30498Orientation.signs 32 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a08254714051))).map Grid.toRows)
private def box30498_10_gram67_run32 : Option (Grid 12) := box30498_10_gram67_run32Rows.map Grid.ofRows
private theorem box30498_10_gram67_run32_eq : (box30498_10_gram67_run0.bind (run row30498Orientation.signs 32 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a08254714051)) = box30498_10_gram67_run32 := by decide +kernel

private def box30498_10_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram67_run32.bind (run row30498Orientation.signs 3 0x524154214280))).map Grid.toRows)
private def box30498_10_gram67_run64 : Option (Grid 12) := box30498_10_gram67_run64Rows.map Grid.ofRows
private theorem box30498_10_gram67_run64_eq : (box30498_10_gram67_run32.bind (run row30498Orientation.signs 3 0x524154214280)) = box30498_10_gram67_run64 := by decide +kernel

private theorem box30498_10_gram67_run : box30498_10_gram65_right.bind (run row30498Orientation.signs 67 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a082547140515041712092ba549792b640a698a5a975967591757194a954807370a250a2a0826082215095b787a582a5ba75a97564759175b765b265719475a265a250a25471) = box30498_10_gram67_run64 :=
  run_from_eq row30498Orientation.signs 32 35 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a082547140515041712092ba549792b640a698a5a975967591757194a954807370a250a2a0826082215095b787a582a5ba75a97564759175b765b265719475a265a250a25471 box30498_10_gram67_run0_eq (run_from_eq row30498Orientation.signs 32 3 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a08254714051 box30498_10_gram67_run32_eq (box30498_10_gram67_run64_eq))

def box30498_10_gram67 : Tree 12 := .close 67 0x52415421428021808120549774a542a581a521a5a1949783807384a254a270a29842a051405184a042a04280549784a574a542a540a5a1759175a194719450a2a082547140515041712092ba549792b640a698a5a975967591757194a954807370a250a2a0826082215095b787a582a5ba75a97564759175b765b265719475a265a250a25471
private theorem box30498_10_gram67_checked : box30498_10_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram67_run (by decide +kernel)

def box30498_10_gram65 : Tree 12 := .split 27 0x9175719491757194917571949175719491757120549742a6215095b7807387a270a250a2a082b76282a56475b26576a275a265a2a072 5 10 (93996170365091) box30498_10_gram66 box30498_10_gram67
private theorem box30498_10_gram65_checked : box30498_10_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram65_run box30498_10_gram65_left_eq box30498_10_gram65_right_eq box30498_10_gram66_checked box30498_10_gram67_checked

private def box30498_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram64_right.bind (run row30498Orientation.signs 32 0x91757194712021a59175a194719491757194a17591757194215071205497a975917550a2a0822150712095b7807387a270a250a2a082b762215042a782a5b765b265807387a276a275a265a250a2a120))).map Grid.toRows)
private def box30498_10_gram68_run0 : Option (Grid 12) := box30498_10_gram68_run0Rows.map Grid.ofRows
private theorem box30498_10_gram68_run0_eq : (box30498_10_gram64_right.bind (run row30498Orientation.signs 32 0x91757194712021a59175a194719491757194a17591757194215071205497a975917550a2a0822150712095b7807387a270a250a2a082b762215042a782a5b765b265807387a276a275a265a250a2a120)) = box30498_10_gram68_run0 := by decide +kernel

private def box30498_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram68_run0.bind (run row30498Orientation.signs 8 0x91757194712021a59175a19471949175))).map Grid.toRows)
private def box30498_10_gram68_run32 : Option (Grid 12) := box30498_10_gram68_run32Rows.map Grid.ofRows
private theorem box30498_10_gram68_run32_eq : (box30498_10_gram68_run0.bind (run row30498Orientation.signs 8 0x91757194712021a59175a19471949175)) = box30498_10_gram68_run32 := by decide +kernel

private theorem box30498_10_gram68_run : box30498_10_gram64_right.bind (run row30498Orientation.signs 40 0x91757194712021a59175a194719491757194a17591757194215071205497a975917550a2a0822150712095b7807387a270a250a2a082b762215042a782a5b765b265807387a276a275a265a250a2a120) = box30498_10_gram68_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x91757194712021a59175a194719491757194a17591757194215071205497a975917550a2a0822150712095b7807387a270a250a2a082b762215042a782a5b765b265807387a276a275a265a250a2a120 box30498_10_gram68_run0_eq (box30498_10_gram68_run32_eq)

private def box30498_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram68_run32 0 0 5 10 (93996170365091) false).map Grid.toRows)
private def box30498_10_gram68_left : Option (Grid 12) := box30498_10_gram68_leftRows.map Grid.ofRows
private theorem box30498_10_gram68_left_eq : splitChild? row30498Orientation.signs box30498_10_gram68_run32 0 0 5 10 (93996170365091) false = box30498_10_gram68_left := by decide +kernel

private def box30498_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram68_run32 0 0 5 10 (93996170365091) true).map Grid.toRows)
private def box30498_10_gram68_right : Option (Grid 12) := box30498_10_gram68_rightRows.map Grid.ofRows
private theorem box30498_10_gram68_right_eq : splitChild? row30498Orientation.signs box30498_10_gram68_run32 0 0 5 10 (93996170365091) true = box30498_10_gram68_right := by decide +kernel

private def box30498_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram68_left.bind (run row30498Orientation.signs 16 0x2180812081a521a5a1b4a194b49774a5ba75a975b475b175b76575a265a25471))).map Grid.toRows)
private def box30498_10_gram69_run0 : Option (Grid 12) := box30498_10_gram69_run0Rows.map Grid.ofRows
private theorem box30498_10_gram69_run0_eq : (box30498_10_gram68_left.bind (run row30498Orientation.signs 16 0x2180812081a521a5a1b4a194b49774a5ba75a975b475b175b76575a265a25471)) = box30498_10_gram69_run0 := by decide +kernel

private theorem box30498_10_gram69_run : box30498_10_gram68_left.bind (run row30498Orientation.signs 16 0x2180812081a521a5a1b4a194b49774a5ba75a975b475b175b76575a265a25471) = box30498_10_gram69_run0 :=
  box30498_10_gram69_run0_eq

def box30498_10_gram69 : Tree 12 := .close 16 0x2180812081a521a5a1b4a194b49774a5ba75a975b475b175b76575a265a25471
private theorem box30498_10_gram69_checked : box30498_10_gram69.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram69_run (by decide +kernel)

private def box30498_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram68_right.bind (run row30498Orientation.signs 32 0x5421428021808410549774a542a581a521a540a5a1949783807398a270a2a08298425471405150414280923092ba32a75497a38784a574a542a590a540a5a975a37591757194a954807387a270a250a2a0825471405153a895b75497a38792b687a582a5ba759175b765b265719475a265a250a2))).map Grid.toRows)
private def box30498_10_gram70_run0 : Option (Grid 12) := box30498_10_gram70_run0Rows.map Grid.ofRows
private theorem box30498_10_gram70_run0_eq : (box30498_10_gram68_right.bind (run row30498Orientation.signs 32 0x5421428021808410549774a542a581a521a540a5a1949783807398a270a2a08298425471405150414280923092ba32a75497a38784a574a542a590a540a5a975a37591757194a954807387a270a250a2a0825471405153a895b75497a38792b687a582a5ba759175b765b265719475a265a250a2)) = box30498_10_gram70_run0 := by decide +kernel

private def box30498_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram70_run0.bind (run row30498Orientation.signs 26 0x5421428021808410549774a542a581a521a540a5a1949783807398a270a2a08298425471405150414280923092ba32a75497a387))).map Grid.toRows)
private def box30498_10_gram70_run32 : Option (Grid 12) := box30498_10_gram70_run32Rows.map Grid.ofRows
private theorem box30498_10_gram70_run32_eq : (box30498_10_gram70_run0.bind (run row30498Orientation.signs 26 0x5421428021808410549774a542a581a521a540a5a1949783807398a270a2a08298425471405150414280923092ba32a75497a387)) = box30498_10_gram70_run32 := by decide +kernel

private theorem box30498_10_gram70_run : box30498_10_gram68_right.bind (run row30498Orientation.signs 58 0x5421428021808410549774a542a581a521a540a5a1949783807398a270a2a08298425471405150414280923092ba32a75497a38784a574a542a590a540a5a975a37591757194a954807387a270a250a2a0825471405153a895b75497a38792b687a582a5ba759175b765b265719475a265a250a2) = box30498_10_gram70_run32 :=
  run_from_eq row30498Orientation.signs 32 26 0x5421428021808410549774a542a581a521a540a5a1949783807398a270a2a08298425471405150414280923092ba32a75497a38784a574a542a590a540a5a975a37591757194a954807387a270a250a2a0825471405153a895b75497a38792b687a582a5ba759175b765b265719475a265a250a2 box30498_10_gram70_run0_eq (box30498_10_gram70_run32_eq)

def box30498_10_gram70 : Tree 12 := .close 58 0x5421428021808410549774a542a581a521a540a5a1949783807398a270a2a08298425471405150414280923092ba32a75497a38784a574a542a590a540a5a975a37591757194a954807387a270a250a2a0825471405153a895b75497a38792b687a582a5ba759175b765b265719475a265a250a2
private theorem box30498_10_gram70_checked : box30498_10_gram70.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram70_run (by decide +kernel)

def box30498_10_gram68 : Tree 12 := .split 40 0x91757194712021a59175a194719491757194a17591757194215071205497a975917550a2a0822150712095b7807387a270a250a2a082b762215042a782a5b765b265807387a276a275a265a250a2a120 5 10 (93996170365091) box30498_10_gram69 box30498_10_gram70
private theorem box30498_10_gram68_checked : box30498_10_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram68_run box30498_10_gram68_left_eq box30498_10_gram68_right_eq box30498_10_gram69_checked box30498_10_gram70_checked

def box30498_10_gram64 : Tree 12 := .split 2 0x215050a2 2 10 (-75345417407993) box30498_10_gram65 box30498_10_gram68
private theorem box30498_10_gram64_checked : box30498_10_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram64_run box30498_10_gram64_left_eq box30498_10_gram64_right_eq box30498_10_gram65_checked box30498_10_gram68_checked

def box30498_10_gram60 : Tree 12 := .split 3 0x65a775a2a072 5 10 (89356806931702) box30498_10_gram61 box30498_10_gram64
private theorem box30498_10_gram60_checked : box30498_10_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram60_run box30498_10_gram60_left_eq box30498_10_gram60_right_eq box30498_10_gram61_checked box30498_10_gram64_checked

def box30498_10_gram50 : Tree 12 := .split 1 0x8762 2 10 (-81005383912853) box30498_10_gram51 box30498_10_gram60
theorem box30498_10_gram50_checked : box30498_10_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram50_run box30498_10_gram50_left_eq box30498_10_gram50_right_eq box30498_10_gram51_checked box30498_10_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
