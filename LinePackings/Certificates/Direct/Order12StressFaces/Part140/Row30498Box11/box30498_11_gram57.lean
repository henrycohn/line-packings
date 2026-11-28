module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram56_left.bind (run row30498Orientation.signs 2 0x65a775a2))).map Grid.toRows)
private def box30498_11_gram57_run0 : Option (Grid 12) := box30498_11_gram57_run0Rows.map Grid.ofRows
private theorem box30498_11_gram57_run0_eq : (box30498_11_gram56_left.bind (run row30498Orientation.signs 2 0x65a775a2)) = box30498_11_gram57_run0 := by decide +kernel

private theorem box30498_11_gram57_run : box30498_11_gram56_left.bind (run row30498Orientation.signs 2 0x65a775a2) = box30498_11_gram57_run0 :=
  box30498_11_gram57_run0_eq

private def box30498_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram57_run0 0 0 5 10 (89054781483539) false).map Grid.toRows)
private def box30498_11_gram57_left : Option (Grid 12) := box30498_11_gram57_leftRows.map Grid.ofRows
private theorem box30498_11_gram57_left_eq : splitChild? row30498Orientation.signs box30498_11_gram57_run0 0 0 5 10 (89054781483539) false = box30498_11_gram57_left := by decide +kernel

private def box30498_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram57_run0 0 0 5 10 (89054781483539) true).map Grid.toRows)
private def box30498_11_gram57_right : Option (Grid 12) := box30498_11_gram57_rightRows.map Grid.ofRows
private theorem box30498_11_gram57_right_eq : splitChild? row30498Orientation.signs box30498_11_gram57_run0 0 0 5 10 (89054781483539) true = box30498_11_gram57_right := by decide +kernel

private def box30498_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram57_left.bind (run row30498Orientation.signs 5 0x215050a2a082b7a582a5))).map Grid.toRows)
private def box30498_11_gram58_run0 : Option (Grid 12) := box30498_11_gram58_run0Rows.map Grid.ofRows
private theorem box30498_11_gram58_run0_eq : (box30498_11_gram57_left.bind (run row30498Orientation.signs 5 0x215050a2a082b7a582a5)) = box30498_11_gram58_run0 := by decide +kernel

private theorem box30498_11_gram58_run : box30498_11_gram57_left.bind (run row30498Orientation.signs 5 0x215050a2a082b7a582a5) = box30498_11_gram58_run0 :=
  box30498_11_gram58_run0_eq

private def box30498_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram58_run0 0 0 2 10 (-87066100680975) false).map Grid.toRows)
private def box30498_11_gram58_left : Option (Grid 12) := box30498_11_gram58_leftRows.map Grid.ofRows
private theorem box30498_11_gram58_left_eq : splitChild? row30498Orientation.signs box30498_11_gram58_run0 0 0 2 10 (-87066100680975) false = box30498_11_gram58_left := by decide +kernel

private def box30498_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram58_run0 0 0 2 10 (-87066100680975) true).map Grid.toRows)
private def box30498_11_gram58_right : Option (Grid 12) := box30498_11_gram58_rightRows.map Grid.ofRows
private theorem box30498_11_gram58_right_eq : splitChild? row30498Orientation.signs box30498_11_gram58_run0 0 0 2 10 (-87066100680975) true = box30498_11_gram58_right := by decide +kernel

private def box30498_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram58_left.bind (run row30498Orientation.signs 32 0xa51050b660b5a1b4b0a4a1944051504191b7b497549740a674a5a975b4756475b175b05254714051712095b7549760826072ba62b7627562215095b7b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_11_gram59_run0 : Option (Grid 12) := box30498_11_gram59_run0Rows.map Grid.ofRows
private theorem box30498_11_gram59_run0_eq : (box30498_11_gram58_left.bind (run row30498Orientation.signs 32 0xa51050b660b5a1b4b0a4a1944051504191b7b497549740a674a5a975b4756475b175b05254714051712095b7549760826072ba62b7627562215095b7b765b26576a275a265a270a250a2a082a072)) = box30498_11_gram59_run0 := by decide +kernel

private def box30498_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram59_run0.bind (run row30498Orientation.signs 7 0xa51050b660b5a1b4b0a4a1944051))).map Grid.toRows)
private def box30498_11_gram59_run32 : Option (Grid 12) := box30498_11_gram59_run32Rows.map Grid.ofRows
private theorem box30498_11_gram59_run32_eq : (box30498_11_gram59_run0.bind (run row30498Orientation.signs 7 0xa51050b660b5a1b4b0a4a1944051)) = box30498_11_gram59_run32 := by decide +kernel

private theorem box30498_11_gram59_run : box30498_11_gram58_left.bind (run row30498Orientation.signs 39 0xa51050b660b5a1b4b0a4a1944051504191b7b497549740a674a5a975b4756475b175b05254714051712095b7549760826072ba62b7627562215095b7b765b26576a275a265a270a250a2a082a072) = box30498_11_gram59_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0xa51050b660b5a1b4b0a4a1944051504191b7b497549740a674a5a975b4756475b175b05254714051712095b7549760826072ba62b7627562215095b7b765b26576a275a265a270a250a2a082a072 box30498_11_gram59_run0_eq (box30498_11_gram59_run32_eq)

def box30498_11_gram59 : Tree 12 := .close 39 0xa51050b660b5a1b4b0a4a1944051504191b7b497549740a674a5a975b4756475b175b05254714051712095b7549760826072ba62b7627562215095b7b765b26576a275a265a270a250a2a082a072
private theorem box30498_11_gram59_checked : box30498_11_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram59_run (by decide +kernel)

private def box30498_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram58_right.bind (run row30498Orientation.signs 32 0x5241542142a042802180549797a584a574a542a581a521a5a1b4a954547140514280812095b7b497549797a574a571a521a540a5b475a1b4a954a1545471b497549774a571a5b175a175a1945471712095b75497ba75a9759175807387a270a2a082b7622150712095b782a5b765b26576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_11_gram60_run0 : Option (Grid 12) := box30498_11_gram60_run0Rows.map Grid.ofRows
private theorem box30498_11_gram60_run0_eq : (box30498_11_gram58_right.bind (run row30498Orientation.signs 32 0x5241542142a042802180549797a584a574a542a581a521a5a1b4a954547140514280812095b7b497549797a574a571a521a540a5b475a1b4a954a1545471b497549774a571a5b175a175a1945471712095b75497ba75a9759175807387a270a2a082b7622150712095b782a5b765b26576a275a265a270a250a2a072)) = box30498_11_gram60_run0 := by decide +kernel

private def box30498_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram60_run0.bind (run row30498Orientation.signs 30 0x5241542142a042802180549797a584a574a542a581a521a5a1b4a954547140514280812095b7b497549797a574a571a521a540a5b475a1b4a954a154))).map Grid.toRows)
private def box30498_11_gram60_run32 : Option (Grid 12) := box30498_11_gram60_run32Rows.map Grid.ofRows
private theorem box30498_11_gram60_run32_eq : (box30498_11_gram60_run0.bind (run row30498Orientation.signs 30 0x5241542142a042802180549797a584a574a542a581a521a5a1b4a954547140514280812095b7b497549797a574a571a521a540a5b475a1b4a954a154)) = box30498_11_gram60_run32 := by decide +kernel

private theorem box30498_11_gram60_run : box30498_11_gram58_right.bind (run row30498Orientation.signs 62 0x5241542142a042802180549797a584a574a542a581a521a5a1b4a954547140514280812095b7b497549797a574a571a521a540a5b475a1b4a954a1545471b497549774a571a5b175a175a1945471712095b75497ba75a9759175807387a270a2a082b7622150712095b782a5b765b26576a275a265a270a250a2a072) = box30498_11_gram60_run32 :=
  run_from_eq row30498Orientation.signs 32 30 0x5241542142a042802180549797a584a574a542a581a521a5a1b4a954547140514280812095b7b497549797a574a571a521a540a5b475a1b4a954a1545471b497549774a571a5b175a175a1945471712095b75497ba75a9759175807387a270a2a082b7622150712095b782a5b765b26576a275a265a270a250a2a072 box30498_11_gram60_run0_eq (box30498_11_gram60_run32_eq)

def box30498_11_gram60 : Tree 12 := .close 62 0x5241542142a042802180549797a584a574a542a581a521a5a1b4a954547140514280812095b7b497549797a574a571a521a540a5b475a1b4a954a1545471b497549774a571a5b175a175a1945471712095b75497ba75a9759175807387a270a2a082b7622150712095b782a5b765b26576a275a265a270a250a2a072
private theorem box30498_11_gram60_checked : box30498_11_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram60_run (by decide +kernel)

def box30498_11_gram58 : Tree 12 := .split 5 0x215050a2a082b7a582a5 2 10 (-87066100680975) box30498_11_gram59 box30498_11_gram60
private theorem box30498_11_gram58_checked : box30498_11_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram58_run box30498_11_gram58_left_eq box30498_11_gram58_right_eq box30498_11_gram59_checked box30498_11_gram60_checked

private def box30498_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram57_right.bind (run row30498Orientation.signs 9 0xa082b052215050a865a7b7a582a575a250a2))).map Grid.toRows)
private def box30498_11_gram61_run0 : Option (Grid 12) := box30498_11_gram61_run0Rows.map Grid.ofRows
private theorem box30498_11_gram61_run0_eq : (box30498_11_gram57_right.bind (run row30498Orientation.signs 9 0xa082b052215050a865a7b7a582a575a250a2)) = box30498_11_gram61_run0 := by decide +kernel

private theorem box30498_11_gram61_run : box30498_11_gram57_right.bind (run row30498Orientation.signs 9 0xa082b052215050a865a7b7a582a575a250a2) = box30498_11_gram61_run0 :=
  box30498_11_gram61_run0_eq

private def box30498_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram61_run0 0 0 2 10 (-87066100680975) false).map Grid.toRows)
private def box30498_11_gram61_left : Option (Grid 12) := box30498_11_gram61_leftRows.map Grid.ofRows
private theorem box30498_11_gram61_left_eq : splitChild? row30498Orientation.signs box30498_11_gram61_run0 0 0 2 10 (-87066100680975) false = box30498_11_gram61_left := by decide +kernel

private def box30498_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram61_run0 0 0 2 10 (-87066100680975) true).map Grid.toRows)
private def box30498_11_gram61_right : Option (Grid 12) := box30498_11_gram61_rightRows.map Grid.ofRows
private theorem box30498_11_gram61_right_eq : splitChild? row30498Orientation.signs box30498_11_gram61_run0 0 0 2 10 (-87066100680975) true = box30498_11_gram61_right := by decide +kernel

private def box30498_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram61_left.bind (run row30498Orientation.signs 32 0x54714051a1b0b175ba607120549742a6647560826072b762b052547171b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62))).map Grid.toRows)
private def box30498_11_gram62_run0 : Option (Grid 12) := box30498_11_gram62_run0Rows.map Grid.ofRows
private theorem box30498_11_gram62_run0_eq : (box30498_11_gram61_left.bind (run row30498Orientation.signs 32 0x54714051a1b0b175ba607120549742a6647560826072b762b052547171b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62)) = box30498_11_gram62_run0 := by decide +kernel

private def box30498_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram62_run0.bind (run row30498Orientation.signs 2 0x54714051))).map Grid.toRows)
private def box30498_11_gram62_run32 : Option (Grid 12) := box30498_11_gram62_run32Rows.map Grid.ofRows
private theorem box30498_11_gram62_run32_eq : (box30498_11_gram62_run0.bind (run row30498Orientation.signs 2 0x54714051)) = box30498_11_gram62_run32 := by decide +kernel

private theorem box30498_11_gram62_run : box30498_11_gram61_left.bind (run row30498Orientation.signs 34 0x54714051a1b0b175ba607120549742a6647560826072b762b052547171b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62) = box30498_11_gram62_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0x54714051a1b0b175ba607120549742a6647560826072b762b052547171b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62 box30498_11_gram62_run0_eq (box30498_11_gram62_run32_eq)

private def box30498_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram62_run32 0 0 5 10 (93594696560570) false).map Grid.toRows)
private def box30498_11_gram62_left : Option (Grid 12) := box30498_11_gram62_leftRows.map Grid.ofRows
private theorem box30498_11_gram62_left_eq : splitChild? row30498Orientation.signs box30498_11_gram62_run32 0 0 5 10 (93594696560570) false = box30498_11_gram62_left := by decide +kernel

private def box30498_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram62_run32 0 0 5 10 (93594696560570) true).map Grid.toRows)
private def box30498_11_gram62_right : Option (Grid 12) := box30498_11_gram62_rightRows.map Grid.ofRows
private theorem box30498_11_gram62_right_eq : splitChild? row30498Orientation.signs box30498_11_gram62_run32 0 0 5 10 (93594696560570) true = box30498_11_gram62_right := by decide +kernel

private def box30498_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram62_left.bind (run row30498Orientation.signs 31 0xa541a1b0ba40b497549774a5b175b065b0a4a154405150417120541095b7b497549740a674a5b76254714051215095b754b7b497b765b26575a265a250a2))).map Grid.toRows)
private def box30498_11_gram63_run0 : Option (Grid 12) := box30498_11_gram63_run0Rows.map Grid.ofRows
private theorem box30498_11_gram63_run0_eq : (box30498_11_gram62_left.bind (run row30498Orientation.signs 31 0xa541a1b0ba40b497549774a5b175b065b0a4a154405150417120541095b7b497549740a674a5b76254714051215095b754b7b497b765b26575a265a250a2)) = box30498_11_gram63_run0 := by decide +kernel

private theorem box30498_11_gram63_run : box30498_11_gram62_left.bind (run row30498Orientation.signs 31 0xa541a1b0ba40b497549774a5b175b065b0a4a154405150417120541095b7b497549740a674a5b76254714051215095b754b7b497b765b26575a265a250a2) = box30498_11_gram63_run0 :=
  box30498_11_gram63_run0_eq

def box30498_11_gram63 : Tree 12 := .close 31 0xa541a1b0ba40b497549774a5b175b065b0a4a154405150417120541095b7b497549740a674a5b76254714051215095b754b7b497b765b26575a265a250a2
private theorem box30498_11_gram63_checked : box30498_11_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram63_run (by decide +kernel)

private def box30498_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram62_right.bind (run row30498Orientation.signs 32 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175a954807364a270a2a082ba62b762b052605254714051504171b0712095b740a6b7a587a584a5b2a582a542a521a5a9756475b175b765b26575a265a254a250a2))).map Grid.toRows)
private def box30498_11_gram64_run0 : Option (Grid 12) := box30498_11_gram64_run0Rows.map Grid.ofRows
private theorem box30498_11_gram64_run0_eq : (box30498_11_gram62_right.bind (run row30498Orientation.signs 32 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175a954807364a270a2a082ba62b762b052605254714051504171b0712095b740a6b7a587a584a5b2a582a542a521a5a9756475b175b765b26575a265a254a250a2)) = box30498_11_gram64_run0 := by decide +kernel

private def box30498_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram64_run0.bind (run row30498Orientation.signs 32 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175))).map Grid.toRows)
private def box30498_11_gram64_run32 : Option (Grid 12) := box30498_11_gram64_run32Rows.map Grid.ofRows
private theorem box30498_11_gram64_run32_eq : (box30498_11_gram64_run0.bind (run row30498Orientation.signs 32 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175)) = box30498_11_gram64_run32 := by decide +kernel

private def box30498_11_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram64_run32.bind (run row30498Orientation.signs 4 0x71a57195a1b47594))).map Grid.toRows)
private def box30498_11_gram64_run64 : Option (Grid 12) := box30498_11_gram64_run64Rows.map Grid.ofRows
private theorem box30498_11_gram64_run64_eq : (box30498_11_gram64_run32.bind (run row30498Orientation.signs 4 0x71a57195a1b47594)) = box30498_11_gram64_run64 := by decide +kernel

private theorem box30498_11_gram64_run : box30498_11_gram62_right.bind (run row30498Orientation.signs 68 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175a954807364a270a2a082ba62b762b052605254714051504171b0712095b740a6b7a587a584a5b2a582a542a521a5a9756475b175b765b26575a265a254a250a2) = box30498_11_gram64_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175a954807364a270a2a082ba62b762b052605254714051504171b0712095b740a6b7a587a584a5b2a582a542a521a5a9756475b175b765b26575a265a254a250a2 box30498_11_gram64_run0_eq (run_from_eq row30498Orientation.signs 32 4 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175 box30498_11_gram64_run32_eq (box30498_11_gram64_run64_eq))

def box30498_11_gram64 : Tree 12 := .close 68 0x71a57195a1b4759495749174978398425471a1b0712092ba95b792a7b49784a574a5b475b1757194a9549783984284a042a0ba6071502150541092ba95b792b640a6a97596759175a954807364a270a2a082ba62b762b052605254714051504171b0712095b740a6b7a587a584a5b2a582a542a521a5a9756475b175b765b26575a265a254a250a2
private theorem box30498_11_gram64_checked : box30498_11_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram64_run (by decide +kernel)

def box30498_11_gram62 : Tree 12 := .split 34 0x54714051a1b0b175ba607120549742a6647560826072b762b052547171b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62 5 10 (93594696560570) box30498_11_gram63 box30498_11_gram64
private theorem box30498_11_gram62_checked : box30498_11_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram62_run box30498_11_gram62_left_eq box30498_11_gram62_right_eq box30498_11_gram63_checked box30498_11_gram64_checked

private def box30498_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram61_right.bind (run row30498Orientation.signs 19 0x712042a6647554712150712095b770a250a2a0826072215082a5b76576a275a265a250a2a072))).map Grid.toRows)
private def box30498_11_gram65_run0 : Option (Grid 12) := box30498_11_gram65_run0Rows.map Grid.ofRows
private theorem box30498_11_gram65_run0_eq : (box30498_11_gram61_right.bind (run row30498Orientation.signs 19 0x712042a6647554712150712095b770a250a2a0826072215082a5b76576a275a265a250a2a072)) = box30498_11_gram65_run0 := by decide +kernel

private theorem box30498_11_gram65_run : box30498_11_gram61_right.bind (run row30498Orientation.signs 19 0x712042a6647554712150712095b770a250a2a0826072215082a5b76576a275a265a250a2a072) = box30498_11_gram65_run0 :=
  box30498_11_gram65_run0_eq

private def box30498_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram65_run0 0 0 5 10 (93594696560570) false).map Grid.toRows)
private def box30498_11_gram65_left : Option (Grid 12) := box30498_11_gram65_leftRows.map Grid.ofRows
private theorem box30498_11_gram65_left_eq : splitChild? row30498Orientation.signs box30498_11_gram65_run0 0 0 5 10 (93594696560570) false = box30498_11_gram65_left := by decide +kernel

private def box30498_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram65_run0 0 0 5 10 (93594696560570) true).map Grid.toRows)
private def box30498_11_gram65_right : Option (Grid 12) := box30498_11_gram65_rightRows.map Grid.ofRows
private theorem box30498_11_gram65_right_eq : splitChild? row30498Orientation.signs box30498_11_gram65_run0 0 0 5 10 (93594696560570) true = box30498_11_gram65_right := by decide +kernel

private def box30498_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram65_left.bind (run row30498Orientation.signs 32 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041712095b7b497549740a674a5ba75a975b175917571b4719470a2a0826082b7625471215095b754b7b497b7a587a582a5b475b1759175b765b26575a265a250a2))).map Grid.toRows)
private def box30498_11_gram66_run0 : Option (Grid 12) := box30498_11_gram66_run0Rows.map Grid.ofRows
private theorem box30498_11_gram66_run0_eq : (box30498_11_gram65_left.bind (run row30498Orientation.signs 32 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041712095b7b497549740a674a5ba75a975b175917571b4719470a2a0826082b7625471215095b754b7b497b7a587a582a5b475b1759175b765b26575a265a250a2)) = box30498_11_gram66_run0 := by decide +kernel

private def box30498_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram66_run0.bind (run row30498Orientation.signs 32 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041))).map Grid.toRows)
private def box30498_11_gram66_run32 : Option (Grid 12) := box30498_11_gram66_run32Rows.map Grid.ofRows
private theorem box30498_11_gram66_run32_eq : (box30498_11_gram66_run0.bind (run row30498Orientation.signs 32 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041)) = box30498_11_gram66_run32 := by decide +kernel

private def box30498_11_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram66_run32.bind (run row30498Orientation.signs 4 0x7195917591a47194))).map Grid.toRows)
private def box30498_11_gram66_run64 : Option (Grid 12) := box30498_11_gram66_run64Rows.map Grid.ofRows
private theorem box30498_11_gram66_run64_eq : (box30498_11_gram66_run32.bind (run row30498Orientation.signs 4 0x7195917591a47194)) = box30498_11_gram66_run64 := by decide +kernel

private theorem box30498_11_gram66_run : box30498_11_gram65_left.bind (run row30498Orientation.signs 68 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041712095b7b497549740a674a5ba75a975b175917571b4719470a2a0826082b7625471215095b754b7b497b7a587a582a5b475b1759175b765b26575a265a250a2) = box30498_11_gram66_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041712095b7b497549740a674a5ba75a975b175917571b4719470a2a0826082b7625471215095b754b7b497b7a587a582a5b475b1759175b765b26575a265a250a2 box30498_11_gram66_run0_eq (run_from_eq row30498Orientation.signs 32 4 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041 box30498_11_gram66_run32_eq (box30498_11_gram66_run64_eq))

def box30498_11_gram66 : Tree 12 := .close 68 0x7195917591a47194957497549783a1529842547184514251218021508120712092ba92a7549792b684a574a542a581a571a521a5a975a1759175a1b4a1947194a954807354715041712095b7b497549740a674a5ba75a975b175917571b4719470a2a0826082b7625471215095b754b7b497b7a587a582a5b475b1759175b765b26575a265a250a2
private theorem box30498_11_gram66_checked : box30498_11_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram66_run (by decide +kernel)

private def box30498_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram65_right.bind (run row30498Orientation.signs 32 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150712095b7549740a642a5ba7591757194807386a270a250a2a0826082b762b05254714051215095b75497b7a587a5b2a582a564759175b765b26575a265a250a2))).map Grid.toRows)
private def box30498_11_gram67_run0 : Option (Grid 12) := box30498_11_gram67_run0Rows.map Grid.ofRows
private theorem box30498_11_gram67_run0_eq : (box30498_11_gram65_right.bind (run row30498Orientation.signs 32 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150712095b7549740a642a5ba7591757194807386a270a250a2a0826082b762b05254714051215095b75497b7a587a5b2a582a564759175b765b26575a265a250a2)) = box30498_11_gram67_run0 := by decide +kernel

private def box30498_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram67_run0.bind (run row30498Orientation.signs 32 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150))).map Grid.toRows)
private def box30498_11_gram67_run32 : Option (Grid 12) := box30498_11_gram67_run32Rows.map Grid.ofRows
private theorem box30498_11_gram67_run32_eq : (box30498_11_gram67_run0.bind (run row30498Orientation.signs 32 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150)) = box30498_11_gram67_run32 := by decide +kernel

private def box30498_11_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram67_run32.bind (run row30498Orientation.signs 32 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120))).map Grid.toRows)
private def box30498_11_gram67_run64 : Option (Grid 12) := box30498_11_gram67_run64Rows.map Grid.ofRows
private theorem box30498_11_gram67_run64_eq : (box30498_11_gram67_run32.bind (run row30498Orientation.signs 32 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120)) = box30498_11_gram67_run64 := by decide +kernel

private def box30498_11_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram67_run64.bind (run row30498Orientation.signs 16 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a5))).map Grid.toRows)
private def box30498_11_gram67_run96 : Option (Grid 12) := box30498_11_gram67_run96Rows.map Grid.ofRows
private theorem box30498_11_gram67_run96_eq : (box30498_11_gram67_run64.bind (run row30498Orientation.signs 16 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a5)) = box30498_11_gram67_run96 := by decide +kernel

private theorem box30498_11_gram67_run : box30498_11_gram65_right.bind (run row30498Orientation.signs 112 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150712095b7549740a642a5ba7591757194807386a270a250a2a0826082b762b05254714051215095b75497b7a587a5b2a582a564759175b765b26575a265a250a2) = box30498_11_gram67_run96 :=
  run_from_eq row30498Orientation.signs 32 80 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150712095b7549740a642a5ba7591757194807386a270a250a2a0826082b762b05254714051215095b75497b7a587a5b2a582a564759175b765b26575a265a250a2 box30498_11_gram67_run0_eq (run_from_eq row30498Orientation.signs 32 48 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150 box30498_11_gram67_run32_eq (run_from_eq row30498Orientation.signs 32 16 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120 box30498_11_gram67_run64_eq (box30498_11_gram67_run96_eq)))

def box30498_11_gram67 : Tree 12 := .close 112 0x7195917591a4719495749754978398425471712092ba95b792a7549784a542a521a5a185a97591757194a95497839842547142808120712092ba92a798a584a521a5a1859175a194a95454718120712092ba71a521a5a1759175a19471947120218681a5917561a4a194719464a0816021507120a1759175617561a4a19471944051504164a021507120549740a6a975a1759175719464a240515041a1b02150712095b7549740a642a5ba7591757194807386a270a250a2a0826082b762b05254714051215095b75497b7a587a5b2a582a564759175b765b26575a265a250a2
private theorem box30498_11_gram67_checked : box30498_11_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram67_run (by decide +kernel)

def box30498_11_gram65 : Tree 12 := .split 19 0x712042a6647554712150712095b770a250a2a0826072215082a5b76576a275a265a250a2a072 5 10 (93594696560570) box30498_11_gram66 box30498_11_gram67
private theorem box30498_11_gram65_checked : box30498_11_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram65_run box30498_11_gram65_left_eq box30498_11_gram65_right_eq box30498_11_gram66_checked box30498_11_gram67_checked

def box30498_11_gram61 : Tree 12 := .split 9 0xa082b052215050a865a7b7a582a575a250a2 2 10 (-87066100680975) box30498_11_gram62 box30498_11_gram65
private theorem box30498_11_gram61_checked : box30498_11_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram61_run box30498_11_gram61_left_eq box30498_11_gram61_right_eq box30498_11_gram62_checked box30498_11_gram65_checked

def box30498_11_gram57 : Tree 12 := .split 2 0x65a775a2 5 10 (89054781483539) box30498_11_gram58 box30498_11_gram61
theorem box30498_11_gram57_checked : box30498_11_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram57_run box30498_11_gram57_left_eq box30498_11_gram57_right_eq box30498_11_gram58_checked box30498_11_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
