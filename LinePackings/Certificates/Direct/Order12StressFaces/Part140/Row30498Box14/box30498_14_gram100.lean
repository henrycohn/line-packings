module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram99_left.bind (run row30498Orientation.signs 9 0x54717120215070a250a2a082b7a575a265a0))).map Grid.toRows)
private def box30498_14_gram100_run0 : Option (Grid 12) := box30498_14_gram100_run0Rows.map Grid.ofRows
private theorem box30498_14_gram100_run0_eq : (box30498_14_gram99_left.bind (run row30498Orientation.signs 9 0x54717120215070a250a2a082b7a575a265a0)) = box30498_14_gram100_run0 := by decide +kernel

private theorem box30498_14_gram100_run : box30498_14_gram99_left.bind (run row30498Orientation.signs 9 0x54717120215070a250a2a082b7a575a265a0) = box30498_14_gram100_run0 :=
  box30498_14_gram100_run0_eq

private def box30498_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram100_run0 0 0 2 10 (-88248378702521) false).map Grid.toRows)
private def box30498_14_gram100_left : Option (Grid 12) := box30498_14_gram100_leftRows.map Grid.ofRows
private theorem box30498_14_gram100_left_eq : splitChild? row30498Orientation.signs box30498_14_gram100_run0 0 0 2 10 (-88248378702521) false = box30498_14_gram100_left := by decide +kernel

private def box30498_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram100_run0 0 0 2 10 (-88248378702521) true).map Grid.toRows)
private def box30498_14_gram100_right : Option (Grid 12) := box30498_14_gram100_rightRows.map Grid.ofRows
private theorem box30498_14_gram100_right_eq : splitChild? row30498Orientation.signs box30498_14_gram100_run0 0 0 2 10 (-88248378702521) true = box30498_14_gram100_right := by decide +kernel

private def box30498_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram100_left.bind (run row30498Orientation.signs 17 0x54717120215095b7b0a270a250a2a082ba62b76242a682a56475b26576a265a2a072))).map Grid.toRows)
private def box30498_14_gram101_run0 : Option (Grid 12) := box30498_14_gram101_run0Rows.map Grid.ofRows
private theorem box30498_14_gram101_run0_eq : (box30498_14_gram100_left.bind (run row30498Orientation.signs 17 0x54717120215095b7b0a270a250a2a082ba62b76242a682a56475b26576a265a2a072)) = box30498_14_gram101_run0 := by decide +kernel

private theorem box30498_14_gram101_run : box30498_14_gram100_left.bind (run row30498Orientation.signs 17 0x54717120215095b7b0a270a250a2a082ba62b76242a682a56475b26576a265a2a072) = box30498_14_gram101_run0 :=
  box30498_14_gram101_run0_eq

private def box30498_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram101_run0 0 0 5 10 (83750976292113) false).map Grid.toRows)
private def box30498_14_gram101_left : Option (Grid 12) := box30498_14_gram101_leftRows.map Grid.ofRows
private theorem box30498_14_gram101_left_eq : splitChild? row30498Orientation.signs box30498_14_gram101_run0 0 0 5 10 (83750976292113) false = box30498_14_gram101_left := by decide +kernel

private def box30498_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram101_run0 0 0 5 10 (83750976292113) true).map Grid.toRows)
private def box30498_14_gram101_right : Option (Grid 12) := box30498_14_gram101_rightRows.map Grid.ofRows
private theorem box30498_14_gram101_right_eq : splitChild? row30498Orientation.signs box30498_14_gram101_run0 0 0 5 10 (83750976292113) true = box30498_14_gram101_right := by decide +kernel

private def box30498_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram101_left.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a9545471712095b792a7b497549774a571a521a5b175a175a1b4a194b7625471712095b754b791b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b26575a265a2))).map Grid.toRows)
private def box30498_14_gram102_run0 : Option (Grid 12) := box30498_14_gram102_run0Rows.map Grid.ofRows
private theorem box30498_14_gram102_run0_eq : (box30498_14_gram101_left.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a9545471712095b792a7b497549774a571a521a5b175a175a1b4a194b7625471712095b754b791b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b26575a265a2)) = box30498_14_gram102_run0 := by decide +kernel

private def box30498_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram102_run0.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a95454717120))).map Grid.toRows)
private def box30498_14_gram102_run32 : Option (Grid 12) := box30498_14_gram102_run32Rows.map Grid.ofRows
private theorem box30498_14_gram102_run32_eq : (box30498_14_gram102_run0.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a95454717120)) = box30498_14_gram102_run32 := by decide +kernel

private def box30498_14_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram102_run32.bind (run row30498Orientation.signs 2 0x504140ba))).map Grid.toRows)
private def box30498_14_gram102_run64 : Option (Grid 12) := box30498_14_gram102_run64Rows.map Grid.ofRows
private theorem box30498_14_gram102_run64_eq : (box30498_14_gram102_run32.bind (run row30498Orientation.signs 2 0x504140ba)) = box30498_14_gram102_run64 := by decide +kernel

private theorem box30498_14_gram102_run : box30498_14_gram101_left.bind (run row30498Orientation.signs 66 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a9545471712095b792a7b497549774a571a521a5b175a175a1b4a194b7625471712095b754b791b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b26575a265a2) = box30498_14_gram102_run64 :=
  run_from_eq row30498Orientation.signs 32 34 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a9545471712095b792a7b497549774a571a521a5b175a175a1b4a194b7625471712095b754b791b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b26575a265a2 box30498_14_gram102_run0_eq (run_from_eq row30498Orientation.signs 32 2 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a95454717120 box30498_14_gram102_run32_eq (box30498_14_gram102_run64_eq))

def box30498_14_gram102 : Tree 12 := .close 66 0x504140bab0a954b7ba97b49774a540a5b7957495a9759574a9549783b0a298425471a051712095b792a7549797a584a574a592a542a571a521a5a175a1b4a9545471712095b792a7b497549774a571a521a5b175a175a1b4a194b7625471712095b754b791b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b26575a265a2
private theorem box30498_14_gram102_checked : box30498_14_gram102.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram102_run (by decide +kernel)

private def box30498_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram101_right.bind (run row30498Orientation.signs 32 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175a19470a2a082712095b7549774a521a5ba75a975a1759175807370a2a082b7625471a1b0712095b7b7a587a5b2a582a521a5b0a5a175b765b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram103_run0 : Option (Grid 12) := box30498_14_gram103_run0Rows.map Grid.ofRows
private theorem box30498_14_gram103_run0_eq : (box30498_14_gram101_right.bind (run row30498Orientation.signs 32 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175a19470a2a082712095b7549774a521a5ba75a975a1759175807370a2a082b7625471a1b0712095b7b7a587a5b2a582a521a5b0a5a175b765b26575a265a250a2)) = box30498_14_gram103_run0 := by decide +kernel

private def box30498_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram103_run0.bind (run row30498Orientation.signs 32 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175))).map Grid.toRows)
private def box30498_14_gram103_run32 : Option (Grid 12) := box30498_14_gram103_run32Rows.map Grid.ofRows
private theorem box30498_14_gram103_run32_eq : (box30498_14_gram103_run0.bind (run row30498Orientation.signs 32 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175)) = box30498_14_gram103_run32 := by decide +kernel

private def box30498_14_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram103_run32.bind (run row30498Orientation.signs 32 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175))).map Grid.toRows)
private def box30498_14_gram103_run64 : Option (Grid 12) := box30498_14_gram103_run64Rows.map Grid.ofRows
private theorem box30498_14_gram103_run64_eq : (box30498_14_gram103_run32.bind (run row30498Orientation.signs 32 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175)) = box30498_14_gram103_run64 := by decide +kernel

private def box30498_14_gram103_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram103_run64.bind (run row30498Orientation.signs 7 0x719571b491a4b7949783984274b1))).map Grid.toRows)
private def box30498_14_gram103_run96 : Option (Grid 12) := box30498_14_gram103_run96Rows.map Grid.ofRows
private theorem box30498_14_gram103_run96_eq : (box30498_14_gram103_run64.bind (run row30498Orientation.signs 7 0x719571b491a4b7949783984274b1)) = box30498_14_gram103_run96 := by decide +kernel

private theorem box30498_14_gram103_run : box30498_14_gram101_right.bind (run row30498Orientation.signs 103 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175a19470a2a082712095b7549774a521a5ba75a975a1759175807370a2a082b7625471a1b0712095b7b7a587a5b2a582a521a5b0a5a175b765b26575a265a250a2) = box30498_14_gram103_run96 :=
  run_from_eq row30498Orientation.signs 32 71 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175a19470a2a082712095b7549774a521a5ba75a975a1759175807370a2a082b7625471a1b0712095b7b7a587a5b2a582a521a5b0a5a175b765b26575a265a250a2 box30498_14_gram103_run0_eq (run_from_eq row30498Orientation.signs 32 39 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175 box30498_14_gram103_run32_eq (run_from_eq row30498Orientation.signs 32 7 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175 box30498_14_gram103_run64_eq (box30498_14_gram103_run96_eq)))

def box30498_14_gram103 : Tree 12 := .close 103 0x719571b491a4b7949783984274b1b7a995b792a7b49797a584a574a592a542a5a975b475b175a175b794a954978398425471712092ba95b792a7549797a584a574a542a571a521a5a975b475a175a1b4a954978398425471712092ba92a7b497549784a574a592a542a571a521a5b175a175a1b4a194a95454717120b497549774a521a5a975b475b175a1759175a19470a2a082712095b7549774a521a5ba75a975a1759175807370a2a082b7625471a1b0712095b7b7a587a5b2a582a521a5b0a5a175b765b26575a265a250a2
private theorem box30498_14_gram103_checked : box30498_14_gram103.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram103_run (by decide +kernel)

def box30498_14_gram101 : Tree 12 := .split 17 0x54717120215095b7b0a270a250a2a082ba62b76242a682a56475b26576a265a2a072 5 10 (83750976292113) box30498_14_gram102 box30498_14_gram103
private theorem box30498_14_gram101_checked : box30498_14_gram101.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram101_run box30498_14_gram101_left_eq box30498_14_gram101_right_eq box30498_14_gram102_checked box30498_14_gram103_checked

private def box30498_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram100_right.bind (run row30498Orientation.signs 3 0x42a6647576a2))).map Grid.toRows)
private def box30498_14_gram104_run0 : Option (Grid 12) := box30498_14_gram104_run0Rows.map Grid.ofRows
private theorem box30498_14_gram104_run0_eq : (box30498_14_gram100_right.bind (run row30498Orientation.signs 3 0x42a6647576a2)) = box30498_14_gram104_run0 := by decide +kernel

private theorem box30498_14_gram104_run : box30498_14_gram100_right.bind (run row30498Orientation.signs 3 0x42a6647576a2) = box30498_14_gram104_run0 :=
  box30498_14_gram104_run0_eq

private def box30498_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram104_run0 0 0 5 10 (83750976292113) false).map Grid.toRows)
private def box30498_14_gram104_left : Option (Grid 12) := box30498_14_gram104_leftRows.map Grid.ofRows
private theorem box30498_14_gram104_left_eq : splitChild? row30498Orientation.signs box30498_14_gram104_run0 0 0 5 10 (83750976292113) false = box30498_14_gram104_left := by decide +kernel

private def box30498_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram104_run0 0 0 5 10 (83750976292113) true).map Grid.toRows)
private def box30498_14_gram104_right : Option (Grid 12) := box30498_14_gram104_rightRows.map Grid.ofRows
private theorem box30498_14_gram104_right_eq : splitChild? row30498Orientation.signs box30498_14_gram104_run0 0 0 5 10 (83750976292113) true = box30498_14_gram104_right := by decide +kernel

private def box30498_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram104_left.bind (run row30498Orientation.signs 22 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b770a2b7622150b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram105_run0 : Option (Grid 12) := box30498_14_gram105_run0Rows.map Grid.ofRows
private theorem box30498_14_gram105_run0_eq : (box30498_14_gram104_left.bind (run row30498Orientation.signs 22 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b770a2b7622150b26575a265a250a2)) = box30498_14_gram105_run0 := by decide +kernel

private theorem box30498_14_gram105_run : box30498_14_gram104_left.bind (run row30498Orientation.signs 22 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b770a2b7622150b26575a265a250a2) = box30498_14_gram105_run0 :=
  box30498_14_gram105_run0_eq

private def box30498_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram105_run0 0 0 2 10 (-85545196136893) false).map Grid.toRows)
private def box30498_14_gram105_left : Option (Grid 12) := box30498_14_gram105_leftRows.map Grid.ofRows
private theorem box30498_14_gram105_left_eq : splitChild? row30498Orientation.signs box30498_14_gram105_run0 0 0 2 10 (-85545196136893) false = box30498_14_gram105_left := by decide +kernel

private def box30498_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram105_run0 0 0 2 10 (-85545196136893) true).map Grid.toRows)
private def box30498_14_gram105_right : Option (Grid 12) := box30498_14_gram105_rightRows.map Grid.ofRows
private theorem box30498_14_gram105_right_eq : splitChild? row30498Orientation.signs box30498_14_gram105_run0 0 0 2 10 (-85545196136893) true = box30498_14_gram105_right := by decide +kernel

private def box30498_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram105_left.bind (run row30498Orientation.signs 15 0x50a44051504154b7b49774a540a5b76576a275a265a250a2a082a0725471))).map Grid.toRows)
private def box30498_14_gram106_run0 : Option (Grid 12) := box30498_14_gram106_run0Rows.map Grid.ofRows
private theorem box30498_14_gram106_run0_eq : (box30498_14_gram105_left.bind (run row30498Orientation.signs 15 0x50a44051504154b7b49774a540a5b76576a275a265a250a2a082a0725471)) = box30498_14_gram106_run0 := by decide +kernel

private theorem box30498_14_gram106_run : box30498_14_gram105_left.bind (run row30498Orientation.signs 15 0x50a44051504154b7b49774a540a5b76576a275a265a250a2a082a0725471) = box30498_14_gram106_run0 :=
  box30498_14_gram106_run0_eq

def box30498_14_gram106 : Tree 12 := .close 15 0x50a44051504154b7b49774a540a5b76576a275a265a250a2a082a0725471
private theorem box30498_14_gram106_checked : box30498_14_gram106.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram106_run (by decide +kernel)

private def box30498_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram105_right.bind (run row30498Orientation.signs 19 0x821081a521a5a175a1b4807387a2ba62b49774a582a5b475b175b765b26576a275a265a25471))).map Grid.toRows)
private def box30498_14_gram107_run0 : Option (Grid 12) := box30498_14_gram107_run0Rows.map Grid.ofRows
private theorem box30498_14_gram107_run0_eq : (box30498_14_gram105_right.bind (run row30498Orientation.signs 19 0x821081a521a5a175a1b4807387a2ba62b49774a582a5b475b175b765b26576a275a265a25471)) = box30498_14_gram107_run0 := by decide +kernel

private theorem box30498_14_gram107_run : box30498_14_gram105_right.bind (run row30498Orientation.signs 19 0x821081a521a5a175a1b4807387a2ba62b49774a582a5b475b175b765b26576a275a265a25471) = box30498_14_gram107_run0 :=
  box30498_14_gram107_run0_eq

def box30498_14_gram107 : Tree 12 := .close 19 0x821081a521a5a175a1b4807387a2ba62b49774a582a5b475b175b765b26576a275a265a25471
private theorem box30498_14_gram107_checked : box30498_14_gram107.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram107_run (by decide +kernel)

def box30498_14_gram105 : Tree 12 := .split 22 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b770a2b7622150b26575a265a250a2 2 10 (-85545196136893) box30498_14_gram106 box30498_14_gram107
private theorem box30498_14_gram105_checked : box30498_14_gram105.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram105_run box30498_14_gram105_left_eq box30498_14_gram105_right_eq box30498_14_gram106_checked box30498_14_gram107_checked

private def box30498_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram104_right.bind (run row30498Orientation.signs 32 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a1945471712021a5a17591757120549774a521a5a1755471712021a5a975a1752150712095b770a250a2a082b7622150b7a582a5b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram108_run0 : Option (Grid 12) := box30498_14_gram108_run0Rows.map Grid.ofRows
private theorem box30498_14_gram108_run0_eq : (box30498_14_gram104_right.bind (run row30498Orientation.signs 32 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a1945471712021a5a17591757120549774a521a5a1755471712021a5a975a1752150712095b770a250a2a082b7622150b7a582a5b26575a265a250a2)) = box30498_14_gram108_run0 := by decide +kernel

private def box30498_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram108_run0.bind (run row30498Orientation.signs 32 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a5))).map Grid.toRows)
private def box30498_14_gram108_run32 : Option (Grid 12) := box30498_14_gram108_run32Rows.map Grid.ofRows
private theorem box30498_14_gram108_run32_eq : (box30498_14_gram108_run0.bind (run row30498Orientation.signs 32 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a5)) = box30498_14_gram108_run32 := by decide +kernel

private def box30498_14_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram108_run32.bind (run row30498Orientation.signs 12 0x549774a521a5a175a19454717120549774a521a5a1759175))).map Grid.toRows)
private def box30498_14_gram108_run64 : Option (Grid 12) := box30498_14_gram108_run64Rows.map Grid.ofRows
private theorem box30498_14_gram108_run64_eq : (box30498_14_gram108_run32.bind (run row30498Orientation.signs 12 0x549774a521a5a175a19454717120549774a521a5a1759175)) = box30498_14_gram108_run64 := by decide +kernel

private theorem box30498_14_gram108_run : box30498_14_gram104_right.bind (run row30498Orientation.signs 76 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a1945471712021a5a17591757120549774a521a5a1755471712021a5a975a1752150712095b770a250a2a082b7622150b7a582a5b26575a265a250a2) = box30498_14_gram108_run64 :=
  run_from_eq row30498Orientation.signs 32 44 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a1945471712021a5a17591757120549774a521a5a1755471712021a5a975a1752150712095b770a250a2a082b7622150b7a582a5b26575a265a250a2 box30498_14_gram108_run0_eq (run_from_eq row30498Orientation.signs 32 12 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a5 box30498_14_gram108_run32_eq (box30498_14_gram108_run64_eq))

private def box30498_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram108_run64 0 0 2 10 (-85545196136893) false).map Grid.toRows)
private def box30498_14_gram108_left : Option (Grid 12) := box30498_14_gram108_leftRows.map Grid.ofRows
private theorem box30498_14_gram108_left_eq : splitChild? row30498Orientation.signs box30498_14_gram108_run64 0 0 2 10 (-85545196136893) false = box30498_14_gram108_left := by decide +kernel

private def box30498_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram108_run64 0 0 2 10 (-85545196136893) true).map Grid.toRows)
private def box30498_14_gram108_right : Option (Grid 12) := box30498_14_gram108_rightRows.map Grid.ofRows
private theorem box30498_14_gram108_right_eq : splitChild? row30498Orientation.signs box30498_14_gram108_run64 0 0 2 10 (-85545196136893) true = box30498_14_gram108_right := by decide +kernel

private def box30498_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram108_left.bind (run row30498Orientation.signs 32 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a521a5b475b175a175b765b265807387a276a275a265a270a250a2a082a07254717120))).map Grid.toRows)
private def box30498_14_gram109_run0 : Option (Grid 12) := box30498_14_gram109_run0Rows.map Grid.ofRows
private theorem box30498_14_gram109_run0_eq : (box30498_14_gram108_left.bind (run row30498Orientation.signs 32 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a521a5b475b175a175b765b265807387a276a275a265a270a250a2a082a07254717120)) = box30498_14_gram109_run0 := by decide +kernel

private def box30498_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram109_run0.bind (run row30498Orientation.signs 32 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954))).map Grid.toRows)
private def box30498_14_gram109_run32 : Option (Grid 12) := box30498_14_gram109_run32Rows.map Grid.ofRows
private theorem box30498_14_gram109_run32_eq : (box30498_14_gram109_run0.bind (run row30498Orientation.signs 32 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954)) = box30498_14_gram109_run32 := by decide +kernel

private def box30498_14_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram109_run32.bind (run row30498Orientation.signs 4 0xa195a9759175a1b4))).map Grid.toRows)
private def box30498_14_gram109_run64 : Option (Grid 12) := box30498_14_gram109_run64Rows.map Grid.ofRows
private theorem box30498_14_gram109_run64_eq : (box30498_14_gram109_run32.bind (run row30498Orientation.signs 4 0xa195a9759175a1b4)) = box30498_14_gram109_run64 := by decide +kernel

private theorem box30498_14_gram109_run : box30498_14_gram108_left.bind (run row30498Orientation.signs 68 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a521a5b475b175a175b765b265807387a276a275a265a270a250a2a082a07254717120) = box30498_14_gram109_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a521a5b475b175a175b765b265807387a276a275a265a270a250a2a082a07254717120 box30498_14_gram109_run0_eq (run_from_eq row30498Orientation.signs 32 4 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954 box30498_14_gram109_run32_eq (box30498_14_gram109_run64_eq))

def box30498_14_gram109 : Tree 12 := .close 68 0xa195a9759175a1b4719495749174a95497549783984274b1b4715471425121802150712092ba95b754b791b792a7b49797a584a574a592a542a581a571a5a975b475b175a1b4a954807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a521a5b475b175a175b765b265807387a276a275a265a270a250a2a082a07254717120
private theorem box30498_14_gram109_checked : box30498_14_gram109.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram109_run (by decide +kernel)

private def box30498_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram108_right.bind (run row30498Orientation.signs 32 0x504150214021218040ba54b7b49774a542a581a521a5b475a1b497838073984292a7b497549797a584a574a592a542a5b475b175a954b762b05254714051712092ba95b754b7b49792b687a574a582a521a5b475a175b765b26587a276a275a265a270a2ba62))).map Grid.toRows)
private def box30498_14_gram110_run0 : Option (Grid 12) := box30498_14_gram110_run0Rows.map Grid.ofRows
private theorem box30498_14_gram110_run0_eq : (box30498_14_gram108_right.bind (run row30498Orientation.signs 32 0x504150214021218040ba54b7b49774a542a581a521a5b475a1b497838073984292a7b497549797a584a574a592a542a5b475b175a954b762b05254714051712092ba95b754b7b49792b687a574a582a521a5b475a175b765b26587a276a275a265a270a2ba62)) = box30498_14_gram110_run0 := by decide +kernel

private def box30498_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram110_run0.bind (run row30498Orientation.signs 19 0x504150214021218040ba54b7b49774a542a581a521a5b475a1b497838073984292a7b4975497))).map Grid.toRows)
private def box30498_14_gram110_run32 : Option (Grid 12) := box30498_14_gram110_run32Rows.map Grid.ofRows
private theorem box30498_14_gram110_run32_eq : (box30498_14_gram110_run0.bind (run row30498Orientation.signs 19 0x504150214021218040ba54b7b49774a542a581a521a5b475a1b497838073984292a7b4975497)) = box30498_14_gram110_run32 := by decide +kernel

private theorem box30498_14_gram110_run : box30498_14_gram108_right.bind (run row30498Orientation.signs 51 0x504150214021218040ba54b7b49774a542a581a521a5b475a1b497838073984292a7b497549797a584a574a592a542a5b475b175a954b762b05254714051712092ba95b754b7b49792b687a574a582a521a5b475a175b765b26587a276a275a265a270a2ba62) = box30498_14_gram110_run32 :=
  run_from_eq row30498Orientation.signs 32 19 0x504150214021218040ba54b7b49774a542a581a521a5b475a1b497838073984292a7b497549797a584a574a592a542a5b475b175a954b762b05254714051712092ba95b754b7b49792b687a574a582a521a5b475a175b765b26587a276a275a265a270a2ba62 box30498_14_gram110_run0_eq (box30498_14_gram110_run32_eq)

def box30498_14_gram110 : Tree 12 := .close 51 0x504150214021218040ba54b7b49774a542a581a521a5b475a1b497838073984292a7b497549797a584a574a592a542a5b475b175a954b762b05254714051712092ba95b754b7b49792b687a574a582a521a5b475a175b765b26587a276a275a265a270a2ba62
private theorem box30498_14_gram110_checked : box30498_14_gram110.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram110_run (by decide +kernel)

def box30498_14_gram108 : Tree 12 := .split 76 0x549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a19454717120549774a521a5a175917554717120549774a521a5a175a1945471712021a5a17591757120549774a521a5a1755471712021a5a975a1752150712095b770a250a2a082b7622150b7a582a5b26575a265a250a2 2 10 (-85545196136893) box30498_14_gram109 box30498_14_gram110
private theorem box30498_14_gram108_checked : box30498_14_gram108.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram104_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram108_run box30498_14_gram108_left_eq box30498_14_gram108_right_eq box30498_14_gram109_checked box30498_14_gram110_checked

def box30498_14_gram104 : Tree 12 := .split 3 0x42a6647576a2 5 10 (83750976292113) box30498_14_gram105 box30498_14_gram108
private theorem box30498_14_gram104_checked : box30498_14_gram104.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram104_run box30498_14_gram104_left_eq box30498_14_gram104_right_eq box30498_14_gram105_checked box30498_14_gram108_checked

def box30498_14_gram100 : Tree 12 := .split 9 0x54717120215070a250a2a082b7a575a265a0 2 10 (-88248378702521) box30498_14_gram101 box30498_14_gram104
theorem box30498_14_gram100_checked : box30498_14_gram100.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram100_run box30498_14_gram100_left_eq box30498_14_gram100_right_eq box30498_14_gram101_checked box30498_14_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
