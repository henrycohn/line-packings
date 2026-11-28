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
private def box30498_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram41_right.bind (run row30498Orientation.signs 3 0xb2a5a38232a0))).map Grid.toRows)
private def box30498_14_gram51_run0 : Option (Grid 12) := box30498_14_gram51_run0Rows.map Grid.ofRows
private theorem box30498_14_gram51_run0_eq : (box30498_14_gram41_right.bind (run row30498Orientation.signs 3 0xb2a5a38232a0)) = box30498_14_gram51_run0 := by decide +kernel

private theorem box30498_14_gram51_run : box30498_14_gram41_right.bind (run row30498Orientation.signs 3 0xb2a5a38232a0) = box30498_14_gram51_run0 :=
  box30498_14_gram51_run0_eq

private def box30498_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram51_run0 0 0 2 10 (-104467474096287) false).map Grid.toRows)
private def box30498_14_gram51_left : Option (Grid 12) := box30498_14_gram51_leftRows.map Grid.ofRows
private theorem box30498_14_gram51_left_eq : splitChild? row30498Orientation.signs box30498_14_gram51_run0 0 0 2 10 (-104467474096287) false = box30498_14_gram51_left := by decide +kernel

private def box30498_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram51_run0 0 0 2 10 (-104467474096287) true).map Grid.toRows)
private def box30498_14_gram51_right : Option (Grid 12) := box30498_14_gram51_rightRows.map Grid.ofRows
private theorem box30498_14_gram51_right_eq : splitChild? row30498Orientation.signs box30498_14_gram51_run0 0 0 2 10 (-104467474096287) true = box30498_14_gram51_right := by decide +kernel

private def box30498_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram51_left.bind (run row30498Orientation.signs 10 0x703232a0a38032a780a2a382a082a07282a032a0))).map Grid.toRows)
private def box30498_14_gram52_run0 : Option (Grid 12) := box30498_14_gram52_run0Rows.map Grid.ofRows
private theorem box30498_14_gram52_run0_eq : (box30498_14_gram51_left.bind (run row30498Orientation.signs 10 0x703232a0a38032a780a2a382a082a07282a032a0)) = box30498_14_gram52_run0 := by decide +kernel

private theorem box30498_14_gram52_run : box30498_14_gram51_left.bind (run row30498Orientation.signs 10 0x703232a0a38032a780a2a382a082a07282a032a0) = box30498_14_gram52_run0 :=
  box30498_14_gram52_run0_eq

def box30498_14_gram52 : Tree 12 := .close 10 0x703232a0a38032a780a2a382a082a07282a032a0
private theorem box30498_14_gram52_checked : box30498_14_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram52_run (by decide +kernel)

private def box30498_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram51_right.bind (run row30498Orientation.signs 8 0xb8608762b05250a876a280a250a2a072))).map Grid.toRows)
private def box30498_14_gram53_run0 : Option (Grid 12) := box30498_14_gram53_run0Rows.map Grid.ofRows
private theorem box30498_14_gram53_run0_eq : (box30498_14_gram51_right.bind (run row30498Orientation.signs 8 0xb8608762b05250a876a280a250a2a072)) = box30498_14_gram53_run0 := by decide +kernel

private theorem box30498_14_gram53_run : box30498_14_gram51_right.bind (run row30498Orientation.signs 8 0xb8608762b05250a876a280a250a2a072) = box30498_14_gram53_run0 :=
  box30498_14_gram53_run0_eq

private def box30498_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram53_run0 0 0 5 10 (87979638910067) false).map Grid.toRows)
private def box30498_14_gram53_left : Option (Grid 12) := box30498_14_gram53_leftRows.map Grid.ofRows
private theorem box30498_14_gram53_left_eq : splitChild? row30498Orientation.signs box30498_14_gram53_run0 0 0 5 10 (87979638910067) false = box30498_14_gram53_left := by decide +kernel

private def box30498_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram53_run0 0 0 5 10 (87979638910067) true).map Grid.toRows)
private def box30498_14_gram53_right : Option (Grid 12) := box30498_14_gram53_rightRows.map Grid.ofRows
private theorem box30498_14_gram53_right_eq : splitChild? row30498Orientation.signs box30498_14_gram53_run0 0 0 5 10 (87979638910067) true = box30498_14_gram53_right := by decide +kernel

private def box30498_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram53_left.bind (run row30498Orientation.signs 11 0x64755471712075a265a270a2a382a08265a032a02150))).map Grid.toRows)
private def box30498_14_gram54_run0 : Option (Grid 12) := box30498_14_gram54_run0Rows.map Grid.ofRows
private theorem box30498_14_gram54_run0_eq : (box30498_14_gram53_left.bind (run row30498Orientation.signs 11 0x64755471712075a265a270a2a382a08265a032a02150)) = box30498_14_gram54_run0 := by decide +kernel

private theorem box30498_14_gram54_run : box30498_14_gram53_left.bind (run row30498Orientation.signs 11 0x64755471712075a265a270a2a382a08265a032a02150) = box30498_14_gram54_run0 :=
  box30498_14_gram54_run0_eq

private def box30498_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram54_run0 0 0 2 10 (-99061108965032) false).map Grid.toRows)
private def box30498_14_gram54_left : Option (Grid 12) := box30498_14_gram54_leftRows.map Grid.ofRows
private theorem box30498_14_gram54_left_eq : splitChild? row30498Orientation.signs box30498_14_gram54_run0 0 0 2 10 (-99061108965032) false = box30498_14_gram54_left := by decide +kernel

private def box30498_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram54_run0 0 0 2 10 (-99061108965032) true).map Grid.toRows)
private def box30498_14_gram54_right : Option (Grid 12) := box30498_14_gram54_rightRows.map Grid.ofRows
private theorem box30498_14_gram54_right_eq : splitChild? row30498Orientation.signs box30498_14_gram54_run0 0 0 2 10 (-99061108965032) true = box30498_14_gram54_right := by decide +kernel

private def box30498_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram54_left.bind (run row30498Orientation.signs 8 0x703232a032a7a38232a0a382a07232a0))).map Grid.toRows)
private def box30498_14_gram55_run0 : Option (Grid 12) := box30498_14_gram55_run0Rows.map Grid.ofRows
private theorem box30498_14_gram55_run0_eq : (box30498_14_gram54_left.bind (run row30498Orientation.signs 8 0x703232a032a7a38232a0a382a07232a0)) = box30498_14_gram55_run0 := by decide +kernel

private theorem box30498_14_gram55_run : box30498_14_gram54_left.bind (run row30498Orientation.signs 8 0x703232a032a7a38232a0a382a07232a0) = box30498_14_gram55_run0 :=
  box30498_14_gram55_run0_eq

def box30498_14_gram55 : Tree 12 := .close 8 0x703232a032a7a38232a0a382a07232a0
private theorem box30498_14_gram55_checked : box30498_14_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram55_run (by decide +kernel)

private def box30498_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram54_right.bind (run row30498Orientation.signs 32 0xa082b052215050a863a732a7806370a2a3826382a082608232a063a78063a382a082608232a0a32063a732a78063a382638232a0a32063a732a7a38232a0a32032a7a38232a0a382a08260826072b76232a042a682a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_14_gram56_run0 : Option (Grid 12) := box30498_14_gram56_run0Rows.map Grid.ofRows
private theorem box30498_14_gram56_run0_eq : (box30498_14_gram54_right.bind (run row30498Orientation.signs 32 0xa082b052215050a863a732a7806370a2a3826382a082608232a063a78063a382a082608232a0a32063a732a78063a382638232a0a32063a732a7a38232a0a32032a7a38232a0a382a08260826072b76232a042a682a5b26576a265a250a2a072)) = box30498_14_gram56_run0 := by decide +kernel

private def box30498_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram56_run0.bind (run row30498Orientation.signs 16 0xa082b052215050a863a732a7806370a2a3826382a082608232a063a78063a382))).map Grid.toRows)
private def box30498_14_gram56_run32 : Option (Grid 12) := box30498_14_gram56_run32Rows.map Grid.ofRows
private theorem box30498_14_gram56_run32_eq : (box30498_14_gram56_run0.bind (run row30498Orientation.signs 16 0xa082b052215050a863a732a7806370a2a3826382a082608232a063a78063a382)) = box30498_14_gram56_run32 := by decide +kernel

private theorem box30498_14_gram56_run : box30498_14_gram54_right.bind (run row30498Orientation.signs 48 0xa082b052215050a863a732a7806370a2a3826382a082608232a063a78063a382a082608232a0a32063a732a78063a382638232a0a32063a732a7a38232a0a32032a7a38232a0a382a08260826072b76232a042a682a5b26576a265a250a2a072) = box30498_14_gram56_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0xa082b052215050a863a732a7806370a2a3826382a082608232a063a78063a382a082608232a0a32063a732a78063a382638232a0a32063a732a7a38232a0a32032a7a38232a0a382a08260826072b76232a042a682a5b26576a265a250a2a072 box30498_14_gram56_run0_eq (box30498_14_gram56_run32_eq)

private def box30498_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram56_run32 0 0 5 10 (83750976292113) false).map Grid.toRows)
private def box30498_14_gram56_left : Option (Grid 12) := box30498_14_gram56_leftRows.map Grid.ofRows
private theorem box30498_14_gram56_left_eq : splitChild? row30498Orientation.signs box30498_14_gram56_run32 0 0 5 10 (83750976292113) false = box30498_14_gram56_left := by decide +kernel

private def box30498_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram56_run32 0 0 5 10 (83750976292113) true).map Grid.toRows)
private def box30498_14_gram56_right : Option (Grid 12) := box30498_14_gram56_rightRows.map Grid.ofRows
private theorem box30498_14_gram56_right_eq : splitChild? row30498Orientation.signs box30498_14_gram56_run32 0 0 5 10 (83750976292113) true = box30498_14_gram56_right := by decide +kernel

private def box30498_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram56_left.bind (run row30498Orientation.signs 32 0xb975b79475949574978398425471712095b792a797a584a574a592a542a571a521a5a175a1b4a954b762b4715471712092ba95b754b792a7b497b7a587a574a582a521a5a975b175a175b765b26575a265a25471a1b0ba607120))).map Grid.toRows)
private def box30498_14_gram57_run0 : Option (Grid 12) := box30498_14_gram57_run0Rows.map Grid.ofRows
private theorem box30498_14_gram57_run0_eq : (box30498_14_gram56_left.bind (run row30498Orientation.signs 32 0xb975b79475949574978398425471712095b792a797a584a574a592a542a571a521a5a175a1b4a954b762b4715471712092ba95b754b792a7b497b7a587a574a582a521a5a975b175a175b765b26575a265a25471a1b0ba607120)) = box30498_14_gram57_run0 := by decide +kernel

private def box30498_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram57_run0.bind (run row30498Orientation.signs 13 0xb975b79475949574978398425471712095b792a797a584a574a5))).map Grid.toRows)
private def box30498_14_gram57_run32 : Option (Grid 12) := box30498_14_gram57_run32Rows.map Grid.ofRows
private theorem box30498_14_gram57_run32_eq : (box30498_14_gram57_run0.bind (run row30498Orientation.signs 13 0xb975b79475949574978398425471712095b792a797a584a574a5)) = box30498_14_gram57_run32 := by decide +kernel

private theorem box30498_14_gram57_run : box30498_14_gram56_left.bind (run row30498Orientation.signs 45 0xb975b79475949574978398425471712095b792a797a584a574a592a542a571a521a5a175a1b4a954b762b4715471712092ba95b754b792a7b497b7a587a574a582a521a5a975b175a175b765b26575a265a25471a1b0ba607120) = box30498_14_gram57_run32 :=
  run_from_eq row30498Orientation.signs 32 13 0xb975b79475949574978398425471712095b792a797a584a574a592a542a571a521a5a175a1b4a954b762b4715471712092ba95b754b792a7b497b7a587a574a582a521a5a975b175a175b765b26575a265a25471a1b0ba607120 box30498_14_gram57_run0_eq (box30498_14_gram57_run32_eq)

def box30498_14_gram57 : Tree 12 := .close 45 0xb975b79475949574978398425471712095b792a797a584a574a592a542a571a521a5a175a1b4a954b762b4715471712092ba95b754b792a7b497b7a587a574a582a521a5a975b175a175b765b26575a265a25471a1b0ba607120
private theorem box30498_14_gram57_checked : box30498_14_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram57_run (by decide +kernel)

private def box30498_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram56_right.bind (run row30498Orientation.signs 32 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a320712053a850a895b791b732a7b7a587a574a5b2a582a542a521a5b0a5b175a175b765b265b065806375a265a254a270a250a2a38263825471a1b032a0ba60a3207120))).map Grid.toRows)
private def box30498_14_gram58_run0 : Option (Grid 12) := box30498_14_gram58_run0Rows.map Grid.ofRows
private theorem box30498_14_gram58_run0_eq : (box30498_14_gram56_right.bind (run row30498Orientation.signs 32 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a320712053a850a895b791b732a7b7a587a574a5b2a582a542a521a5b0a5b175a175b765b265b065806375a265a254a270a250a2a38263825471a1b032a0ba60a3207120)) = box30498_14_gram58_run0 := by decide +kernel

private def box30498_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram58_run0.bind (run row30498Orientation.signs 32 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a3207120))).map Grid.toRows)
private def box30498_14_gram58_run32 : Option (Grid 12) := box30498_14_gram58_run32Rows.map Grid.ofRows
private theorem box30498_14_gram58_run32_eq : (box30498_14_gram58_run0.bind (run row30498Orientation.signs 32 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a3207120)) = box30498_14_gram58_run32 := by decide +kernel

private def box30498_14_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram58_run32.bind (run row30498Orientation.signs 26 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba))).map Grid.toRows)
private def box30498_14_gram58_run64 : Option (Grid 12) := box30498_14_gram58_run64Rows.map Grid.ofRows
private theorem box30498_14_gram58_run64_eq : (box30498_14_gram58_run32.bind (run row30498Orientation.signs 26 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba)) = box30498_14_gram58_run64 := by decide +kernel

private theorem box30498_14_gram58_run : box30498_14_gram56_right.bind (run row30498Orientation.signs 90 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a320712053a850a895b791b732a7b7a587a574a5b2a582a542a521a5b0a5b175a175b765b265b065806375a265a254a270a250a2a38263825471a1b032a0ba60a3207120) = box30498_14_gram58_run64 :=
  run_from_eq row30498Orientation.signs 32 58 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a320712053a850a895b791b732a7b7a587a574a5b2a582a542a521a5b0a5b175a175b765b265b065806375a265a254a270a250a2a38263825471a1b032a0ba60a3207120 box30498_14_gram58_run0_eq (run_from_eq row30498Orientation.signs 32 26 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a3207120 box30498_14_gram58_run32_eq (box30498_14_gram58_run64_eq))

def box30498_14_gram58 : Tree 12 := .close 90 0x94b1b471b741712074ba74b9b7a991b7b49797a521a5a975b475b175a175a1b49174a9549783714398425471ba603160712092ba43b995b7b3a792a7b49784a574a5b3a543a592a542a521a5b475b175617561a4a194a954a95364a270a2a382a0826082b762b052547132a0ba602150a320712053a850a895b791b732a7b7a587a574a5b2a582a542a521a5b0a5b175a175b765b265b065806375a265a254a270a250a2a38263825471a1b032a0ba60a3207120
private theorem box30498_14_gram58_checked : box30498_14_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram58_run (by decide +kernel)

def box30498_14_gram56 : Tree 12 := .split 48 0xa082b052215050a863a732a7806370a2a3826382a082608232a063a78063a382a082608232a0a32063a732a78063a382638232a0a32063a732a7a38232a0a32032a7a38232a0a382a08260826072b76232a042a682a5b26576a265a250a2a072 5 10 (83750976292113) box30498_14_gram57 box30498_14_gram58
private theorem box30498_14_gram56_checked : box30498_14_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram56_run box30498_14_gram56_left_eq box30498_14_gram56_right_eq box30498_14_gram57_checked box30498_14_gram58_checked

def box30498_14_gram54 : Tree 12 := .split 11 0x64755471712075a265a270a2a382a08265a032a02150 2 10 (-99061108965032) box30498_14_gram55 box30498_14_gram56
private theorem box30498_14_gram54_checked : box30498_14_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram54_run box30498_14_gram54_left_eq box30498_14_gram54_right_eq box30498_14_gram55_checked box30498_14_gram56_checked

private def box30498_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram53_right.bind (run row30498Orientation.signs 32 0x806363a732a742a5a38263826082547171b032a0a320712032a7a38282a032a042a66475b175a382b762b052547171b032a02150712050a8b7a5b2a5a97565a270a250a2a382a08282a032a02150))).map Grid.toRows)
private def box30498_14_gram59_run0 : Option (Grid 12) := box30498_14_gram59_run0Rows.map Grid.ofRows
private theorem box30498_14_gram59_run0_eq : (box30498_14_gram53_right.bind (run row30498Orientation.signs 32 0x806363a732a742a5a38263826082547171b032a0a320712032a7a38282a032a042a66475b175a382b762b052547171b032a02150712050a8b7a5b2a5a97565a270a250a2a382a08282a032a02150)) = box30498_14_gram59_run0 := by decide +kernel

private def box30498_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram59_run0.bind (run row30498Orientation.signs 7 0x806363a732a742a5a38263826082))).map Grid.toRows)
private def box30498_14_gram59_run32 : Option (Grid 12) := box30498_14_gram59_run32Rows.map Grid.ofRows
private theorem box30498_14_gram59_run32_eq : (box30498_14_gram59_run0.bind (run row30498Orientation.signs 7 0x806363a732a742a5a38263826082)) = box30498_14_gram59_run32 := by decide +kernel

private theorem box30498_14_gram59_run : box30498_14_gram53_right.bind (run row30498Orientation.signs 39 0x806363a732a742a5a38263826082547171b032a0a320712032a7a38282a032a042a66475b175a382b762b052547171b032a02150712050a8b7a5b2a5a97565a270a250a2a382a08282a032a02150) = box30498_14_gram59_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x806363a732a742a5a38263826082547171b032a0a320712032a7a38282a032a042a66475b175a382b762b052547171b032a02150712050a8b7a5b2a5a97565a270a250a2a382a08282a032a02150 box30498_14_gram59_run0_eq (box30498_14_gram59_run32_eq)

private def box30498_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram59_run32 0 0 2 10 (-99061108965032) false).map Grid.toRows)
private def box30498_14_gram59_left : Option (Grid 12) := box30498_14_gram59_leftRows.map Grid.ofRows
private theorem box30498_14_gram59_left_eq : splitChild? row30498Orientation.signs box30498_14_gram59_run32 0 0 2 10 (-99061108965032) false = box30498_14_gram59_left := by decide +kernel

private def box30498_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram59_run32 0 0 2 10 (-99061108965032) true).map Grid.toRows)
private def box30498_14_gram59_right : Option (Grid 12) := box30498_14_gram59_rightRows.map Grid.ofRows
private theorem box30498_14_gram59_right_eq : splitChild? row30498Orientation.signs box30498_14_gram59_run32 0 0 2 10 (-99061108965032) true = box30498_14_gram59_right := by decide +kernel

private def box30498_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram59_left.bind (run row30498Orientation.signs 6 0x504140a654a260a250a2a072))).map Grid.toRows)
private def box30498_14_gram60_run0 : Option (Grid 12) := box30498_14_gram60_run0Rows.map Grid.ofRows
private theorem box30498_14_gram60_run0_eq : (box30498_14_gram59_left.bind (run row30498Orientation.signs 6 0x504140a654a260a250a2a072)) = box30498_14_gram60_run0 := by decide +kernel

private theorem box30498_14_gram60_run : box30498_14_gram59_left.bind (run row30498Orientation.signs 6 0x504140a654a260a250a2a072) = box30498_14_gram60_run0 :=
  box30498_14_gram60_run0_eq

def box30498_14_gram60 : Tree 12 := .close 6 0x504140a654a260a250a2a072
private theorem box30498_14_gram60_checked : box30498_14_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram60_run (by decide +kernel)

private def box30498_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram59_right.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320712095b763a732a740a6b175806384a254a270a2a3826382a08260826072b762b052405182a032a02150a32050a863a742a676a275a264a254a280a250a2a072))).map Grid.toRows)
private def box30498_14_gram61_run0 : Option (Grid 12) := box30498_14_gram61_run0Rows.map Grid.ofRows
private theorem box30498_14_gram61_run0_eq : (box30498_14_gram59_right.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320712095b763a732a740a6b175806384a254a270a2a3826382a08260826072b762b052405182a032a02150a32050a863a742a676a275a264a254a280a250a2a072)) = box30498_14_gram61_run0 := by decide +kernel

private def box30498_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram61_run0.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320))).map Grid.toRows)
private def box30498_14_gram61_run32 : Option (Grid 12) := box30498_14_gram61_run32Rows.map Grid.ofRows
private theorem box30498_14_gram61_run32_eq : (box30498_14_gram61_run0.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320)) = box30498_14_gram61_run32 := by decide +kernel

private def box30498_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram61_run32.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a0))).map Grid.toRows)
private def box30498_14_gram61_run64 : Option (Grid 12) := box30498_14_gram61_run64Rows.map Grid.ofRows
private theorem box30498_14_gram61_run64_eq : (box30498_14_gram61_run32.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a0)) = box30498_14_gram61_run64 := by decide +kernel

private def box30498_14_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram61_run64.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a320))).map Grid.toRows)
private def box30498_14_gram61_run96 : Option (Grid 12) := box30498_14_gram61_run96Rows.map Grid.ofRows
private theorem box30498_14_gram61_run96_eq : (box30498_14_gram61_run64.bind (run row30498Orientation.signs 32 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a320)) = box30498_14_gram61_run96 := by decide +kernel

private def box30498_14_gram61_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram61_run96.bind (run row30498Orientation.signs 29 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b175))).map Grid.toRows)
private def box30498_14_gram61_run128 : Option (Grid 12) := box30498_14_gram61_run128Rows.map Grid.ofRows
private theorem box30498_14_gram61_run128_eq : (box30498_14_gram61_run96.bind (run row30498Orientation.signs 29 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b175)) = box30498_14_gram61_run128 := by decide +kernel

private theorem box30498_14_gram61_run : box30498_14_gram59_right.bind (run row30498Orientation.signs 157 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320712095b763a732a740a6b175806384a254a270a2a3826382a08260826072b762b052405182a032a02150a32050a863a742a676a275a264a254a280a250a2a072) = box30498_14_gram61_run128 :=
  run_from_eq row30498Orientation.signs 32 125 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320712095b763a732a740a6b175806384a254a270a2a3826382a08260826072b762b052405182a032a02150a32050a863a742a676a275a264a254a280a250a2a072 box30498_14_gram61_run0_eq (run_from_eq row30498Orientation.signs 32 93 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320 box30498_14_gram61_run32_eq (run_from_eq row30498Orientation.signs 32 61 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a0 box30498_14_gram61_run64_eq (run_from_eq row30498Orientation.signs 32 29 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a320 box30498_14_gram61_run96_eq (box30498_14_gram61_run128_eq))))

def box30498_14_gram61 : Tree 12 := .close 157 0xb74171b9b7a9a9b7b497b175b7949174a95497838743714387a274a298425471b76182a0ba607430712043b995b792a784a543a542a5b485b17561a49574a9549254a154978380637143214387a274a243a270a2a3826382a0826082b05298425471b761b361b0615041a1b064a082a032a0ba6021503140a3207120312092ba43b953a8b3a763a792a732a740a6b8a584a574a543a542a5b485b17561a4a9549254a154806374a270a2a3826382a0826082b0525041a1b084a064a082a042a032a0ba6021502140a3207120541053a863a732a740a6b8a5b175806370a2a3826382a0826082b0524051504171b064a082a032a0ba602140a320712095b763a732a740a6b175806384a254a270a2a3826382a08260826072b762b052405182a032a02150a32050a863a742a676a275a264a254a280a250a2a072
private theorem box30498_14_gram61_checked : box30498_14_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram61_run (by decide +kernel)

def box30498_14_gram59 : Tree 12 := .split 39 0x806363a732a742a5a38263826082547171b032a0a320712032a7a38282a032a042a66475b175a382b762b052547171b032a02150712050a8b7a5b2a5a97565a270a250a2a382a08282a032a02150 2 10 (-99061108965032) box30498_14_gram60 box30498_14_gram61
private theorem box30498_14_gram59_checked : box30498_14_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram59_run box30498_14_gram59_left_eq box30498_14_gram59_right_eq box30498_14_gram60_checked box30498_14_gram61_checked

def box30498_14_gram53 : Tree 12 := .split 8 0xb8608762b05250a876a280a250a2a072 5 10 (87979638910067) box30498_14_gram54 box30498_14_gram59
private theorem box30498_14_gram53_checked : box30498_14_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram53_run box30498_14_gram53_left_eq box30498_14_gram53_right_eq box30498_14_gram54_checked box30498_14_gram59_checked

def box30498_14_gram51 : Tree 12 := .split 3 0xb2a5a38232a0 2 10 (-104467474096287) box30498_14_gram52 box30498_14_gram53
theorem box30498_14_gram51_checked : box30498_14_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram51_run box30498_14_gram51_left_eq box30498_14_gram51_right_eq box30498_14_gram52_checked box30498_14_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
