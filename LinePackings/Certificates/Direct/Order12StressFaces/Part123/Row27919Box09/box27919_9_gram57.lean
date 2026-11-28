module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram45_right.bind (run row27919Orientation.signs 3 0x854143755471))).map Grid.toRows)
private def box27919_9_gram57_run0 : Option (Grid 12) := box27919_9_gram57_run0Rows.map Grid.ofRows
private theorem box27919_9_gram57_run0_eq : (box27919_9_gram45_right.bind (run row27919Orientation.signs 3 0x854143755471)) = box27919_9_gram57_run0 := by decide +kernel

private theorem box27919_9_gram57_run : box27919_9_gram45_right.bind (run row27919Orientation.signs 3 0x854143755471) = box27919_9_gram57_run0 :=
  box27919_9_gram57_run0_eq

private def box27919_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram57_run0 0 0 3 7 (57848313489274) false).map Grid.toRows)
private def box27919_9_gram57_left : Option (Grid 12) := box27919_9_gram57_leftRows.map Grid.ofRows
private theorem box27919_9_gram57_left_eq : splitChild? row27919Orientation.signs box27919_9_gram57_run0 0 0 3 7 (57848313489274) false = box27919_9_gram57_left := by decide +kernel

private def box27919_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram57_run0 0 0 3 7 (57848313489274) true).map Grid.toRows)
private def box27919_9_gram57_right : Option (Grid 12) := box27919_9_gram57_rightRows.map Grid.ofRows
private theorem box27919_9_gram57_right_eq : splitChild? row27919Orientation.signs box27919_9_gram57_run0 0 0 3 7 (57848313489274) true = box27919_9_gram57_right := by decide +kernel

private def box27919_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram57_left.bind (run row27919Orientation.signs 4 0x8541947581739753))).map Grid.toRows)
private def box27919_9_gram58_run0 : Option (Grid 12) := box27919_9_gram58_run0Rows.map Grid.ofRows
private theorem box27919_9_gram58_run0_eq : (box27919_9_gram57_left.bind (run row27919Orientation.signs 4 0x8541947581739753)) = box27919_9_gram58_run0 := by decide +kernel

private theorem box27919_9_gram58_run : box27919_9_gram57_left.bind (run row27919Orientation.signs 4 0x8541947581739753) = box27919_9_gram58_run0 :=
  box27919_9_gram58_run0_eq

private def box27919_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram58_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27919_9_gram58_left : Option (Grid 12) := box27919_9_gram58_leftRows.map Grid.ofRows
private theorem box27919_9_gram58_left_eq : splitChild? row27919Orientation.signs box27919_9_gram58_run0 0 0 1 7 (-80539250930689) false = box27919_9_gram58_left := by decide +kernel

private def box27919_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram58_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27919_9_gram58_right : Option (Grid 12) := box27919_9_gram58_rightRows.map Grid.ofRows
private theorem box27919_9_gram58_right_eq : splitChild? row27919Orientation.signs box27919_9_gram58_run0 0 0 1 7 (-80539250930689) true = box27919_9_gram58_right := by decide +kernel

private def box27919_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram58_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_9_gram59_run0 : Option (Grid 12) := box27919_9_gram59_run0Rows.map Grid.ofRows
private theorem box27919_9_gram59_run0_eq : (box27919_9_gram58_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_9_gram59_run0 := by decide +kernel

private theorem box27919_9_gram59_run : box27919_9_gram58_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_9_gram59_run0 :=
  box27919_9_gram59_run0_eq

private def box27919_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram59_run0 0 0 3 7 (52093162384714) false).map Grid.toRows)
private def box27919_9_gram59_left : Option (Grid 12) := box27919_9_gram59_leftRows.map Grid.ofRows
private theorem box27919_9_gram59_left_eq : splitChild? row27919Orientation.signs box27919_9_gram59_run0 0 0 3 7 (52093162384714) false = box27919_9_gram59_left := by decide +kernel

private def box27919_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram59_run0 0 0 3 7 (52093162384714) true).map Grid.toRows)
private def box27919_9_gram59_right : Option (Grid 12) := box27919_9_gram59_rightRows.map Grid.ofRows
private theorem box27919_9_gram59_right_eq : splitChild? row27919Orientation.signs box27919_9_gram59_run0 0 0 3 7 (52093162384714) true = box27919_9_gram59_right := by decide +kernel

private def box27919_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram59_left.bind (run row27919Orientation.signs 27 0x321032a521a5a395a574a174a754a793a593a352a574a793a593a253a352a574a791a194527391732173975394535341327043717031))).map Grid.toRows)
private def box27919_9_gram60_run0 : Option (Grid 12) := box27919_9_gram60_run0Rows.map Grid.ofRows
private theorem box27919_9_gram60_run0_eq : (box27919_9_gram59_left.bind (run row27919Orientation.signs 27 0x321032a521a5a395a574a174a754a793a593a352a574a793a593a253a352a574a791a194527391732173975394535341327043717031)) = box27919_9_gram60_run0 := by decide +kernel

private theorem box27919_9_gram60_run : box27919_9_gram59_left.bind (run row27919Orientation.signs 27 0x321032a521a5a395a574a174a754a793a593a352a574a793a593a253a352a574a791a194527391732173975394535341327043717031) = box27919_9_gram60_run0 :=
  box27919_9_gram60_run0_eq

def box27919_9_gram60 : Tree 12 := .close 27 0x321032a521a5a395a574a174a754a793a593a352a574a793a593a253a352a574a791a194527391732173975394535341327043717031
private theorem box27919_9_gram60_checked : box27919_9_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram60_run (by decide +kernel)

private def box27919_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram59_right.bind (run row27919Orientation.signs 10 0x92b6b253b387b785857321735341327043717031))).map Grid.toRows)
private def box27919_9_gram61_run0 : Option (Grid 12) := box27919_9_gram61_run0Rows.map Grid.ofRows
private theorem box27919_9_gram61_run0_eq : (box27919_9_gram59_right.bind (run row27919Orientation.signs 10 0x92b6b253b387b785857321735341327043717031)) = box27919_9_gram61_run0 := by decide +kernel

private theorem box27919_9_gram61_run : box27919_9_gram59_right.bind (run row27919Orientation.signs 10 0x92b6b253b387b785857321735341327043717031) = box27919_9_gram61_run0 :=
  box27919_9_gram61_run0_eq

private def box27919_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram61_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27919_9_gram61_left : Option (Grid 12) := box27919_9_gram61_leftRows.map Grid.ofRows
private theorem box27919_9_gram61_left_eq : splitChild? row27919Orientation.signs box27919_9_gram61_run0 0 0 1 7 (-86261435337567) false = box27919_9_gram61_left := by decide +kernel

private def box27919_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram61_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27919_9_gram61_right : Option (Grid 12) := box27919_9_gram61_rightRows.map Grid.ofRows
private theorem box27919_9_gram61_right_eq : splitChild? row27919Orientation.signs box27919_9_gram61_run0 0 0 1 7 (-86261435337567) true = box27919_9_gram61_right := by decide +kernel

private def box27919_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram61_left.bind (run row27919Orientation.signs 16 0x52a9a574a2749253a79142313270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram62_run0 : Option (Grid 12) := box27919_9_gram62_run0Rows.map Grid.ofRows
private theorem box27919_9_gram62_run0_eq : (box27919_9_gram61_left.bind (run row27919Orientation.signs 16 0x52a9a574a2749253a79142313270a19452739173975394535471537143717031)) = box27919_9_gram62_run0 := by decide +kernel

private theorem box27919_9_gram62_run : box27919_9_gram61_left.bind (run row27919Orientation.signs 16 0x52a9a574a2749253a79142313270a19452739173975394535471537143717031) = box27919_9_gram62_run0 :=
  box27919_9_gram62_run0_eq

def box27919_9_gram62 : Tree 12 := .close 16 0x52a9a574a2749253a79142313270a19452739173975394535471537143717031
private theorem box27919_9_gram62_checked : box27919_9_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram62_run (by decide +kernel)

private def box27919_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram61_right.bind (run row27919Orientation.signs 23 0x412042a992a5a295a574a274527394539253a7915341423140313270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram63_run0 : Option (Grid 12) := box27919_9_gram63_run0Rows.map Grid.ofRows
private theorem box27919_9_gram63_run0_eq : (box27919_9_gram61_right.bind (run row27919Orientation.signs 23 0x412042a992a5a295a574a274527394539253a7915341423140313270a19452739173975394535471537143717031)) = box27919_9_gram63_run0 := by decide +kernel

private theorem box27919_9_gram63_run : box27919_9_gram61_right.bind (run row27919Orientation.signs 23 0x412042a992a5a295a574a274527394539253a7915341423140313270a19452739173975394535471537143717031) = box27919_9_gram63_run0 :=
  box27919_9_gram63_run0_eq

def box27919_9_gram63 : Tree 12 := .close 23 0x412042a992a5a295a574a274527394539253a7915341423140313270a19452739173975394535471537143717031
private theorem box27919_9_gram63_checked : box27919_9_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram63_run (by decide +kernel)

def box27919_9_gram61 : Tree 12 := .split 10 0x92b6b253b387b785857321735341327043717031 1 7 (-86261435337567) box27919_9_gram62 box27919_9_gram63
private theorem box27919_9_gram61_checked : box27919_9_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram61_run box27919_9_gram61_left_eq box27919_9_gram61_right_eq box27919_9_gram62_checked box27919_9_gram63_checked

def box27919_9_gram59 : Tree 12 := .split 1 0x5471 3 7 (52093162384714) box27919_9_gram60 box27919_9_gram61
private theorem box27919_9_gram59_checked : box27919_9_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram59_run box27919_9_gram59_left_eq box27919_9_gram59_right_eq box27919_9_gram60_checked box27919_9_gram61_checked

private def box27919_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram58_right.bind (run row27919Orientation.signs 6 0x615284715341547143717031))).map Grid.toRows)
private def box27919_9_gram64_run0 : Option (Grid 12) := box27919_9_gram64_run0Rows.map Grid.ofRows
private theorem box27919_9_gram64_run0_eq : (box27919_9_gram58_right.bind (run row27919Orientation.signs 6 0x615284715341547143717031)) = box27919_9_gram64_run0 := by decide +kernel

private theorem box27919_9_gram64_run : box27919_9_gram58_right.bind (run row27919Orientation.signs 6 0x615284715341547143717031) = box27919_9_gram64_run0 :=
  box27919_9_gram64_run0_eq

private def box27919_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram64_run0 0 0 3 7 (52093162384714) false).map Grid.toRows)
private def box27919_9_gram64_left : Option (Grid 12) := box27919_9_gram64_leftRows.map Grid.ofRows
private theorem box27919_9_gram64_left_eq : splitChild? row27919Orientation.signs box27919_9_gram64_run0 0 0 3 7 (52093162384714) false = box27919_9_gram64_left := by decide +kernel

private def box27919_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram64_run0 0 0 3 7 (52093162384714) true).map Grid.toRows)
private def box27919_9_gram64_right : Option (Grid 12) := box27919_9_gram64_rightRows.map Grid.ofRows
private theorem box27919_9_gram64_right_eq : splitChild? row27919Orientation.signs box27919_9_gram64_run0 0 0 3 7 (52093162384714) true = box27919_9_gram64_right := by decide +kernel

private def box27919_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram64_left.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9b387b785b3759083987385735273917321735073985397536372765296819871534140313270b785618498738573527391738173807397536072437170313270))).map Grid.toRows)
private def box27919_9_gram65_run0 : Option (Grid 12) := box27919_9_gram65_run0Rows.map Grid.ofRows
private theorem box27919_9_gram65_run0_eq : (box27919_9_gram64_left.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9b387b785b3759083987385735273917321735073985397536372765296819871534140313270b785618498738573527391738173807397536072437170313270)) = box27919_9_gram65_run0 := by decide +kernel

private def box27919_9_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram65_run0.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9))).map Grid.toRows)
private def box27919_9_gram65_run32 : Option (Grid 12) := box27919_9_gram65_run32Rows.map Grid.ofRows
private theorem box27919_9_gram65_run32_eq : (box27919_9_gram65_run0.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9)) = box27919_9_gram65_run32 := by decide +kernel

private def box27919_9_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram65_run32.bind (run row27919Orientation.signs 5 0x3210219792a532a5a395))).map Grid.toRows)
private def box27919_9_gram65_run64 : Option (Grid 12) := box27919_9_gram65_run64Rows.map Grid.ofRows
private theorem box27919_9_gram65_run64_eq : (box27919_9_gram65_run32.bind (run row27919Orientation.signs 5 0x3210219792a532a5a395)) = box27919_9_gram65_run64 := by decide +kernel

private theorem box27919_9_gram65_run : box27919_9_gram64_left.bind (run row27919Orientation.signs 69 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9b387b785b3759083987385735273917321735073985397536372765296819871534140313270b785618498738573527391738173807397536072437170313270) = box27919_9_gram65_run64 :=
  run_from_eq row27919Orientation.signs 32 37 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9b387b785b3759083987385735273917321735073985397536372765296819871534140313270b785618498738573527391738173807397536072437170313270 box27919_9_gram65_run0_eq (run_from_eq row27919Orientation.signs 32 5 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9 box27919_9_gram65_run32_eq (box27919_9_gram65_run64_eq))

def box27919_9_gram65 : Tree 12 := .close 69 0x3210219792a532a5a395a295a574a764a793a5939173a352763264819720639792a6a276a574a79396736173a352763263706397a57460737632a79163b9a194967392537632945063b9b387b785b3759083987385735273917321735073985397536372765296819871534140313270b785618498738573527391738173807397536072437170313270
private theorem box27919_9_gram65_checked : box27919_9_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram64_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram65_run (by decide +kernel)

private def box27919_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram64_right.bind (run row27919Orientation.signs 32 0x639776326397763263977632639776326397763263977632967060736372763263b9b387b37596836372b781423163b9b387b785b375b17590839873857397537653637296819871534140313270b7856184857391738173217380739753765363726072437170313270))).map Grid.toRows)
private def box27919_9_gram66_run0 : Option (Grid 12) := box27919_9_gram66_run0Rows.map Grid.ofRows
private theorem box27919_9_gram66_run0_eq : (box27919_9_gram64_right.bind (run row27919Orientation.signs 32 0x639776326397763263977632639776326397763263977632967060736372763263b9b387b37596836372b781423163b9b387b785b375b17590839873857397537653637296819871534140313270b7856184857391738173217380739753765363726072437170313270)) = box27919_9_gram66_run0 := by decide +kernel

private def box27919_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram66_run0.bind (run row27919Orientation.signs 21 0x639776326397763263977632639776326397763263977632967060736372763263b9b387b37596836372))).map Grid.toRows)
private def box27919_9_gram66_run32 : Option (Grid 12) := box27919_9_gram66_run32Rows.map Grid.ofRows
private theorem box27919_9_gram66_run32_eq : (box27919_9_gram66_run0.bind (run row27919Orientation.signs 21 0x639776326397763263977632639776326397763263977632967060736372763263b9b387b37596836372)) = box27919_9_gram66_run32 := by decide +kernel

private theorem box27919_9_gram66_run : box27919_9_gram64_right.bind (run row27919Orientation.signs 53 0x639776326397763263977632639776326397763263977632967060736372763263b9b387b37596836372b781423163b9b387b785b375b17590839873857397537653637296819871534140313270b7856184857391738173217380739753765363726072437170313270) = box27919_9_gram66_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0x639776326397763263977632639776326397763263977632967060736372763263b9b387b37596836372b781423163b9b387b785b375b17590839873857397537653637296819871534140313270b7856184857391738173217380739753765363726072437170313270 box27919_9_gram66_run0_eq (box27919_9_gram66_run32_eq)

private def box27919_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram66_run32 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27919_9_gram66_left : Option (Grid 12) := box27919_9_gram66_leftRows.map Grid.ofRows
private theorem box27919_9_gram66_left_eq : splitChild? row27919Orientation.signs box27919_9_gram66_run32 0 0 1 7 (-74817066523812) false = box27919_9_gram66_left := by decide +kernel

private def box27919_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram66_run32 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27919_9_gram66_right : Option (Grid 12) := box27919_9_gram66_rightRows.map Grid.ofRows
private theorem box27919_9_gram66_right_eq : splitChild? row27919Orientation.signs box27919_9_gram66_run32 0 0 1 7 (-74817066523812) true = box27919_9_gram66_right := by decide +kernel

private def box27919_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram66_left.bind (run row27919Orientation.signs 32 0x907370929072972092a6a295a574a274a7649083987396735273975392537632a7916481534163704270327092a6a276a19491738173617394535471537143717031))).map Grid.toRows)
private def box27919_9_gram67_run0 : Option (Grid 12) := box27919_9_gram67_run0Rows.map Grid.ofRows
private theorem box27919_9_gram67_run0_eq : (box27919_9_gram66_left.bind (run row27919Orientation.signs 32 0x907370929072972092a6a295a574a274a7649083987396735273975392537632a7916481534163704270327092a6a276a19491738173617394535471537143717031)) = box27919_9_gram67_run0 := by decide +kernel

private def box27919_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram67_run0.bind (run row27919Orientation.signs 1 0x9073))).map Grid.toRows)
private def box27919_9_gram67_run32 : Option (Grid 12) := box27919_9_gram67_run32Rows.map Grid.ofRows
private theorem box27919_9_gram67_run32_eq : (box27919_9_gram67_run0.bind (run row27919Orientation.signs 1 0x9073)) = box27919_9_gram67_run32 := by decide +kernel

private theorem box27919_9_gram67_run : box27919_9_gram66_left.bind (run row27919Orientation.signs 33 0x907370929072972092a6a295a574a274a7649083987396735273975392537632a7916481534163704270327092a6a276a19491738173617394535471537143717031) = box27919_9_gram67_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x907370929072972092a6a295a574a274a7649083987396735273975392537632a7916481534163704270327092a6a276a19491738173617394535471537143717031 box27919_9_gram67_run0_eq (box27919_9_gram67_run32_eq)

def box27919_9_gram67 : Tree 12 := .close 33 0x907370929072972092a6a295a574a274a7649083987396735273975392537632a7916481534163704270327092a6a276a19491738173617394535471537143717031
private theorem box27919_9_gram67_checked : box27919_9_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram67_run (by decide +kernel)

private def box27919_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram66_right.bind (run row27919Orientation.signs 32 0x907292a6a295a574a274a7649083987396735273975392537632a79164715341637042703270639792a6a276a1946184967391738173617397539453607276325471537143717031))).map Grid.toRows)
private def box27919_9_gram68_run0 : Option (Grid 12) := box27919_9_gram68_run0Rows.map Grid.ofRows
private theorem box27919_9_gram68_run0_eq : (box27919_9_gram66_right.bind (run row27919Orientation.signs 32 0x907292a6a295a574a274a7649083987396735273975392537632a79164715341637042703270639792a6a276a1946184967391738173617397539453607276325471537143717031)) = box27919_9_gram68_run0 := by decide +kernel

private def box27919_9_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram68_run0.bind (run row27919Orientation.signs 4 0x907292a6a295a574))).map Grid.toRows)
private def box27919_9_gram68_run32 : Option (Grid 12) := box27919_9_gram68_run32Rows.map Grid.ofRows
private theorem box27919_9_gram68_run32_eq : (box27919_9_gram68_run0.bind (run row27919Orientation.signs 4 0x907292a6a295a574)) = box27919_9_gram68_run32 := by decide +kernel

private theorem box27919_9_gram68_run : box27919_9_gram66_right.bind (run row27919Orientation.signs 36 0x907292a6a295a574a274a7649083987396735273975392537632a79164715341637042703270639792a6a276a1946184967391738173617397539453607276325471537143717031) = box27919_9_gram68_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x907292a6a295a574a274a7649083987396735273975392537632a79164715341637042703270639792a6a276a1946184967391738173617397539453607276325471537143717031 box27919_9_gram68_run0_eq (box27919_9_gram68_run32_eq)

def box27919_9_gram68 : Tree 12 := .close 36 0x907292a6a295a574a274a7649083987396735273975392537632a79164715341637042703270639792a6a276a1946184967391738173617397539453607276325471537143717031
private theorem box27919_9_gram68_checked : box27919_9_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram68_run (by decide +kernel)

def box27919_9_gram66 : Tree 12 := .split 53 0x639776326397763263977632639776326397763263977632967060736372763263b9b387b37596836372b781423163b9b387b785b375b17590839873857397537653637296819871534140313270b7856184857391738173217380739753765363726072437170313270 1 7 (-74817066523812) box27919_9_gram67 box27919_9_gram68
private theorem box27919_9_gram66_checked : box27919_9_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram66_run box27919_9_gram66_left_eq box27919_9_gram66_right_eq box27919_9_gram67_checked box27919_9_gram68_checked

def box27919_9_gram64 : Tree 12 := .split 6 0x615284715341547143717031 3 7 (52093162384714) box27919_9_gram65 box27919_9_gram66
private theorem box27919_9_gram64_checked : box27919_9_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram64_run box27919_9_gram64_left_eq box27919_9_gram64_right_eq box27919_9_gram65_checked box27919_9_gram66_checked

def box27919_9_gram58 : Tree 12 := .split 4 0x8541947581739753 1 7 (-80539250930689) box27919_9_gram59 box27919_9_gram64
private theorem box27919_9_gram58_checked : box27919_9_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram58_run box27919_9_gram58_left_eq box27919_9_gram58_right_eq box27919_9_gram59_checked box27919_9_gram64_checked

private theorem box27919_9_gram69_run : box27919_9_gram57_right.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram57_right :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram57_right

private def box27919_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram57_right 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27919_9_gram69_left : Option (Grid 12) := box27919_9_gram69_leftRows.map Grid.ofRows
private theorem box27919_9_gram69_left_eq : splitChild? row27919Orientation.signs box27919_9_gram57_right 0 0 1 7 (-80539250930689) false = box27919_9_gram69_left := by decide +kernel

private def box27919_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram57_right 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27919_9_gram69_right : Option (Grid 12) := box27919_9_gram69_rightRows.map Grid.ofRows
private theorem box27919_9_gram69_right_eq : splitChild? row27919Orientation.signs box27919_9_gram57_right 0 0 1 7 (-80539250930689) true = box27919_9_gram69_right := by decide +kernel

private def box27919_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram69_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_9_gram70_run0 : Option (Grid 12) := box27919_9_gram70_run0Rows.map Grid.ofRows
private theorem box27919_9_gram70_run0_eq : (box27919_9_gram69_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_9_gram70_run0 := by decide +kernel

private theorem box27919_9_gram70_run : box27919_9_gram69_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_9_gram70_run0 :=
  box27919_9_gram70_run0_eq

private def box27919_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram70_run0 0 0 3 7 (63603464593834) false).map Grid.toRows)
private def box27919_9_gram70_left : Option (Grid 12) := box27919_9_gram70_leftRows.map Grid.ofRows
private theorem box27919_9_gram70_left_eq : splitChild? row27919Orientation.signs box27919_9_gram70_run0 0 0 3 7 (63603464593834) false = box27919_9_gram70_left := by decide +kernel

private def box27919_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram70_run0 0 0 3 7 (63603464593834) true).map Grid.toRows)
private def box27919_9_gram70_right : Option (Grid 12) := box27919_9_gram70_rightRows.map Grid.ofRows
private theorem box27919_9_gram70_right_eq : splitChild? row27919Orientation.signs box27919_9_gram70_run0 0 0 3 7 (63603464593834) true = box27919_9_gram70_right := by decide +kernel

private def box27919_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram70_left.bind (run row27919Orientation.signs 8 0xb387b785857382735341327043717031))).map Grid.toRows)
private def box27919_9_gram71_run0 : Option (Grid 12) := box27919_9_gram71_run0Rows.map Grid.ofRows
private theorem box27919_9_gram71_run0_eq : (box27919_9_gram70_left.bind (run row27919Orientation.signs 8 0xb387b785857382735341327043717031)) = box27919_9_gram71_run0 := by decide +kernel

private theorem box27919_9_gram71_run : box27919_9_gram70_left.bind (run row27919Orientation.signs 8 0xb387b785857382735341327043717031) = box27919_9_gram71_run0 :=
  box27919_9_gram71_run0_eq

private def box27919_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram71_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27919_9_gram71_left : Option (Grid 12) := box27919_9_gram71_leftRows.map Grid.ofRows
private theorem box27919_9_gram71_left_eq : splitChild? row27919Orientation.signs box27919_9_gram71_run0 0 0 1 7 (-86261435337567) false = box27919_9_gram71_left := by decide +kernel

private def box27919_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram71_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27919_9_gram71_right : Option (Grid 12) := box27919_9_gram71_rightRows.map Grid.ofRows
private theorem box27919_9_gram71_right_eq : splitChild? row27919Orientation.signs box27919_9_gram71_run0 0 0 1 7 (-86261435337567) true = box27919_9_gram71_right := by decide +kernel

private def box27919_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram71_left.bind (run row27919Orientation.signs 20 0xa592a53292a5a395a295a574a2749253a7913270a194527391739753945342535471537143717031))).map Grid.toRows)
private def box27919_9_gram72_run0 : Option (Grid 12) := box27919_9_gram72_run0Rows.map Grid.ofRows
private theorem box27919_9_gram72_run0_eq : (box27919_9_gram71_left.bind (run row27919Orientation.signs 20 0xa592a53292a5a395a295a574a2749253a7913270a194527391739753945342535471537143717031)) = box27919_9_gram72_run0 := by decide +kernel

private theorem box27919_9_gram72_run : box27919_9_gram71_left.bind (run row27919Orientation.signs 20 0xa592a53292a5a395a295a574a2749253a7913270a194527391739753945342535471537143717031) = box27919_9_gram72_run0 :=
  box27919_9_gram72_run0_eq

def box27919_9_gram72 : Tree 12 := .close 20 0xa592a53292a5a395a295a574a2749253a7913270a194527391739753945342535471537143717031
private theorem box27919_9_gram72_checked : box27919_9_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram72_run (by decide +kernel)

private def box27919_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram71_right.bind (run row27919Orientation.signs 27 0xa592a53292a532a5a395a295a574a27452739253a791534142312180327092b6a19452739173807397539453b2535471537143717031))).map Grid.toRows)
private def box27919_9_gram73_run0 : Option (Grid 12) := box27919_9_gram73_run0Rows.map Grid.ofRows
private theorem box27919_9_gram73_run0_eq : (box27919_9_gram71_right.bind (run row27919Orientation.signs 27 0xa592a53292a532a5a395a295a574a27452739253a791534142312180327092b6a19452739173807397539453b2535471537143717031)) = box27919_9_gram73_run0 := by decide +kernel

private theorem box27919_9_gram73_run : box27919_9_gram71_right.bind (run row27919Orientation.signs 27 0xa592a53292a532a5a395a295a574a27452739253a791534142312180327092b6a19452739173807397539453b2535471537143717031) = box27919_9_gram73_run0 :=
  box27919_9_gram73_run0_eq

def box27919_9_gram73 : Tree 12 := .close 27 0xa592a53292a532a5a395a295a574a27452739253a791534142312180327092b6a19452739173807397539453b2535471537143717031
private theorem box27919_9_gram73_checked : box27919_9_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram73_run (by decide +kernel)

def box27919_9_gram71 : Tree 12 := .split 8 0xb387b785857382735341327043717031 1 7 (-86261435337567) box27919_9_gram72 box27919_9_gram73
private theorem box27919_9_gram71_checked : box27919_9_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram71_run box27919_9_gram71_left_eq box27919_9_gram71_right_eq box27919_9_gram72_checked box27919_9_gram73_checked

private theorem box27919_9_gram74_run : box27919_9_gram70_right.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram70_right :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram70_right

private def box27919_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram70_right 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27919_9_gram74_left : Option (Grid 12) := box27919_9_gram74_leftRows.map Grid.ofRows
private theorem box27919_9_gram74_left_eq : splitChild? row27919Orientation.signs box27919_9_gram70_right 0 0 1 7 (-86261435337567) false = box27919_9_gram74_left := by decide +kernel

private def box27919_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram70_right 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27919_9_gram74_right : Option (Grid 12) := box27919_9_gram74_rightRows.map Grid.ofRows
private theorem box27919_9_gram74_right_eq : splitChild? row27919Orientation.signs box27919_9_gram70_right 0 0 1 7 (-86261435337567) true = box27919_9_gram74_right := by decide +kernel

private def box27919_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram74_left.bind (run row27919Orientation.signs 18 0xa593a543a352a395a5745273a79153413270a19491739753945354715371437132717031))).map Grid.toRows)
private def box27919_9_gram75_run0 : Option (Grid 12) := box27919_9_gram75_run0Rows.map Grid.ofRows
private theorem box27919_9_gram75_run0_eq : (box27919_9_gram74_left.bind (run row27919Orientation.signs 18 0xa593a543a352a395a5745273a79153413270a19491739753945354715371437132717031)) = box27919_9_gram75_run0 := by decide +kernel

private theorem box27919_9_gram75_run : box27919_9_gram74_left.bind (run row27919Orientation.signs 18 0xa593a543a352a395a5745273a79153413270a19491739753945354715371437132717031) = box27919_9_gram75_run0 :=
  box27919_9_gram75_run0_eq

def box27919_9_gram75 : Tree 12 := .close 18 0xa593a543a352a395a5745273a79153413270a19491739753945354715371437132717031
private theorem box27919_9_gram75_checked : box27919_9_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram75_run (by decide +kernel)

private def box27919_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram74_right.bind (run row27919Orientation.signs 16 0xa354a593a352a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram76_run0 : Option (Grid 12) := box27919_9_gram76_run0Rows.map Grid.ofRows
private theorem box27919_9_gram76_run0_eq : (box27919_9_gram74_right.bind (run row27919Orientation.signs 16 0xa354a593a352a395a5745273a7913270a1949173975394535471537143717031)) = box27919_9_gram76_run0 := by decide +kernel

private theorem box27919_9_gram76_run : box27919_9_gram74_right.bind (run row27919Orientation.signs 16 0xa354a593a352a395a5745273a7913270a1949173975394535471537143717031) = box27919_9_gram76_run0 :=
  box27919_9_gram76_run0_eq

def box27919_9_gram76 : Tree 12 := .close 16 0xa354a593a352a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_9_gram76_checked : box27919_9_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram76_run (by decide +kernel)

def box27919_9_gram74 : Tree 12 := .split 0 0x0 1 7 (-86261435337567) box27919_9_gram75 box27919_9_gram76
private theorem box27919_9_gram74_checked : box27919_9_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram74_run box27919_9_gram74_left_eq box27919_9_gram74_right_eq box27919_9_gram75_checked box27919_9_gram76_checked

def box27919_9_gram70 : Tree 12 := .split 1 0x5471 3 7 (63603464593834) box27919_9_gram71 box27919_9_gram74
private theorem box27919_9_gram70_checked : box27919_9_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram70_run box27919_9_gram70_left_eq box27919_9_gram70_right_eq box27919_9_gram71_checked box27919_9_gram74_checked

private def box27919_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram69_right.bind (run row27919Orientation.signs 5 0x98719173817397535371))).map Grid.toRows)
private def box27919_9_gram77_run0 : Option (Grid 12) := box27919_9_gram77_run0Rows.map Grid.ofRows
private theorem box27919_9_gram77_run0_eq : (box27919_9_gram69_right.bind (run row27919Orientation.signs 5 0x98719173817397535371)) = box27919_9_gram77_run0 := by decide +kernel

private theorem box27919_9_gram77_run : box27919_9_gram69_right.bind (run row27919Orientation.signs 5 0x98719173817397535371) = box27919_9_gram77_run0 :=
  box27919_9_gram77_run0_eq

private def box27919_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram77_run0 0 0 3 7 (63603464593834) false).map Grid.toRows)
private def box27919_9_gram77_left : Option (Grid 12) := box27919_9_gram77_leftRows.map Grid.ofRows
private theorem box27919_9_gram77_left_eq : splitChild? row27919Orientation.signs box27919_9_gram77_run0 0 0 3 7 (63603464593834) false = box27919_9_gram77_left := by decide +kernel

private def box27919_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram77_run0 0 0 3 7 (63603464593834) true).map Grid.toRows)
private def box27919_9_gram77_right : Option (Grid 12) := box27919_9_gram77_rightRows.map Grid.ofRows
private theorem box27919_9_gram77_right_eq : splitChild? row27919Orientation.signs box27919_9_gram77_run0 0 0 3 7 (63603464593834) true = box27919_9_gram77_right := by decide +kernel

private def box27919_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram77_left.bind (run row27919Orientation.signs 26 0x9683637263b9b387968376536372b78163b9b375b175968161b8b387b78561849873857321739753765363725341327043717031))).map Grid.toRows)
private def box27919_9_gram78_run0 : Option (Grid 12) := box27919_9_gram78_run0Rows.map Grid.ofRows
private theorem box27919_9_gram78_run0_eq : (box27919_9_gram77_left.bind (run row27919Orientation.signs 26 0x9683637263b9b387968376536372b78163b9b375b175968161b8b387b78561849873857321739753765363725341327043717031)) = box27919_9_gram78_run0 := by decide +kernel

private theorem box27919_9_gram78_run : box27919_9_gram77_left.bind (run row27919Orientation.signs 26 0x9683637263b9b387968376536372b78163b9b375b175968161b8b387b78561849873857321739753765363725341327043717031) = box27919_9_gram78_run0 :=
  box27919_9_gram78_run0_eq

private def box27919_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram78_run0 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27919_9_gram78_left : Option (Grid 12) := box27919_9_gram78_leftRows.map Grid.ofRows
private theorem box27919_9_gram78_left_eq : splitChild? row27919Orientation.signs box27919_9_gram78_run0 0 0 1 7 (-74817066523812) false = box27919_9_gram78_left := by decide +kernel

private def box27919_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram78_run0 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27919_9_gram78_right : Option (Grid 12) := box27919_9_gram78_rightRows.map Grid.ofRows
private theorem box27919_9_gram78_right_eq : splitChild? row27919Orientation.signs box27919_9_gram78_run0 0 0 1 7 (-74817066523812) true = box27919_9_gram78_right := by decide +kernel

private def box27919_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram78_left.bind (run row27919Orientation.signs 24 0xa354a593a352a395a295a574a2745273a79153414231327092b6a1949173217397539453b25392535471537143717031))).map Grid.toRows)
private def box27919_9_gram79_run0 : Option (Grid 12) := box27919_9_gram79_run0Rows.map Grid.ofRows
private theorem box27919_9_gram79_run0_eq : (box27919_9_gram78_left.bind (run row27919Orientation.signs 24 0xa354a593a352a395a295a574a2745273a79153414231327092b6a1949173217397539453b25392535471537143717031)) = box27919_9_gram79_run0 := by decide +kernel

private theorem box27919_9_gram79_run : box27919_9_gram78_left.bind (run row27919Orientation.signs 24 0xa354a593a352a395a295a574a2745273a79153414231327092b6a1949173217397539453b25392535471537143717031) = box27919_9_gram79_run0 :=
  box27919_9_gram79_run0_eq

def box27919_9_gram79 : Tree 12 := .close 24 0xa354a593a352a395a295a574a2745273a79153414231327092b6a1949173217397539453b25392535471537143717031
private theorem box27919_9_gram79_checked : box27919_9_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram79_run (by decide +kernel)

private def box27919_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram78_right.bind (run row27919Orientation.signs 32 0xa054a593a543a043a062a352a291503160b9508792a6a395b084a574a274a174967385735273917321739753925363727632a7915341423140313270b475a194908352739173807397539453607284715471537143717031))).map Grid.toRows)
private def box27919_9_gram80_run0 : Option (Grid 12) := box27919_9_gram80_run0Rows.map Grid.ofRows
private theorem box27919_9_gram80_run0_eq : (box27919_9_gram78_right.bind (run row27919Orientation.signs 32 0xa054a593a543a043a062a352a291503160b9508792a6a395b084a574a274a174967385735273917321739753925363727632a7915341423140313270b475a194908352739173807397539453607284715471537143717031)) = box27919_9_gram80_run0 := by decide +kernel

private def box27919_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram80_run0.bind (run row27919Orientation.signs 12 0xa054a593a543a043a062a352a291503160b9508792a6a395))).map Grid.toRows)
private def box27919_9_gram80_run32 : Option (Grid 12) := box27919_9_gram80_run32Rows.map Grid.ofRows
private theorem box27919_9_gram80_run32_eq : (box27919_9_gram80_run0.bind (run row27919Orientation.signs 12 0xa054a593a543a043a062a352a291503160b9508792a6a395)) = box27919_9_gram80_run32 := by decide +kernel

private theorem box27919_9_gram80_run : box27919_9_gram78_right.bind (run row27919Orientation.signs 44 0xa054a593a543a043a062a352a291503160b9508792a6a395b084a574a274a174967385735273917321739753925363727632a7915341423140313270b475a194908352739173807397539453607284715471537143717031) = box27919_9_gram80_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0xa054a593a543a043a062a352a291503160b9508792a6a395b084a574a274a174967385735273917321739753925363727632a7915341423140313270b475a194908352739173807397539453607284715471537143717031 box27919_9_gram80_run0_eq (box27919_9_gram80_run32_eq)

def box27919_9_gram80 : Tree 12 := .close 44 0xa054a593a543a043a062a352a291503160b9508792a6a395b084a574a274a174967385735273917321739753925363727632a7915341423140313270b475a194908352739173807397539453607284715471537143717031
private theorem box27919_9_gram80_checked : box27919_9_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram80_run (by decide +kernel)

def box27919_9_gram78 : Tree 12 := .split 26 0x9683637263b9b387968376536372b78163b9b375b175968161b8b387b78561849873857321739753765363725341327043717031 1 7 (-74817066523812) box27919_9_gram79 box27919_9_gram80
private theorem box27919_9_gram78_checked : box27919_9_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram78_run box27919_9_gram78_left_eq box27919_9_gram78_right_eq box27919_9_gram79_checked box27919_9_gram80_checked

private def box27919_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram77_right.bind (run row27919Orientation.signs 3 0x217332707031))).map Grid.toRows)
private def box27919_9_gram81_run0 : Option (Grid 12) := box27919_9_gram81_run0Rows.map Grid.ofRows
private theorem box27919_9_gram81_run0_eq : (box27919_9_gram77_right.bind (run row27919Orientation.signs 3 0x217332707031)) = box27919_9_gram81_run0 := by decide +kernel

private theorem box27919_9_gram81_run : box27919_9_gram77_right.bind (run row27919Orientation.signs 3 0x217332707031) = box27919_9_gram81_run0 :=
  box27919_9_gram81_run0_eq

private def box27919_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram81_run0 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27919_9_gram81_left : Option (Grid 12) := box27919_9_gram81_leftRows.map Grid.ofRows
private theorem box27919_9_gram81_left_eq : splitChild? row27919Orientation.signs box27919_9_gram81_run0 0 0 1 7 (-74817066523812) false = box27919_9_gram81_left := by decide +kernel

private def box27919_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram81_run0 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27919_9_gram81_right : Option (Grid 12) := box27919_9_gram81_rightRows.map Grid.ofRows
private theorem box27919_9_gram81_right_eq : splitChild? row27919Orientation.signs box27919_9_gram81_run0 0 0 1 7 (-74817066523812) true = box27919_9_gram81_right := by decide +kernel

private def box27919_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram81_left.bind (run row27919Orientation.signs 24 0x32a5a395a574a274a754a793a593a352a574a274a791534142313270a194527391739753945354715371437132717031))).map Grid.toRows)
private def box27919_9_gram82_run0 : Option (Grid 12) := box27919_9_gram82_run0Rows.map Grid.ofRows
private theorem box27919_9_gram82_run0_eq : (box27919_9_gram81_left.bind (run row27919Orientation.signs 24 0x32a5a395a574a274a754a793a593a352a574a274a791534142313270a194527391739753945354715371437132717031)) = box27919_9_gram82_run0 := by decide +kernel

private theorem box27919_9_gram82_run : box27919_9_gram81_left.bind (run row27919Orientation.signs 24 0x32a5a395a574a274a754a793a593a352a574a274a791534142313270a194527391739753945354715371437132717031) = box27919_9_gram82_run0 :=
  box27919_9_gram82_run0_eq

def box27919_9_gram82 : Tree 12 := .close 24 0x32a5a395a574a274a754a793a593a352a574a274a791534142313270a194527391739753945354715371437132717031
private theorem box27919_9_gram82_checked : box27919_9_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram81_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram82_run (by decide +kernel)

private def box27919_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram81_right.bind (run row27919Orientation.signs 24 0xa274a754a593a753a543a3524270a395a574a274a7915341423140313270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram83_run0 : Option (Grid 12) := box27919_9_gram83_run0Rows.map Grid.ofRows
private theorem box27919_9_gram83_run0_eq : (box27919_9_gram81_right.bind (run row27919Orientation.signs 24 0xa274a754a593a753a543a3524270a395a574a274a7915341423140313270a19452739173975394535471537143717031)) = box27919_9_gram83_run0 := by decide +kernel

private theorem box27919_9_gram83_run : box27919_9_gram81_right.bind (run row27919Orientation.signs 24 0xa274a754a593a753a543a3524270a395a574a274a7915341423140313270a19452739173975394535471537143717031) = box27919_9_gram83_run0 :=
  box27919_9_gram83_run0_eq

def box27919_9_gram83 : Tree 12 := .close 24 0xa274a754a593a753a543a3524270a395a574a274a7915341423140313270a19452739173975394535471537143717031
private theorem box27919_9_gram83_checked : box27919_9_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram81_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram83_run (by decide +kernel)

def box27919_9_gram81 : Tree 12 := .split 3 0x217332707031 1 7 (-74817066523812) box27919_9_gram82 box27919_9_gram83
private theorem box27919_9_gram81_checked : box27919_9_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram77_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram81_run box27919_9_gram81_left_eq box27919_9_gram81_right_eq box27919_9_gram82_checked box27919_9_gram83_checked

def box27919_9_gram77 : Tree 12 := .split 5 0x98719173817397535371 3 7 (63603464593834) box27919_9_gram78 box27919_9_gram81
private theorem box27919_9_gram77_checked : box27919_9_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram77_run box27919_9_gram77_left_eq box27919_9_gram77_right_eq box27919_9_gram78_checked box27919_9_gram81_checked

def box27919_9_gram69 : Tree 12 := .split 0 0x0 1 7 (-80539250930689) box27919_9_gram70 box27919_9_gram77
private theorem box27919_9_gram69_checked : box27919_9_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram69_run box27919_9_gram69_left_eq box27919_9_gram69_right_eq box27919_9_gram70_checked box27919_9_gram77_checked

def box27919_9_gram57 : Tree 12 := .split 3 0x854143755471 3 7 (57848313489274) box27919_9_gram58 box27919_9_gram69
theorem box27919_9_gram57_checked : box27919_9_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram57_run box27919_9_gram57_left_eq box27919_9_gram57_right_eq box27919_9_gram58_checked box27919_9_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
