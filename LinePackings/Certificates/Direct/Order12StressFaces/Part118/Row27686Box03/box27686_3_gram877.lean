module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram877_run : box27686_3_gram861_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram861_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram861_right

private def box27686_3_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram861_right 0 0 1 7 (-33923925882866) false).map Grid.toRows)
private def box27686_3_gram877_left : Option (Grid 12) := box27686_3_gram877_leftRows.map Grid.ofRows
private theorem box27686_3_gram877_left_eq : splitChild? row27686Orientation.signs box27686_3_gram861_right 0 0 1 7 (-33923925882866) false = box27686_3_gram877_left := by decide +kernel

private def box27686_3_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram861_right 0 0 1 7 (-33923925882866) true).map Grid.toRows)
private def box27686_3_gram877_right : Option (Grid 12) := box27686_3_gram877_rightRows.map Grid.ofRows
private theorem box27686_3_gram877_right_eq : splitChild? row27686Orientation.signs box27686_3_gram861_right 0 0 1 7 (-33923925882866) true = box27686_3_gram877_right := by decide +kernel

private def box27686_3_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram877_left.bind (run row27686Orientation.signs 16 0xb183b39840818471984084a140818490984084a7b083807387a1a47187317031))).map Grid.toRows)
private def box27686_3_gram878_run0 : Option (Grid 12) := box27686_3_gram878_run0Rows.map Grid.ofRows
private theorem box27686_3_gram878_run0_eq : (box27686_3_gram877_left.bind (run row27686Orientation.signs 16 0xb183b39840818471984084a140818490984084a7b083807387a1a47187317031)) = box27686_3_gram878_run0 := by decide +kernel

private theorem box27686_3_gram878_run : box27686_3_gram877_left.bind (run row27686Orientation.signs 16 0xb183b39840818471984084a140818490984084a7b083807387a1a47187317031) = box27686_3_gram878_run0 :=
  box27686_3_gram878_run0_eq

private def box27686_3_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram878_run0 0 0 3 7 (119708405723626) false).map Grid.toRows)
private def box27686_3_gram878_left : Option (Grid 12) := box27686_3_gram878_leftRows.map Grid.ofRows
private theorem box27686_3_gram878_left_eq : splitChild? row27686Orientation.signs box27686_3_gram878_run0 0 0 3 7 (119708405723626) false = box27686_3_gram878_left := by decide +kernel

private def box27686_3_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram878_run0 0 0 3 7 (119708405723626) true).map Grid.toRows)
private def box27686_3_gram878_right : Option (Grid 12) := box27686_3_gram878_rightRows.map Grid.ofRows
private theorem box27686_3_gram878_right_eq : splitChild? row27686Orientation.signs box27686_3_gram878_run0 0 0 3 7 (119708405723626) true = box27686_3_gram878_right := by decide +kernel

private def box27686_3_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram878_left.bind (run row27686Orientation.signs 32 0xb082b072b76282b1b281b0817081827121808240b198b09882a742a7b197a487719491748193978391838173807387a1b781973187319840b1849174b79381939783827391738173807387a14081847187418490984091749783817380737031))).map Grid.toRows)
private def box27686_3_gram879_run0 : Option (Grid 12) := box27686_3_gram879_run0Rows.map Grid.ofRows
private theorem box27686_3_gram879_run0_eq : (box27686_3_gram878_left.bind (run row27686Orientation.signs 32 0xb082b072b76282b1b281b0817081827121808240b198b09882a742a7b197a487719491748193978391838173807387a1b781973187319840b1849174b79381939783827391738173807387a14081847187418490984091749783817380737031)) = box27686_3_gram879_run0 := by decide +kernel

private def box27686_3_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram879_run0.bind (run row27686Orientation.signs 16 0xb082b072b76282b1b281b0817081827121808240b198b09882a742a7b197a487))).map Grid.toRows)
private def box27686_3_gram879_run32 : Option (Grid 12) := box27686_3_gram879_run32Rows.map Grid.ofRows
private theorem box27686_3_gram879_run32_eq : (box27686_3_gram879_run0.bind (run row27686Orientation.signs 16 0xb082b072b76282b1b281b0817081827121808240b198b09882a742a7b197a487)) = box27686_3_gram879_run32 := by decide +kernel

private theorem box27686_3_gram879_run : box27686_3_gram878_left.bind (run row27686Orientation.signs 48 0xb082b072b76282b1b281b0817081827121808240b198b09882a742a7b197a487719491748193978391838173807387a1b781973187319840b1849174b79381939783827391738173807387a14081847187418490984091749783817380737031) = box27686_3_gram879_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb082b072b76282b1b281b0817081827121808240b198b09882a742a7b197a487719491748193978391838173807387a1b781973187319840b1849174b79381939783827391738173807387a14081847187418490984091749783817380737031 box27686_3_gram879_run0_eq (box27686_3_gram879_run32_eq)

def box27686_3_gram879 : Tree 12 := .close 48 0xb082b072b76282b1b281b0817081827121808240b198b09882a742a7b197a487719491748193978391838173807387a1b781973187319840b1849174b79381939783827391738173807387a14081847187418490984091749783817380737031
private theorem box27686_3_gram879_checked : box27686_3_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram878_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram879_run (by decide +kernel)

private def box27686_3_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram878_right.bind (run row27686Orientation.signs 32 0x21b821a7b197a187718491748174978391838173b79287a1b781b281a27182719741873184a092a08490a98092802180a940984082a7b19791748193978391838173807387a1b781a08140818471a2718271874197318490a980218084a782a79174b793978382738173a0738073a37187317031))).map Grid.toRows)
private def box27686_3_gram880_run0 : Option (Grid 12) := box27686_3_gram880_run0Rows.map Grid.ofRows
private theorem box27686_3_gram880_run0_eq : (box27686_3_gram878_right.bind (run row27686Orientation.signs 32 0x21b821a7b197a187718491748174978391838173b79287a1b781b281a27182719741873184a092a08490a98092802180a940984082a7b19791748193978391838173807387a1b781a08140818471a2718271874197318490a980218084a782a79174b793978382738173a0738073a37187317031)) = box27686_3_gram880_run0 := by decide +kernel

private def box27686_3_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram880_run0.bind (run row27686Orientation.signs 26 0x21b821a7b197a187718491748174978391838173b79287a1b781b281a27182719741873184a092a08490a98092802180a9409840))).map Grid.toRows)
private def box27686_3_gram880_run32 : Option (Grid 12) := box27686_3_gram880_run32Rows.map Grid.ofRows
private theorem box27686_3_gram880_run32_eq : (box27686_3_gram880_run0.bind (run row27686Orientation.signs 26 0x21b821a7b197a187718491748174978391838173b79287a1b781b281a27182719741873184a092a08490a98092802180a9409840)) = box27686_3_gram880_run32 := by decide +kernel

private theorem box27686_3_gram880_run : box27686_3_gram878_right.bind (run row27686Orientation.signs 58 0x21b821a7b197a187718491748174978391838173b79287a1b781b281a27182719741873184a092a08490a98092802180a940984082a7b19791748193978391838173807387a1b781a08140818471a2718271874197318490a980218084a782a79174b793978382738173a0738073a37187317031) = box27686_3_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21b821a7b197a187718491748174978391838173b79287a1b781b281a27182719741873184a092a08490a98092802180a940984082a7b19791748193978391838173807387a1b781a08140818471a2718271874197318490a980218084a782a79174b793978382738173a0738073a37187317031 box27686_3_gram880_run0_eq (box27686_3_gram880_run32_eq)

def box27686_3_gram880 : Tree 12 := .close 58 0x21b821a7b197a187718491748174978391838173b79287a1b781b281a27182719741873184a092a08490a98092802180a940984082a7b19791748193978391838173807387a1b781a08140818471a2718271874197318490a980218084a782a79174b793978382738173a0738073a37187317031
private theorem box27686_3_gram880_checked : box27686_3_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram878_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram880_run (by decide +kernel)

def box27686_3_gram878 : Tree 12 := .split 16 0xb183b39840818471984084a140818490984084a7b083807387a1a47187317031 3 7 (119708405723626) box27686_3_gram879 box27686_3_gram880
private theorem box27686_3_gram878_checked : box27686_3_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram877_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram878_run box27686_3_gram878_left_eq box27686_3_gram878_right_eq box27686_3_gram879_checked box27686_3_gram880_checked

private def box27686_3_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram877_right.bind (run row27686Orientation.signs 4 0xa273327075a17031))).map Grid.toRows)
private def box27686_3_gram881_run0 : Option (Grid 12) := box27686_3_gram881_run0Rows.map Grid.ofRows
private theorem box27686_3_gram881_run0_eq : (box27686_3_gram877_right.bind (run row27686Orientation.signs 4 0xa273327075a17031)) = box27686_3_gram881_run0 := by decide +kernel

private theorem box27686_3_gram881_run : box27686_3_gram877_right.bind (run row27686Orientation.signs 4 0xa273327075a17031) = box27686_3_gram881_run0 :=
  box27686_3_gram881_run0_eq

private def box27686_3_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram881_run0 0 0 3 7 (119708405723626) false).map Grid.toRows)
private def box27686_3_gram881_left : Option (Grid 12) := box27686_3_gram881_leftRows.map Grid.ofRows
private theorem box27686_3_gram881_left_eq : splitChild? row27686Orientation.signs box27686_3_gram881_run0 0 0 3 7 (119708405723626) false = box27686_3_gram881_left := by decide +kernel

private def box27686_3_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram881_run0 0 0 3 7 (119708405723626) true).map Grid.toRows)
private def box27686_3_gram881_right : Option (Grid 12) := box27686_3_gram881_rightRows.map Grid.ofRows
private theorem box27686_3_gram881_right_eq : splitChild? row27686Orientation.signs box27686_3_gram881_run0 0 0 3 7 (119708405723626) true = box27686_3_gram881_right := by decide +kernel

private def box27686_3_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram881_left.bind (run row27686Orientation.signs 6 0xa27332709230213070313270))).map Grid.toRows)
private def box27686_3_gram882_run0 : Option (Grid 12) := box27686_3_gram882_run0Rows.map Grid.ofRows
private theorem box27686_3_gram882_run0_eq : (box27686_3_gram881_left.bind (run row27686Orientation.signs 6 0xa27332709230213070313270)) = box27686_3_gram882_run0 := by decide +kernel

private theorem box27686_3_gram882_run : box27686_3_gram881_left.bind (run row27686Orientation.signs 6 0xa27332709230213070313270) = box27686_3_gram882_run0 :=
  box27686_3_gram882_run0_eq

private def box27686_3_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram882_run0 0 0 1 10 (98039955711042) false).map Grid.toRows)
private def box27686_3_gram882_left : Option (Grid 12) := box27686_3_gram882_leftRows.map Grid.ofRows
private theorem box27686_3_gram882_left_eq : splitChild? row27686Orientation.signs box27686_3_gram882_run0 0 0 1 10 (98039955711042) false = box27686_3_gram882_left := by decide +kernel

private def box27686_3_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram882_run0 0 0 1 10 (98039955711042) true).map Grid.toRows)
private def box27686_3_gram882_right : Option (Grid 12) := box27686_3_gram882_rightRows.map Grid.ofRows
private theorem box27686_3_gram882_right_eq : splitChild? row27686Orientation.signs box27686_3_gram882_run0 0 0 1 10 (98039955711042) true = box27686_3_gram882_right := by decide +kernel

private def box27686_3_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram882_left.bind (run row27686Orientation.signs 6 0x40518173507387a154a1a471))).map Grid.toRows)
private def box27686_3_gram883_run0 : Option (Grid 12) := box27686_3_gram883_run0Rows.map Grid.ofRows
private theorem box27686_3_gram883_run0_eq : (box27686_3_gram882_left.bind (run row27686Orientation.signs 6 0x40518173507387a154a1a471)) = box27686_3_gram883_run0 := by decide +kernel

private theorem box27686_3_gram883_run : box27686_3_gram882_left.bind (run row27686Orientation.signs 6 0x40518173507387a154a1a471) = box27686_3_gram883_run0 :=
  box27686_3_gram883_run0_eq

private def box27686_3_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram883_run0 0 0 1 7 (-24570407758657) false).map Grid.toRows)
private def box27686_3_gram883_left : Option (Grid 12) := box27686_3_gram883_leftRows.map Grid.ofRows
private theorem box27686_3_gram883_left_eq : splitChild? row27686Orientation.signs box27686_3_gram883_run0 0 0 1 7 (-24570407758657) false = box27686_3_gram883_left := by decide +kernel

private def box27686_3_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram883_run0 0 0 1 7 (-24570407758657) true).map Grid.toRows)
private def box27686_3_gram883_right : Option (Grid 12) := box27686_3_gram883_rightRows.map Grid.ofRows
private theorem box27686_3_gram883_right_eq : splitChild? row27686Orientation.signs box27686_3_gram883_run0 0 0 1 7 (-24570407758657) true = box27686_3_gram883_right := by decide +kernel

private def box27686_3_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram883_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a08490983063208173a07380739143a072607287a175a154a1a471a37163714371a2717031))).map Grid.toRows)
private def box27686_3_gram884_run0 : Option (Grid 12) := box27686_3_gram884_run0Rows.map Grid.ofRows
private theorem box27686_3_gram884_run0_eq : (box27686_3_gram883_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a08490983063208173a07380739143a072607287a175a154a1a471a37163714371a2717031)) = box27686_3_gram884_run0 := by decide +kernel

private def box27686_3_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram884_run0.bind (run row27686Orientation.signs 17 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472))).map Grid.toRows)
private def box27686_3_gram884_run32 : Option (Grid 12) := box27686_3_gram884_run32Rows.map Grid.ofRows
private theorem box27686_3_gram884_run32_eq : (box27686_3_gram884_run0.bind (run row27686Orientation.signs 17 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472)) = box27686_3_gram884_run32 := by decide +kernel

private theorem box27686_3_gram884_run : box27686_3_gram883_left.bind (run row27686Orientation.signs 49 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a08490983063208173a07380739143a072607287a175a154a1a471a37163714371a2717031) = box27686_3_gram884_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a08490983063208173a07380739143a072607287a175a154a1a471a37163714371a2717031 box27686_3_gram884_run0_eq (box27686_3_gram884_run32_eq)

def box27686_3_gram884 : Tree 12 := .close 49 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a08490983063208173a07380739143a072607287a175a154a1a471a37163714371a2717031
private theorem box27686_3_gram884_checked : box27686_3_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram884_run (by decide +kernel)

private def box27686_3_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram883_right.bind (run row27686Orientation.signs 28 0x8176617587a176212130321021a761a58173a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a271))).map Grid.toRows)
private def box27686_3_gram885_run0 : Option (Grid 12) := box27686_3_gram885_run0Rows.map Grid.ofRows
private theorem box27686_3_gram885_run0_eq : (box27686_3_gram883_right.bind (run row27686Orientation.signs 28 0x8176617587a176212130321021a761a58173a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a271)) = box27686_3_gram885_run0 := by decide +kernel

private theorem box27686_3_gram885_run : box27686_3_gram883_right.bind (run row27686Orientation.signs 28 0x8176617587a176212130321021a761a58173a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a271) = box27686_3_gram885_run0 :=
  box27686_3_gram885_run0_eq

def box27686_3_gram885 : Tree 12 := .close 28 0x8176617587a176212130321021a761a58173a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a271
private theorem box27686_3_gram885_checked : box27686_3_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram883_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram885_run (by decide +kernel)

def box27686_3_gram883 : Tree 12 := .split 6 0x40518173507387a154a1a471 1 7 (-24570407758657) box27686_3_gram884 box27686_3_gram885
private theorem box27686_3_gram883_checked : box27686_3_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram882_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram883_run box27686_3_gram883_left_eq box27686_3_gram883_right_eq box27686_3_gram884_checked box27686_3_gram885_checked

private def box27686_3_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram882_right.bind (run row27686Orientation.signs 28 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371))).map Grid.toRows)
private def box27686_3_gram886_run0 : Option (Grid 12) := box27686_3_gram886_run0Rows.map Grid.ofRows
private theorem box27686_3_gram886_run0_eq : (box27686_3_gram882_right.bind (run row27686Orientation.signs 28 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371)) = box27686_3_gram886_run0 := by decide +kernel

private theorem box27686_3_gram886_run : box27686_3_gram882_right.bind (run row27686Orientation.signs 28 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371) = box27686_3_gram886_run0 :=
  box27686_3_gram886_run0_eq

def box27686_3_gram886 : Tree 12 := .close 28 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371
private theorem box27686_3_gram886_checked : box27686_3_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram882_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram886_run (by decide +kernel)

def box27686_3_gram882 : Tree 12 := .split 6 0xa27332709230213070313270 1 10 (98039955711042) box27686_3_gram883 box27686_3_gram886
private theorem box27686_3_gram882_checked : box27686_3_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram881_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram882_run box27686_3_gram882_left_eq box27686_3_gram882_right_eq box27686_3_gram883_checked box27686_3_gram886_checked

private def box27686_3_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram881_right.bind (run row27686Orientation.signs 32 0x98b69675978386719571876176212130321096b821a786a561a59143a271a6212130321061a5a621983021306120321021a78571a2712130321021a78573807387a1a27195412130321021a7a271213032a76072a37153714371973187317031))).map Grid.toRows)
private def box27686_3_gram887_run0 : Option (Grid 12) := box27686_3_gram887_run0Rows.map Grid.ofRows
private theorem box27686_3_gram887_run0_eq : (box27686_3_gram881_right.bind (run row27686Orientation.signs 32 0x98b69675978386719571876176212130321096b821a786a561a59143a271a6212130321061a5a621983021306120321021a78571a2712130321021a78573807387a1a27195412130321021a7a271213032a76072a37153714371973187317031)) = box27686_3_gram887_run0 := by decide +kernel

private def box27686_3_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram887_run0.bind (run row27686Orientation.signs 16 0x98b69675978386719571876176212130321096b821a786a561a59143a271a621))).map Grid.toRows)
private def box27686_3_gram887_run32 : Option (Grid 12) := box27686_3_gram887_run32Rows.map Grid.ofRows
private theorem box27686_3_gram887_run32_eq : (box27686_3_gram887_run0.bind (run row27686Orientation.signs 16 0x98b69675978386719571876176212130321096b821a786a561a59143a271a621)) = box27686_3_gram887_run32 := by decide +kernel

private theorem box27686_3_gram887_run : box27686_3_gram881_right.bind (run row27686Orientation.signs 48 0x98b69675978386719571876176212130321096b821a786a561a59143a271a6212130321061a5a621983021306120321021a78571a2712130321021a78573807387a1a27195412130321021a7a271213032a76072a37153714371973187317031) = box27686_3_gram887_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69675978386719571876176212130321096b821a786a561a59143a271a6212130321061a5a621983021306120321021a78571a2712130321021a78573807387a1a27195412130321021a7a271213032a76072a37153714371973187317031 box27686_3_gram887_run0_eq (box27686_3_gram887_run32_eq)

def box27686_3_gram887 : Tree 12 := .close 48 0x98b69675978386719571876176212130321096b821a786a561a59143a271a6212130321061a5a621983021306120321021a78571a2712130321021a78573807387a1a27195412130321021a7a271213032a76072a37153714371973187317031
private theorem box27686_3_gram887_checked : box27686_3_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram881_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram887_run (by decide +kernel)

def box27686_3_gram881 : Tree 12 := .split 4 0xa273327075a17031 3 7 (119708405723626) box27686_3_gram882 box27686_3_gram887
private theorem box27686_3_gram881_checked : box27686_3_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram877_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram881_run box27686_3_gram881_left_eq box27686_3_gram881_right_eq box27686_3_gram882_checked box27686_3_gram887_checked

def box27686_3_gram877 : Tree 12 := .split 0 0x0 1 7 (-33923925882866) box27686_3_gram878 box27686_3_gram881
theorem box27686_3_gram877_checked : box27686_3_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram861_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram877_run box27686_3_gram877_left_eq box27686_3_gram877_right_eq box27686_3_gram878_checked box27686_3_gram881_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
