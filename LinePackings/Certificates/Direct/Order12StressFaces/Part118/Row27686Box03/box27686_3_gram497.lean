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
private theorem box27686_3_gram497_run : box27686_3_gram496_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram496_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram496_left

private def box27686_3_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram496_left 0 0 1 7 (-38880622799190) false).map Grid.toRows)
private def box27686_3_gram497_left : Option (Grid 12) := box27686_3_gram497_leftRows.map Grid.ofRows
private theorem box27686_3_gram497_left_eq : splitChild? row27686Orientation.signs box27686_3_gram496_left 0 0 1 7 (-38880622799190) false = box27686_3_gram497_left := by decide +kernel

private def box27686_3_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram496_left 0 0 1 7 (-38880622799190) true).map Grid.toRows)
private def box27686_3_gram497_right : Option (Grid 12) := box27686_3_gram497_rightRows.map Grid.ofRows
private theorem box27686_3_gram497_right_eq : splitChild? row27686Orientation.signs box27686_3_gram496_left 0 0 1 7 (-38880622799190) true = box27686_3_gram497_right := by decide +kernel

private def box27686_3_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram497_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram498_run0 : Option (Grid 12) := box27686_3_gram498_run0Rows.map Grid.ofRows
private theorem box27686_3_gram498_run0_eq : (box27686_3_gram497_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram498_run0 := by decide +kernel

private theorem box27686_3_gram498_run : box27686_3_gram497_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram498_run0 :=
  box27686_3_gram498_run0_eq

private def box27686_3_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram498_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram498_left : Option (Grid 12) := box27686_3_gram498_leftRows.map Grid.ofRows
private theorem box27686_3_gram498_left_eq : splitChild? row27686Orientation.signs box27686_3_gram498_run0 0 0 1 10 (86208089128671) false = box27686_3_gram498_left := by decide +kernel

private def box27686_3_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram498_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram498_right : Option (Grid 12) := box27686_3_gram498_rightRows.map Grid.ofRows
private theorem box27686_3_gram498_right_eq : splitChild? row27686Orientation.signs box27686_3_gram498_run0 0 0 1 10 (86208089128671) true = box27686_3_gram498_right := by decide +kernel

private def box27686_3_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram498_left.bind (run row27686Orientation.signs 19 0x81979174978387a18741973184909174819397839173981091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram499_run0 : Option (Grid 12) := box27686_3_gram499_run0Rows.map Grid.ofRows
private theorem box27686_3_gram499_run0_eq : (box27686_3_gram498_left.bind (run row27686Orientation.signs 19 0x81979174978387a18741973184909174819397839173981091749783984084a7807387a1a471)) = box27686_3_gram499_run0 := by decide +kernel

private theorem box27686_3_gram499_run : box27686_3_gram498_left.bind (run row27686Orientation.signs 19 0x81979174978387a18741973184909174819397839173981091749783984084a7807387a1a471) = box27686_3_gram499_run0 :=
  box27686_3_gram499_run0_eq

def box27686_3_gram499 : Tree 12 := .close 19 0x81979174978387a18741973184909174819397839173981091749783984084a7807387a1a471
private theorem box27686_3_gram499_checked : box27686_3_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram499_run (by decide +kernel)

private def box27686_3_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram498_right.bind (run row27686Orientation.signs 32 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a19871917481939783917387a198719731917481939783917387a198718193978387a198718193917398719731917497839173987197319174978398404031849384734371983043a7807387a1a471a371))).map Grid.toRows)
private def box27686_3_gram500_run0 : Option (Grid 12) := box27686_3_gram500_run0Rows.map Grid.ofRows
private theorem box27686_3_gram500_run0_eq : (box27686_3_gram498_right.bind (run row27686Orientation.signs 32 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a19871917481939783917387a198719731917481939783917387a198718193978387a198718193917398719731917497839173987197319174978398404031849384734371983043a7807387a1a471a371)) = box27686_3_gram500_run0 := by decide +kernel

private def box27686_3_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram500_run0.bind (run row27686Orientation.signs 27 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a19871917481939783917387a198719731))).map Grid.toRows)
private def box27686_3_gram500_run32 : Option (Grid 12) := box27686_3_gram500_run32Rows.map Grid.ofRows
private theorem box27686_3_gram500_run32_eq : (box27686_3_gram500_run0.bind (run row27686Orientation.signs 27 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a19871917481939783917387a198719731)) = box27686_3_gram500_run32 := by decide +kernel

private theorem box27686_3_gram500_run : box27686_3_gram498_right.bind (run row27686Orientation.signs 59 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a19871917481939783917387a198719731917481939783917387a198718193978387a198718193917398719731917497839173987197319174978398404031849384734371983043a7807387a1a471a371) = box27686_3_gram500_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a19871917481939783917387a198719731917481939783917387a198718193978387a198718193917398719731917497839173987197319174978398404031849384734371983043a7807387a1a471a371 box27686_3_gram500_run0_eq (box27686_3_gram500_run32_eq)

private def box27686_3_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram500_run32 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram500_left : Option (Grid 12) := box27686_3_gram500_leftRows.map Grid.ofRows
private theorem box27686_3_gram500_left_eq : splitChild? row27686Orientation.signs box27686_3_gram500_run32 0 0 3 7 (71240777592911) false = box27686_3_gram500_left := by decide +kernel

private def box27686_3_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram500_run32 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram500_right : Option (Grid 12) := box27686_3_gram500_rightRows.map Grid.ofRows
private theorem box27686_3_gram500_right_eq : splitChild? row27686Orientation.signs box27686_3_gram500_run32 0 0 3 7 (71240777592911) true = box27686_3_gram500_right := by decide +kernel

private def box27686_3_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram500_left.bind (run row27686Orientation.signs 32 0x87a187919731819091809810718491749783807387a1809184718741903170318490719491748193978384739173807387a1403198109174819397839173807387a198714371973190317031))).map Grid.toRows)
private def box27686_3_gram501_run0 : Option (Grid 12) := box27686_3_gram501_run0Rows.map Grid.ofRows
private theorem box27686_3_gram501_run0_eq : (box27686_3_gram500_left.bind (run row27686Orientation.signs 32 0x87a187919731819091809810718491749783807387a1809184718741903170318490719491748193978384739173807387a1403198109174819397839173807387a198714371973190317031)) = box27686_3_gram501_run0 := by decide +kernel

private def box27686_3_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram501_run0.bind (run row27686Orientation.signs 6 0x87a187919731819091809810))).map Grid.toRows)
private def box27686_3_gram501_run32 : Option (Grid 12) := box27686_3_gram501_run32Rows.map Grid.ofRows
private theorem box27686_3_gram501_run32_eq : (box27686_3_gram501_run0.bind (run row27686Orientation.signs 6 0x87a187919731819091809810)) = box27686_3_gram501_run32 := by decide +kernel

private theorem box27686_3_gram501_run : box27686_3_gram500_left.bind (run row27686Orientation.signs 38 0x87a187919731819091809810718491749783807387a1809184718741903170318490719491748193978384739173807387a1403198109174819397839173807387a198714371973190317031) = box27686_3_gram501_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x87a187919731819091809810718491749783807387a1809184718741903170318490719491748193978384739173807387a1403198109174819397839173807387a198714371973190317031 box27686_3_gram501_run0_eq (box27686_3_gram501_run32_eq)

def box27686_3_gram501 : Tree 12 := .close 38 0x87a187919731819091809810718491749783807387a1809184718741903170318490719491748193978384739173807387a1403198109174819397839173807387a198714371973190317031
private theorem box27686_3_gram501_checked : box27686_3_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram501_run (by decide +kernel)

private def box27686_3_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram500_right.bind (run row27686Orientation.signs 26 0x987197318190981071949174978391738173807387a180918741903170318490719491748193978384739173807387a198719731))).map Grid.toRows)
private def box27686_3_gram502_run0 : Option (Grid 12) := box27686_3_gram502_run0Rows.map Grid.ofRows
private theorem box27686_3_gram502_run0_eq : (box27686_3_gram500_right.bind (run row27686Orientation.signs 26 0x987197318190981071949174978391738173807387a180918741903170318490719491748193978384739173807387a198719731)) = box27686_3_gram502_run0 := by decide +kernel

private theorem box27686_3_gram502_run : box27686_3_gram500_right.bind (run row27686Orientation.signs 26 0x987197318190981071949174978391738173807387a180918741903170318490719491748193978384739173807387a198719731) = box27686_3_gram502_run0 :=
  box27686_3_gram502_run0_eq

def box27686_3_gram502 : Tree 12 := .close 26 0x987197318190981071949174978391738173807387a180918741903170318490719491748193978384739173807387a198719731
private theorem box27686_3_gram502_checked : box27686_3_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram500_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram502_run (by decide +kernel)

def box27686_3_gram500 : Tree 12 := .split 59 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a19871917481939783917387a198719731917481939783917387a198718193978387a198718193917398719731917497839173987197319174978398404031849384734371983043a7807387a1a471a371 3 7 (71240777592911) box27686_3_gram501 box27686_3_gram502
private theorem box27686_3_gram500_checked : box27686_3_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram500_run box27686_3_gram500_left_eq box27686_3_gram500_right_eq box27686_3_gram501_checked box27686_3_gram502_checked

def box27686_3_gram498 : Tree 12 := .split 2 0x84717031 1 10 (86208089128671) box27686_3_gram499 box27686_3_gram500
private theorem box27686_3_gram498_checked : box27686_3_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram497_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram498_run box27686_3_gram498_left_eq box27686_3_gram498_right_eq box27686_3_gram499_checked box27686_3_gram500_checked

private def box27686_3_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram497_right.bind (run row27686Orientation.signs 5 0x32102173213032102173))).map Grid.toRows)
private def box27686_3_gram503_run0 : Option (Grid 12) := box27686_3_gram503_run0Rows.map Grid.ofRows
private theorem box27686_3_gram503_run0_eq : (box27686_3_gram497_right.bind (run row27686Orientation.signs 5 0x32102173213032102173)) = box27686_3_gram503_run0 := by decide +kernel

private theorem box27686_3_gram503_run : box27686_3_gram497_right.bind (run row27686Orientation.signs 5 0x32102173213032102173) = box27686_3_gram503_run0 :=
  box27686_3_gram503_run0_eq

private def box27686_3_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram503_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram503_left : Option (Grid 12) := box27686_3_gram503_leftRows.map Grid.ofRows
private theorem box27686_3_gram503_left_eq : splitChild? row27686Orientation.signs box27686_3_gram503_run0 0 0 1 10 (86208089128671) false = box27686_3_gram503_left := by decide +kernel

private def box27686_3_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram503_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram503_right : Option (Grid 12) := box27686_3_gram503_rightRows.map Grid.ofRows
private theorem box27686_3_gram503_right_eq : splitChild? row27686Orientation.signs box27686_3_gram503_run0 0 0 1 10 (86208089128671) true = box27686_3_gram503_right := by decide +kernel

private def box27686_3_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram503_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_3_gram504_run0 : Option (Grid 12) := box27686_3_gram504_run0Rows.map Grid.ofRows
private theorem box27686_3_gram504_run0_eq : (box27686_3_gram503_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_3_gram504_run0 := by decide +kernel

private theorem box27686_3_gram504_run : box27686_3_gram503_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_3_gram504_run0 :=
  box27686_3_gram504_run0_eq

private def box27686_3_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram504_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram504_left : Option (Grid 12) := box27686_3_gram504_leftRows.map Grid.ofRows
private theorem box27686_3_gram504_left_eq : splitChild? row27686Orientation.signs box27686_3_gram504_run0 0 0 3 7 (71240777592911) false = box27686_3_gram504_left := by decide +kernel

private def box27686_3_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram504_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram504_right : Option (Grid 12) := box27686_3_gram504_rightRows.map Grid.ofRows
private theorem box27686_3_gram504_right_eq : splitChild? row27686Orientation.signs box27686_3_gram504_run0 0 0 3 7 (71240777592911) true = box27686_3_gram504_right := by decide +kernel

private def box27686_3_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram504_left.bind (run row27686Orientation.signs 32 0x607276536320978352736072321076539830213063203210607270322130321081738073765387a1213063203210923021303210817321736072703253717031))).map Grid.toRows)
private def box27686_3_gram505_run0 : Option (Grid 12) := box27686_3_gram505_run0Rows.map Grid.ofRows
private theorem box27686_3_gram505_run0_eq : (box27686_3_gram504_left.bind (run row27686Orientation.signs 32 0x607276536320978352736072321076539830213063203210607270322130321081738073765387a1213063203210923021303210817321736072703253717031)) = box27686_3_gram505_run0 := by decide +kernel

private theorem box27686_3_gram505_run : box27686_3_gram504_left.bind (run row27686Orientation.signs 32 0x607276536320978352736072321076539830213063203210607270322130321081738073765387a1213063203210923021303210817321736072703253717031) = box27686_3_gram505_run0 :=
  box27686_3_gram505_run0_eq

private def box27686_3_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram505_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram505_left : Option (Grid 12) := box27686_3_gram505_leftRows.map Grid.ofRows
private theorem box27686_3_gram505_left_eq : splitChild? row27686Orientation.signs box27686_3_gram505_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram505_left := by decide +kernel

private def box27686_3_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram505_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram505_right : Option (Grid 12) := box27686_3_gram505_rightRows.map Grid.ofRows
private theorem box27686_3_gram505_right_eq : splitChild? row27686Orientation.signs box27686_3_gram505_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram505_right := by decide +kernel

private def box27686_3_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram505_left.bind (run row27686Orientation.signs 32 0x965363729562763296719571927176519731762161a996b863a886a561a5a685a9749174a98397838573a6538653765363529871857153719731918091745273807387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_3_gram506_run0 : Option (Grid 12) := box27686_3_gram506_run0Rows.map Grid.ofRows
private theorem box27686_3_gram506_run0_eq : (box27686_3_gram505_left.bind (run row27686Orientation.signs 32 0x965363729562763296719571927176519731762161a996b863a886a561a5a685a9749174a98397838573a6538653765363529871857153719731918091745273807387a175a1a471a37153717031)) = box27686_3_gram506_run0 := by decide +kernel

private def box27686_3_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram506_run0.bind (run row27686Orientation.signs 7 0x9653637295627632967195719271))).map Grid.toRows)
private def box27686_3_gram506_run32 : Option (Grid 12) := box27686_3_gram506_run32Rows.map Grid.ofRows
private theorem box27686_3_gram506_run32_eq : (box27686_3_gram506_run0.bind (run row27686Orientation.signs 7 0x9653637295627632967195719271)) = box27686_3_gram506_run32 := by decide +kernel

private theorem box27686_3_gram506_run : box27686_3_gram505_left.bind (run row27686Orientation.signs 39 0x965363729562763296719571927176519731762161a996b863a886a561a5a685a9749174a98397838573a6538653765363529871857153719731918091745273807387a175a1a471a37153717031) = box27686_3_gram506_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x965363729562763296719571927176519731762161a996b863a886a561a5a685a9749174a98397838573a6538653765363529871857153719731918091745273807387a175a1a471a37153717031 box27686_3_gram506_run0_eq (box27686_3_gram506_run32_eq)

def box27686_3_gram506 : Tree 12 := .close 39 0x965363729562763296719571927176519731762161a996b863a886a561a5a685a9749174a98397838573a6538653765363529871857153719731918091745273807387a175a1a471a37153717031
private theorem box27686_3_gram506_checked : box27686_3_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram506_run (by decide +kernel)

private def box27686_3_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram505_right.bind (run row27686Orientation.signs 22 0x5286867585738273527387a18671857176212130321061a581732173a6537653635287a175a1a37153716320))).map Grid.toRows)
private def box27686_3_gram507_run0 : Option (Grid 12) := box27686_3_gram507_run0Rows.map Grid.ofRows
private theorem box27686_3_gram507_run0_eq : (box27686_3_gram505_right.bind (run row27686Orientation.signs 22 0x5286867585738273527387a18671857176212130321061a581732173a6537653635287a175a1a37153716320)) = box27686_3_gram507_run0 := by decide +kernel

private theorem box27686_3_gram507_run : box27686_3_gram505_right.bind (run row27686Orientation.signs 22 0x5286867585738273527387a18671857176212130321061a581732173a6537653635287a175a1a37153716320) = box27686_3_gram507_run0 :=
  box27686_3_gram507_run0_eq

def box27686_3_gram507 : Tree 12 := .close 22 0x5286867585738273527387a18671857176212130321061a581732173a6537653635287a175a1a37153716320
private theorem box27686_3_gram507_checked : box27686_3_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram507_run (by decide +kernel)

def box27686_3_gram505 : Tree 12 := .split 32 0x607276536320978352736072321076539830213063203210607270322130321081738073765387a1213063203210923021303210817321736072703253717031 1 7 (-27048756216819) box27686_3_gram506 box27686_3_gram507
private theorem box27686_3_gram505_checked : box27686_3_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram504_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram505_run box27686_3_gram505_left_eq box27686_3_gram505_right_eq box27686_3_gram506_checked box27686_3_gram507_checked

private def box27686_3_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram504_right.bind (run row27686Orientation.signs 9 0x978321303210983021308173217380737031))).map Grid.toRows)
private def box27686_3_gram508_run0 : Option (Grid 12) := box27686_3_gram508_run0Rows.map Grid.ofRows
private theorem box27686_3_gram508_run0_eq : (box27686_3_gram504_right.bind (run row27686Orientation.signs 9 0x978321303210983021308173217380737031)) = box27686_3_gram508_run0 := by decide +kernel

private theorem box27686_3_gram508_run : box27686_3_gram504_right.bind (run row27686Orientation.signs 9 0x978321303210983021308173217380737031) = box27686_3_gram508_run0 :=
  box27686_3_gram508_run0_eq

private def box27686_3_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram508_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram508_left : Option (Grid 12) := box27686_3_gram508_leftRows.map Grid.ofRows
private theorem box27686_3_gram508_left_eq : splitChild? row27686Orientation.signs box27686_3_gram508_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram508_left := by decide +kernel

private def box27686_3_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram508_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram508_right : Option (Grid 12) := box27686_3_gram508_rightRows.map Grid.ofRows
private theorem box27686_3_gram508_right_eq : splitChild? row27686Orientation.signs box27686_3_gram508_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram508_right := by decide +kernel

private def box27686_3_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram508_left.bind (run row27686Orientation.signs 32 0xa198a987a97498749174817497839183817387a1a4818471874197318490917481939783918391738173807387a19871847187419731903140319180917484938193a983978384a198714371973184a084909180981043a791748173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_3_gram509_run0 : Option (Grid 12) := box27686_3_gram509_run0Rows.map Grid.ofRows
private theorem box27686_3_gram509_run0_eq : (box27686_3_gram508_left.bind (run row27686Orientation.signs 32 0xa198a987a97498749174817497839183817387a1a4818471874197318490917481939783918391738173807387a19871847187419731903140319180917484938193a983978384a198714371973184a084909180981043a791748173a073807387a1a471a3717031)) = box27686_3_gram509_run0 := by decide +kernel

private def box27686_3_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram509_run0.bind (run row27686Orientation.signs 20 0xa198a987a97498749174817497839183817387a1a481847187419731849091748193978391839173))).map Grid.toRows)
private def box27686_3_gram509_run32 : Option (Grid 12) := box27686_3_gram509_run32Rows.map Grid.ofRows
private theorem box27686_3_gram509_run32_eq : (box27686_3_gram509_run0.bind (run row27686Orientation.signs 20 0xa198a987a97498749174817497839183817387a1a481847187419731849091748193978391839173)) = box27686_3_gram509_run32 := by decide +kernel

private theorem box27686_3_gram509_run : box27686_3_gram508_left.bind (run row27686Orientation.signs 52 0xa198a987a97498749174817497839183817387a1a4818471874197318490917481939783918391738173807387a19871847187419731903140319180917484938193a983978384a198714371973184a084909180981043a791748173a073807387a1a471a3717031) = box27686_3_gram509_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa198a987a97498749174817497839183817387a1a4818471874197318490917481939783918391738173807387a19871847187419731903140319180917484938193a983978384a198714371973184a084909180981043a791748173a073807387a1a471a3717031 box27686_3_gram509_run0_eq (box27686_3_gram509_run32_eq)

def box27686_3_gram509 : Tree 12 := .close 52 0xa198a987a97498749174817497839183817387a1a4818471874197318490917481939783918391738173807387a19871847187419731903140319180917484938193a983978384a198714371973184a084909180981043a791748173a073807387a1a471a3717031
private theorem box27686_3_gram509_checked : box27686_3_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram509_run (by decide +kernel)

private def box27686_3_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram508_right.bind (run row27686Orientation.signs 32 0x826121306187218661a5a68586756175826576328671762163a886a561a5a68585738273a65386537653635287a185716320321052738173607287a15371213032108173217387a175a1a3717651))).map Grid.toRows)
private def box27686_3_gram510_run0 : Option (Grid 12) := box27686_3_gram510_run0Rows.map Grid.ofRows
private theorem box27686_3_gram510_run0_eq : (box27686_3_gram508_right.bind (run row27686Orientation.signs 32 0x826121306187218661a5a68586756175826576328671762163a886a561a5a68585738273a65386537653635287a185716320321052738173607287a15371213032108173217387a175a1a3717651)) = box27686_3_gram510_run0 := by decide +kernel

private def box27686_3_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram510_run0.bind (run row27686Orientation.signs 7 0x826121306187218661a5a6858675))).map Grid.toRows)
private def box27686_3_gram510_run32 : Option (Grid 12) := box27686_3_gram510_run32Rows.map Grid.ofRows
private theorem box27686_3_gram510_run32_eq : (box27686_3_gram510_run0.bind (run row27686Orientation.signs 7 0x826121306187218661a5a6858675)) = box27686_3_gram510_run32 := by decide +kernel

private theorem box27686_3_gram510_run : box27686_3_gram508_right.bind (run row27686Orientation.signs 39 0x826121306187218661a5a68586756175826576328671762163a886a561a5a68585738273a65386537653635287a185716320321052738173607287a15371213032108173217387a175a1a3717651) = box27686_3_gram510_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826121306187218661a5a68586756175826576328671762163a886a561a5a68585738273a65386537653635287a185716320321052738173607287a15371213032108173217387a175a1a3717651 box27686_3_gram510_run0_eq (box27686_3_gram510_run32_eq)

def box27686_3_gram510 : Tree 12 := .close 39 0x826121306187218661a5a68586756175826576328671762163a886a561a5a68585738273a65386537653635287a185716320321052738173607287a15371213032108173217387a175a1a3717651
private theorem box27686_3_gram510_checked : box27686_3_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram508_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram510_run (by decide +kernel)

def box27686_3_gram508 : Tree 12 := .split 9 0x978321303210983021308173217380737031 1 7 (-27048756216819) box27686_3_gram509 box27686_3_gram510
private theorem box27686_3_gram508_checked : box27686_3_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram504_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram508_run box27686_3_gram508_left_eq box27686_3_gram508_right_eq box27686_3_gram509_checked box27686_3_gram510_checked

def box27686_3_gram504 : Tree 12 := .split 2 0x87a175a1 3 7 (71240777592911) box27686_3_gram505 box27686_3_gram508
private theorem box27686_3_gram504_checked : box27686_3_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram503_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram504_run box27686_3_gram504_left_eq box27686_3_gram504_right_eq box27686_3_gram505_checked box27686_3_gram508_checked

private def box27686_3_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram503_right.bind (run row27686Orientation.signs 2 0x847175a1))).map Grid.toRows)
private def box27686_3_gram511_run0 : Option (Grid 12) := box27686_3_gram511_run0Rows.map Grid.ofRows
private theorem box27686_3_gram511_run0_eq : (box27686_3_gram503_right.bind (run row27686Orientation.signs 2 0x847175a1)) = box27686_3_gram511_run0 := by decide +kernel

private theorem box27686_3_gram511_run : box27686_3_gram503_right.bind (run row27686Orientation.signs 2 0x847175a1) = box27686_3_gram511_run0 :=
  box27686_3_gram511_run0_eq

private def box27686_3_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram511_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram511_left : Option (Grid 12) := box27686_3_gram511_leftRows.map Grid.ofRows
private theorem box27686_3_gram511_left_eq : splitChild? row27686Orientation.signs box27686_3_gram511_run0 0 0 3 7 (71240777592911) false = box27686_3_gram511_left := by decide +kernel

private def box27686_3_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram511_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram511_right : Option (Grid 12) := box27686_3_gram511_rightRows.map Grid.ofRows
private theorem box27686_3_gram511_right_eq : splitChild? row27686Orientation.signs box27686_3_gram511_run0 0 0 3 7 (71240777592911) true = box27686_3_gram511_right := by decide +kernel

private def box27686_3_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram511_left.bind (run row27686Orientation.signs 32 0x218661758173618287328671826176216175827387a186717621321061a5817387a1a62161a5a273a65376536352213063203210527381736072703287a121303210217376536372a37153717031))).map Grid.toRows)
private def box27686_3_gram512_run0 : Option (Grid 12) := box27686_3_gram512_run0Rows.map Grid.ofRows
private theorem box27686_3_gram512_run0_eq : (box27686_3_gram511_left.bind (run row27686Orientation.signs 32 0x218661758173618287328671826176216175827387a186717621321061a5817387a1a62161a5a273a65376536352213063203210527381736072703287a121303210217376536372a37153717031)) = box27686_3_gram512_run0 := by decide +kernel

private def box27686_3_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram512_run0.bind (run row27686Orientation.signs 7 0x2186617581736182873286718261))).map Grid.toRows)
private def box27686_3_gram512_run32 : Option (Grid 12) := box27686_3_gram512_run32Rows.map Grid.ofRows
private theorem box27686_3_gram512_run32_eq : (box27686_3_gram512_run0.bind (run row27686Orientation.signs 7 0x2186617581736182873286718261)) = box27686_3_gram512_run32 := by decide +kernel

private theorem box27686_3_gram512_run : box27686_3_gram511_left.bind (run row27686Orientation.signs 39 0x218661758173618287328671826176216175827387a186717621321061a5817387a1a62161a5a273a65376536352213063203210527381736072703287a121303210217376536372a37153717031) = box27686_3_gram512_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x218661758173618287328671826176216175827387a186717621321061a5817387a1a62161a5a273a65376536352213063203210527381736072703287a121303210217376536372a37153717031 box27686_3_gram512_run0_eq (box27686_3_gram512_run32_eq)

def box27686_3_gram512 : Tree 12 := .close 39 0x218661758173618287328671826176216175827387a186717621321061a5817387a1a62161a5a273a65376536352213063203210527381736072703287a121303210217376536372a37153717031
private theorem box27686_3_gram512_checked : box27686_3_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram511_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram512_run (by decide +kernel)

private def box27686_3_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram511_right.bind (run row27686Orientation.signs 8 0x8173807387a132109230213021737031))).map Grid.toRows)
private def box27686_3_gram513_run0 : Option (Grid 12) := box27686_3_gram513_run0Rows.map Grid.ofRows
private theorem box27686_3_gram513_run0_eq : (box27686_3_gram511_right.bind (run row27686Orientation.signs 8 0x8173807387a132109230213021737031)) = box27686_3_gram513_run0 := by decide +kernel

private theorem box27686_3_gram513_run : box27686_3_gram511_right.bind (run row27686Orientation.signs 8 0x8173807387a132109230213021737031) = box27686_3_gram513_run0 :=
  box27686_3_gram513_run0_eq

private def box27686_3_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram513_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram513_left : Option (Grid 12) := box27686_3_gram513_leftRows.map Grid.ofRows
private theorem box27686_3_gram513_left_eq : splitChild? row27686Orientation.signs box27686_3_gram513_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram513_left := by decide +kernel

private def box27686_3_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram513_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram513_right : Option (Grid 12) := box27686_3_gram513_rightRows.map Grid.ofRows
private theorem box27686_3_gram513_right_eq : splitChild? row27686Orientation.signs box27686_3_gram513_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram513_right := by decide +kernel

private def box27686_3_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram513_left.bind (run row27686Orientation.signs 32 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a273807387a184a1984081939173403184a0984091748493a9839783847387a1537143714031984084a743a78173a0738073a07287a175a1a471a3714371703184909830))).map Grid.toRows)
private def box27686_3_gram514_run0 : Option (Grid 12) := box27686_3_gram514_run0Rows.map Grid.ofRows
private theorem box27686_3_gram514_run0_eq : (box27686_3_gram513_left.bind (run row27686Orientation.signs 32 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a273807387a184a1984081939173403184a0984091748493a9839783847387a1537143714031984084a743a78173a0738073a07287a175a1a471a3714371703184909830)) = box27686_3_gram514_run0 := by decide +kernel

private def box27686_3_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram514_run0.bind (run row27686Orientation.signs 32 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a2738073))).map Grid.toRows)
private def box27686_3_gram514_run32 : Option (Grid 12) := box27686_3_gram514_run32Rows.map Grid.ofRows
private theorem box27686_3_gram514_run32_eq : (box27686_3_gram514_run0.bind (run row27686Orientation.signs 32 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a2738073)) = box27686_3_gram514_run32 := by decide +kernel

private def box27686_3_gram514_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram514_run32.bind (run row27686Orientation.signs 32 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183))).map Grid.toRows)
private def box27686_3_gram514_run64 : Option (Grid 12) := box27686_3_gram514_run64Rows.map Grid.ofRows
private theorem box27686_3_gram514_run64_eq : (box27686_3_gram514_run32.bind (run row27686Orientation.signs 32 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183)) = box27686_3_gram514_run64 := by decide +kernel

private def box27686_3_gram514_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram514_run64.bind (run row27686Orientation.signs 15 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741))).map Grid.toRows)
private def box27686_3_gram514_run96 : Option (Grid 12) := box27686_3_gram514_run96Rows.map Grid.ofRows
private theorem box27686_3_gram514_run96_eq : (box27686_3_gram514_run64.bind (run row27686Orientation.signs 15 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741)) = box27686_3_gram514_run96 := by decide +kernel

private theorem box27686_3_gram514_run : box27686_3_gram513_left.bind (run row27686Orientation.signs 111 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a273807387a184a1984081939173403184a0984091748493a9839783847387a1537143714031984084a743a78173a0738073a07287a175a1a471a3714371703184909830) = box27686_3_gram514_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a273807387a184a1984081939173403184a0984091748493a9839783847387a1537143714031984084a743a78173a0738073a07287a175a1a471a3714371703184909830 box27686_3_gram514_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a2738073 box27686_3_gram514_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183 box27686_3_gram514_run64_eq (box27686_3_gram514_run96_eq)))

def box27686_3_gram514 : Tree 12 := .close 111 0x52b3b253b562b5323210b398b29752b6b26597835273217387a1b7818741973192a084909840b597b297b1849174819397839173807387a1b78195718471874195419731903192a0849098403210b198b197b184a974917481939783b183a273917321738073a07287a1b781847197319031849098403210b398b794b1849174b1938193978391732173807387a1847190319840917481939783a273807387a184a1984081939173403184a0984091748493a9839783847387a1537143714031984084a743a78173a0738073a07287a175a1a471a3714371703184909830
private theorem box27686_3_gram514_checked : box27686_3_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram513_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram514_run (by decide +kernel)

private def box27686_3_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram513_right.bind (run row27686Orientation.signs 32 0x73627681321063a8a68561758573817387a1a671867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031))).map Grid.toRows)
private def box27686_3_gram515_run0 : Option (Grid 12) := box27686_3_gram515_run0Rows.map Grid.ofRows
private theorem box27686_3_gram515_run0_eq : (box27686_3_gram513_right.bind (run row27686Orientation.signs 32 0x73627681321063a8a68561758573817387a1a671867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031)) = box27686_3_gram515_run0 := by decide +kernel

private def box27686_3_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram515_run0.bind (run row27686Orientation.signs 2 0x73627681))).map Grid.toRows)
private def box27686_3_gram515_run32 : Option (Grid 12) := box27686_3_gram515_run32Rows.map Grid.ofRows
private theorem box27686_3_gram515_run32_eq : (box27686_3_gram515_run0.bind (run row27686Orientation.signs 2 0x73627681)) = box27686_3_gram515_run32 := by decide +kernel

private theorem box27686_3_gram515_run : box27686_3_gram513_right.bind (run row27686Orientation.signs 34 0x73627681321063a8a68561758573817387a1a671867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031) = box27686_3_gram515_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x73627681321063a8a68561758573817387a1a671867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031 box27686_3_gram515_run0_eq (box27686_3_gram515_run32_eq)

def box27686_3_gram515 : Tree 12 := .close 34 0x73627681321063a8a68561758573817387a1a671867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031
private theorem box27686_3_gram515_checked : box27686_3_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram513_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram515_run (by decide +kernel)

def box27686_3_gram513 : Tree 12 := .split 8 0x8173807387a132109230213021737031 1 7 (-27048756216819) box27686_3_gram514 box27686_3_gram515
private theorem box27686_3_gram513_checked : box27686_3_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram513_run box27686_3_gram513_left_eq box27686_3_gram513_right_eq box27686_3_gram514_checked box27686_3_gram515_checked

def box27686_3_gram511 : Tree 12 := .split 2 0x847175a1 3 7 (71240777592911) box27686_3_gram512 box27686_3_gram513
private theorem box27686_3_gram511_checked : box27686_3_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram511_run box27686_3_gram511_left_eq box27686_3_gram511_right_eq box27686_3_gram512_checked box27686_3_gram513_checked

def box27686_3_gram503 : Tree 12 := .split 5 0x32102173213032102173 1 10 (86208089128671) box27686_3_gram504 box27686_3_gram511
private theorem box27686_3_gram503_checked : box27686_3_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram497_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram503_run box27686_3_gram503_left_eq box27686_3_gram503_right_eq box27686_3_gram504_checked box27686_3_gram511_checked

def box27686_3_gram497 : Tree 12 := .split 0 0x0 1 7 (-38880622799190) box27686_3_gram498 box27686_3_gram503
theorem box27686_3_gram497_checked : box27686_3_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram496_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram497_run box27686_3_gram497_left_eq box27686_3_gram497_right_eq box27686_3_gram498_checked box27686_3_gram503_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
