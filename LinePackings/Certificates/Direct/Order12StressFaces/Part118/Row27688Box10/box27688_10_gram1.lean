module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.Bounds

/-! # Gram checks for row 27688 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram0_left.bind (run row27688Orientation.signs 7 0x3210a17221303210213032717531))).map Grid.toRows)
private def box27688_10_gram1_run0 : Option (Grid 12) := box27688_10_gram1_run0Rows.map Grid.ofRows
private theorem box27688_10_gram1_run0_eq : (box27688_10_gram0_left.bind (run row27688Orientation.signs 7 0x3210a17221303210213032717531)) = box27688_10_gram1_run0 := by decide +kernel

private theorem box27688_10_gram1_run : box27688_10_gram0_left.bind (run row27688Orientation.signs 7 0x3210a17221303210213032717531) = box27688_10_gram1_run0 :=
  box27688_10_gram1_run0_eq

private def box27688_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram1_run0 0 0 3 7 (75960860129114) false).map Grid.toRows)
private def box27688_10_gram1_left : Option (Grid 12) := box27688_10_gram1_leftRows.map Grid.ofRows
private theorem box27688_10_gram1_left_eq : splitChild? row27688Orientation.signs box27688_10_gram1_run0 0 0 3 7 (75960860129114) false = box27688_10_gram1_left := by decide +kernel

private def box27688_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram1_run0 0 0 3 7 (75960860129114) true).map Grid.toRows)
private def box27688_10_gram1_right : Option (Grid 12) := box27688_10_gram1_rightRows.map Grid.ofRows
private theorem box27688_10_gram1_right_eq : splitChild? row27688Orientation.signs box27688_10_gram1_run0 0 0 3 7 (75960860129114) true = box27688_10_gram1_right := by decide +kernel

private theorem box27688_10_gram2_run : box27688_10_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram1_left

private def box27688_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram1_left 0 0 1 7 (-150127463880537) false).map Grid.toRows)
private def box27688_10_gram2_left : Option (Grid 12) := box27688_10_gram2_leftRows.map Grid.ofRows
private theorem box27688_10_gram2_left_eq : splitChild? row27688Orientation.signs box27688_10_gram1_left 0 0 1 7 (-150127463880537) false = box27688_10_gram2_left := by decide +kernel

private def box27688_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram1_left 0 0 1 7 (-150127463880537) true).map Grid.toRows)
private def box27688_10_gram2_right : Option (Grid 12) := box27688_10_gram2_rightRows.map Grid.ofRows
private theorem box27688_10_gram2_right_eq : splitChild? row27688Orientation.signs box27688_10_gram1_left 0 0 1 7 (-150127463880537) true = box27688_10_gram2_right := by decide +kernel

private def box27688_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram2_left.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_10_gram3_run0 : Option (Grid 12) := box27688_10_gram3_run0Rows.map Grid.ofRows
private theorem box27688_10_gram3_run0_eq : (box27688_10_gram2_left.bind (run row27688Orientation.signs 1 0x3271)) = box27688_10_gram3_run0 := by decide +kernel

private theorem box27688_10_gram3_run : box27688_10_gram2_left.bind (run row27688Orientation.signs 1 0x3271) = box27688_10_gram3_run0 :=
  box27688_10_gram3_run0_eq

def box27688_10_gram3 : Tree 12 := .close 1 0x3271
private theorem box27688_10_gram3_checked : box27688_10_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram3_run (by decide +kernel)

private theorem box27688_10_gram4_run : box27688_10_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram2_right

private def box27688_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram2_right 0 0 3 7 (50183289496682) false).map Grid.toRows)
private def box27688_10_gram4_left : Option (Grid 12) := box27688_10_gram4_leftRows.map Grid.ofRows
private theorem box27688_10_gram4_left_eq : splitChild? row27688Orientation.signs box27688_10_gram2_right 0 0 3 7 (50183289496682) false = box27688_10_gram4_left := by decide +kernel

private def box27688_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram2_right 0 0 3 7 (50183289496682) true).map Grid.toRows)
private def box27688_10_gram4_right : Option (Grid 12) := box27688_10_gram4_rightRows.map Grid.ofRows
private theorem box27688_10_gram4_right_eq : splitChild? row27688Orientation.signs box27688_10_gram2_right 0 0 3 7 (50183289496682) true = box27688_10_gram4_right := by decide +kernel

private theorem box27688_10_gram5_run : box27688_10_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram4_left

private def box27688_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram4_left 0 0 1 7 (-132546323411275) false).map Grid.toRows)
private def box27688_10_gram5_left : Option (Grid 12) := box27688_10_gram5_leftRows.map Grid.ofRows
private theorem box27688_10_gram5_left_eq : splitChild? row27688Orientation.signs box27688_10_gram4_left 0 0 1 7 (-132546323411275) false = box27688_10_gram5_left := by decide +kernel

private def box27688_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram4_left 0 0 1 7 (-132546323411275) true).map Grid.toRows)
private def box27688_10_gram5_right : Option (Grid 12) := box27688_10_gram5_rightRows.map Grid.ofRows
private theorem box27688_10_gram5_right_eq : splitChild? row27688Orientation.signs box27688_10_gram4_left 0 0 1 7 (-132546323411275) true = box27688_10_gram5_right := by decide +kernel

private def box27688_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram5_left.bind (run row27688Orientation.signs 26 0x32109073403153216021974021303210437242714031213032102130321043724271423143702130321021304371327175317031))).map Grid.toRows)
private def box27688_10_gram6_run0 : Option (Grid 12) := box27688_10_gram6_run0Rows.map Grid.ofRows
private theorem box27688_10_gram6_run0_eq : (box27688_10_gram5_left.bind (run row27688Orientation.signs 26 0x32109073403153216021974021303210437242714031213032102130321043724271423143702130321021304371327175317031)) = box27688_10_gram6_run0 := by decide +kernel

private theorem box27688_10_gram6_run : box27688_10_gram5_left.bind (run row27688Orientation.signs 26 0x32109073403153216021974021303210437242714031213032102130321043724271423143702130321021304371327175317031) = box27688_10_gram6_run0 :=
  box27688_10_gram6_run0_eq

private def box27688_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram6_run0 0 0 3 7 (37294504180466) false).map Grid.toRows)
private def box27688_10_gram6_left : Option (Grid 12) := box27688_10_gram6_leftRows.map Grid.ofRows
private theorem box27688_10_gram6_left_eq : splitChild? row27688Orientation.signs box27688_10_gram6_run0 0 0 3 7 (37294504180466) false = box27688_10_gram6_left := by decide +kernel

private def box27688_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram6_run0 0 0 3 7 (37294504180466) true).map Grid.toRows)
private def box27688_10_gram6_right : Option (Grid 12) := box27688_10_gram6_rightRows.map Grid.ofRows
private theorem box27688_10_gram6_right_eq : splitChild? row27688Orientation.signs box27688_10_gram6_run0 0 0 3 7 (37294504180466) true = box27688_10_gram6_right := by decide +kernel

private def box27688_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram6_left.bind (run row27688Orientation.signs 32 0xb763b75376325321632063b7b39752b6b276b36576b375a3b573b2736073763253219740632063b9b397b37575a352a396739073607375637632403163219740a38761739073437170314031437097406320))).map Grid.toRows)
private def box27688_10_gram7_run0 : Option (Grid 12) := box27688_10_gram7_run0Rows.map Grid.ofRows
private theorem box27688_10_gram7_run0_eq : (box27688_10_gram6_left.bind (run row27688Orientation.signs 32 0xb763b75376325321632063b7b39752b6b276b36576b375a3b573b2736073763253219740632063b9b397b37575a352a396739073607375637632403163219740a38761739073437170314031437097406320)) = box27688_10_gram7_run0 := by decide +kernel

private def box27688_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram7_run0.bind (run row27688Orientation.signs 9 0xb763b75376325321632063b7b39752b6b276))).map Grid.toRows)
private def box27688_10_gram7_run32 : Option (Grid 12) := box27688_10_gram7_run32Rows.map Grid.ofRows
private theorem box27688_10_gram7_run32_eq : (box27688_10_gram7_run0.bind (run row27688Orientation.signs 9 0xb763b75376325321632063b7b39752b6b276)) = box27688_10_gram7_run32 := by decide +kernel

private theorem box27688_10_gram7_run : box27688_10_gram6_left.bind (run row27688Orientation.signs 41 0xb763b75376325321632063b7b39752b6b276b36576b375a3b573b2736073763253219740632063b9b397b37575a352a396739073607375637632403163219740a38761739073437170314031437097406320) = box27688_10_gram7_run32 :=
  run_from_eq row27688Orientation.signs 32 9 0xb763b75376325321632063b7b39752b6b276b36576b375a3b573b2736073763253219740632063b9b397b37575a352a396739073607375637632403163219740a38761739073437170314031437097406320 box27688_10_gram7_run0_eq (box27688_10_gram7_run32_eq)

def box27688_10_gram7 : Tree 12 := .close 41 0xb763b75376325321632063b7b39752b6b276b36576b375a3b573b2736073763253219740632063b9b397b37575a352a396739073607375637632403163219740a38761739073437170314031437097406320
private theorem box27688_10_gram7_checked : box27688_10_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram7_run (by decide +kernel)

private def box27688_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387))).map Grid.toRows)
private def box27688_10_gram8_run0 : Option (Grid 12) := box27688_10_gram8_run0Rows.map Grid.ofRows
private theorem box27688_10_gram8_run0_eq : (box27688_10_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387)) = box27688_10_gram8_run0 := by decide +kernel

private theorem box27688_10_gram8_run : box27688_10_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387) = box27688_10_gram8_run0 :=
  box27688_10_gram8_run0_eq

def box27688_10_gram8 : Tree 12 := .close 2 0x53a7a387
private theorem box27688_10_gram8_checked : box27688_10_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram8_run (by decide +kernel)

def box27688_10_gram6 : Tree 12 := .split 26 0x32109073403153216021974021303210437242714031213032102130321043724271423143702130321021304371327175317031 3 7 (37294504180466) box27688_10_gram7 box27688_10_gram8
private theorem box27688_10_gram6_checked : box27688_10_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram6_run box27688_10_gram6_left_eq box27688_10_gram6_right_eq box27688_10_gram7_checked box27688_10_gram8_checked

private theorem box27688_10_gram9_run : box27688_10_gram5_right.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram5_right :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram5_right

private def box27688_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram5_right 0 0 3 7 (37294504180466) false).map Grid.toRows)
private def box27688_10_gram9_left : Option (Grid 12) := box27688_10_gram9_leftRows.map Grid.ofRows
private theorem box27688_10_gram9_left_eq : splitChild? row27688Orientation.signs box27688_10_gram5_right 0 0 3 7 (37294504180466) false = box27688_10_gram9_left := by decide +kernel

private def box27688_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram5_right 0 0 3 7 (37294504180466) true).map Grid.toRows)
private def box27688_10_gram9_right : Option (Grid 12) := box27688_10_gram9_rightRows.map Grid.ofRows
private theorem box27688_10_gram9_right_eq : splitChild? row27688Orientation.signs box27688_10_gram5_right 0 0 3 7 (37294504180466) true = box27688_10_gram9_right := by decide +kernel

private def box27688_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram9_left.bind (run row27688Orientation.signs 12 0xb397b193b57391739740b397907397404031a38743717031))).map Grid.toRows)
private def box27688_10_gram10_run0 : Option (Grid 12) := box27688_10_gram10_run0Rows.map Grid.ofRows
private theorem box27688_10_gram10_run0_eq : (box27688_10_gram9_left.bind (run row27688Orientation.signs 12 0xb397b193b57391739740b397907397404031a38743717031)) = box27688_10_gram10_run0 := by decide +kernel

private theorem box27688_10_gram10_run : box27688_10_gram9_left.bind (run row27688Orientation.signs 12 0xb397b193b57391739740b397907397404031a38743717031) = box27688_10_gram10_run0 :=
  box27688_10_gram10_run0_eq

private def box27688_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram10_run0 0 0 1 7 (-123755753176644) false).map Grid.toRows)
private def box27688_10_gram10_left : Option (Grid 12) := box27688_10_gram10_leftRows.map Grid.ofRows
private theorem box27688_10_gram10_left_eq : splitChild? row27688Orientation.signs box27688_10_gram10_run0 0 0 1 7 (-123755753176644) false = box27688_10_gram10_left := by decide +kernel

private def box27688_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram10_run0 0 0 1 7 (-123755753176644) true).map Grid.toRows)
private def box27688_10_gram10_right : Option (Grid 12) := box27688_10_gram10_rightRows.map Grid.ofRows
private theorem box27688_10_gram10_right_eq : splitChild? row27688Orientation.signs box27688_10_gram10_run0 0 0 1 7 (-123755753176644) true = box27688_10_gram10_right := by decide +kernel

private def box27688_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram10_left.bind (run row27688Orientation.signs 32 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9b3976097b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a55083b173a173217390738073607243718271327175317031))).map Grid.toRows)
private def box27688_10_gram11_run0 : Option (Grid 12) := box27688_10_gram11_run0Rows.map Grid.ofRows
private theorem box27688_10_gram11_run0_eq : (box27688_10_gram10_left.bind (run row27688Orientation.signs 32 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9b3976097b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a55083b173a173217390738073607243718271327175317031)) = box27688_10_gram11_run0 := by decide +kernel

private def box27688_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram11_run0.bind (run row27688Orientation.signs 32 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9))).map Grid.toRows)
private def box27688_10_gram11_run32 : Option (Grid 12) := box27688_10_gram11_run32Rows.map Grid.ofRows
private theorem box27688_10_gram11_run32_eq : (box27688_10_gram11_run0.bind (run row27688Orientation.signs 32 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9)) = box27688_10_gram11_run32 := by decide +kernel

private def box27688_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram11_run32.bind (run row27688Orientation.signs 2 0xb043b062))).map Grid.toRows)
private def box27688_10_gram11_run64 : Option (Grid 12) := box27688_10_gram11_run64Rows.map Grid.ofRows
private theorem box27688_10_gram11_run64_eq : (box27688_10_gram11_run32.bind (run row27688Orientation.signs 2 0xb043b062)) = box27688_10_gram11_run64 := by decide +kernel

private theorem box27688_10_gram11_run : box27688_10_gram10_left.bind (run row27688Orientation.signs 66 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9b3976097b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a55083b173a173217390738073607243718271327175317031) = box27688_10_gram11_run64 :=
  run_from_eq row27688Orientation.signs 32 34 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9b3976097b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a55083b173a173217390738073607243718271327175317031 box27688_10_gram11_run0_eq (run_from_eq row27688Orientation.signs 32 2 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9 box27688_10_gram11_run32_eq (box27688_10_gram11_run64_eq))

def box27688_10_gram11 : Tree 12 := .close 66 0xb043b06243b1b2a1b271b741b341b431b4902130321060b9b1a5b173b0739073b062a1526052b371503152b6b276b1a552a39673b573b273756321306320321053ba63b9b3976097b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a55083b173a173217390738073607243718271327175317031
private theorem box27688_10_gram11_checked : box27688_10_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram11_run (by decide +kernel)

private def box27688_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram10_right.bind (run row27688Orientation.signs 32 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673b573b27390736073756376b2b371637097402130632063b9b3976097b1a5b2739073b571b37140319670327097406097a187b1a5b173a1739073807343717031))).map Grid.toRows)
private def box27688_10_gram12_run0 : Option (Grid 12) := box27688_10_gram12_run0Rows.map Grid.ofRows
private theorem box27688_10_gram12_run0_eq : (box27688_10_gram10_right.bind (run row27688Orientation.signs 32 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673b573b27390736073756376b2b371637097402130632063b9b3976097b1a5b2739073b571b37140319670327097406097a187b1a5b173a1739073807343717031)) = box27688_10_gram12_run0 := by decide +kernel

private def box27688_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram12_run0.bind (run row27688Orientation.signs 32 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673))).map Grid.toRows)
private def box27688_10_gram12_run32 : Option (Grid 12) := box27688_10_gram12_run32Rows.map Grid.ofRows
private theorem box27688_10_gram12_run32_eq : (box27688_10_gram12_run0.bind (run row27688Orientation.signs 32 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673)) = box27688_10_gram12_run32 := by decide +kernel

private def box27688_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram12_run32.bind (run row27688Orientation.signs 21 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba))).map Grid.toRows)
private def box27688_10_gram12_run64 : Option (Grid 12) := box27688_10_gram12_run64Rows.map Grid.ofRows
private theorem box27688_10_gram12_run64_eq : (box27688_10_gram12_run32.bind (run row27688Orientation.signs 21 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba)) = box27688_10_gram12_run64 := by decide +kernel

private theorem box27688_10_gram12_run : box27688_10_gram10_right.bind (run row27688Orientation.signs 85 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673b573b27390736073756376b2b371637097402130632063b9b3976097b1a5b2739073b571b37140319670327097406097a187b1a5b173a1739073807343717031) = box27688_10_gram12_run64 :=
  run_from_eq row27688Orientation.signs 32 53 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673b573b27390736073756376b2b371637097402130632063b9b3976097b1a5b2739073b571b37140319670327097406097a187b1a5b173a1739073807343717031 box27688_10_gram12_run0_eq (run_from_eq row27688Orientation.signs 32 21 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673 box27688_10_gram12_run32_eq (box27688_10_gram12_run64_eq))

def box27688_10_gram12 : Tree 12 := .close 85 0x807370437341803143b981a7a152b341b431b49052b6b1a5b5a3b273b073b062a152b571b471b37153ba52b6b276b1a575b3b273b17390736073756376b2b571b371637063b9b397b1a575b39673b573b273b1736073756376b2b3716370974063b9b397b276b1a59673b573b27390736073756376b2b371637097402130632063b9b3976097b1a5b2739073b571b37140319670327097406097a187b1a5b173a1739073807343717031
private theorem box27688_10_gram12_checked : box27688_10_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram12_run (by decide +kernel)

def box27688_10_gram10 : Tree 12 := .split 12 0xb397b193b57391739740b397907397404031a38743717031 1 7 (-123755753176644) box27688_10_gram11 box27688_10_gram12
private theorem box27688_10_gram10_checked : box27688_10_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram10_run box27688_10_gram10_left_eq box27688_10_gram10_right_eq box27688_10_gram11_checked box27688_10_gram12_checked

private def box27688_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram9_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531))).map Grid.toRows)
private def box27688_10_gram13_run0 : Option (Grid 12) := box27688_10_gram13_run0Rows.map Grid.ofRows
private theorem box27688_10_gram13_run0_eq : (box27688_10_gram9_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531)) = box27688_10_gram13_run0 := by decide +kernel

private theorem box27688_10_gram13_run : box27688_10_gram9_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531) = box27688_10_gram13_run0 :=
  box27688_10_gram13_run0_eq

def box27688_10_gram13 : Tree 12 := .close 4 0x73a553a7a3877531
private theorem box27688_10_gram13_checked : box27688_10_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram13_run (by decide +kernel)

def box27688_10_gram9 : Tree 12 := .split 0 0x0 3 7 (37294504180466) box27688_10_gram10 box27688_10_gram13
private theorem box27688_10_gram9_checked : box27688_10_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram9_run box27688_10_gram9_left_eq box27688_10_gram9_right_eq box27688_10_gram10_checked box27688_10_gram13_checked

def box27688_10_gram5 : Tree 12 := .split 0 0x0 1 7 (-132546323411275) box27688_10_gram6 box27688_10_gram9
private theorem box27688_10_gram5_checked : box27688_10_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram5_run box27688_10_gram5_left_eq box27688_10_gram5_right_eq box27688_10_gram6_checked box27688_10_gram9_checked

private def box27688_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531))).map Grid.toRows)
private def box27688_10_gram14_run0 : Option (Grid 12) := box27688_10_gram14_run0Rows.map Grid.ofRows
private theorem box27688_10_gram14_run0_eq : (box27688_10_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531)) = box27688_10_gram14_run0 := by decide +kernel

private theorem box27688_10_gram14_run : box27688_10_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531) = box27688_10_gram14_run0 :=
  box27688_10_gram14_run0_eq

def box27688_10_gram14 : Tree 12 := .close 4 0x53a7a38775837531
private theorem box27688_10_gram14_checked : box27688_10_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram14_run (by decide +kernel)

def box27688_10_gram4 : Tree 12 := .split 0 0x0 3 7 (50183289496682) box27688_10_gram5 box27688_10_gram14
private theorem box27688_10_gram4_checked : box27688_10_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram4_run box27688_10_gram4_left_eq box27688_10_gram4_right_eq box27688_10_gram5_checked box27688_10_gram14_checked

def box27688_10_gram2 : Tree 12 := .split 0 0x0 1 7 (-150127463880537) box27688_10_gram3 box27688_10_gram4
private theorem box27688_10_gram2_checked : box27688_10_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram2_run box27688_10_gram2_left_eq box27688_10_gram2_right_eq box27688_10_gram3_checked box27688_10_gram4_checked

private def box27688_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram1_right.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_10_gram15_run0 : Option (Grid 12) := box27688_10_gram15_run0Rows.map Grid.ofRows
private theorem box27688_10_gram15_run0_eq : (box27688_10_gram1_right.bind (run row27688Orientation.signs 1 0x3271)) = box27688_10_gram15_run0 := by decide +kernel

private theorem box27688_10_gram15_run : box27688_10_gram1_right.bind (run row27688Orientation.signs 1 0x3271) = box27688_10_gram15_run0 :=
  box27688_10_gram15_run0_eq

def box27688_10_gram15 : Tree 12 := .close 1 0x3271
private theorem box27688_10_gram15_checked : box27688_10_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram15_run (by decide +kernel)

def box27688_10_gram1 : Tree 12 := .split 7 0x3210a17221303210213032717531 3 7 (75960860129114) box27688_10_gram2 box27688_10_gram15
theorem box27688_10_gram1_checked : box27688_10_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram1_run box27688_10_gram1_left_eq box27688_10_gram1_right_eq box27688_10_gram2_checked box27688_10_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
