module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram30_left.bind (run row30498Orientation.signs 6 0xa382a07232a070a2a382a072))).map Grid.toRows)
private def box30498_12_gram31_run0 : Option (Grid 12) := box30498_12_gram31_run0Rows.map Grid.ofRows
private theorem box30498_12_gram31_run0_eq : (box30498_12_gram30_left.bind (run row30498Orientation.signs 6 0xa382a07232a070a2a382a072)) = box30498_12_gram31_run0 := by decide +kernel

private theorem box30498_12_gram31_run : box30498_12_gram30_left.bind (run row30498Orientation.signs 6 0xa382a07232a070a2a382a072) = box30498_12_gram31_run0 :=
  box30498_12_gram31_run0_eq

private def box30498_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram31_run0 0 0 5 10 (79848293689570) false).map Grid.toRows)
private def box30498_12_gram31_left : Option (Grid 12) := box30498_12_gram31_leftRows.map Grid.ofRows
private theorem box30498_12_gram31_left_eq : splitChild? row30498Orientation.signs box30498_12_gram31_run0 0 0 5 10 (79848293689570) false = box30498_12_gram31_left := by decide +kernel

private def box30498_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram31_run0 0 0 5 10 (79848293689570) true).map Grid.toRows)
private def box30498_12_gram31_right : Option (Grid 12) := box30498_12_gram31_rightRows.map Grid.ofRows
private theorem box30498_12_gram31_right_eq : splitChild? row30498Orientation.signs box30498_12_gram31_run0 0 0 5 10 (79848293689570) true = box30498_12_gram31_right := by decide +kernel

private def box30498_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram31_left.bind (run row30498Orientation.signs 4 0x65a0a082608250a8))).map Grid.toRows)
private def box30498_12_gram32_run0 : Option (Grid 12) := box30498_12_gram32_run0Rows.map Grid.ofRows
private theorem box30498_12_gram32_run0_eq : (box30498_12_gram31_left.bind (run row30498Orientation.signs 4 0x65a0a082608250a8)) = box30498_12_gram32_run0 := by decide +kernel

private theorem box30498_12_gram32_run : box30498_12_gram31_left.bind (run row30498Orientation.signs 4 0x65a0a082608250a8) = box30498_12_gram32_run0 :=
  box30498_12_gram32_run0_eq

private def box30498_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram32_run0 0 0 2 10 (-104065979444149) false).map Grid.toRows)
private def box30498_12_gram32_left : Option (Grid 12) := box30498_12_gram32_leftRows.map Grid.ofRows
private theorem box30498_12_gram32_left_eq : splitChild? row30498Orientation.signs box30498_12_gram32_run0 0 0 2 10 (-104065979444149) false = box30498_12_gram32_left := by decide +kernel

private def box30498_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram32_run0 0 0 2 10 (-104065979444149) true).map Grid.toRows)
private def box30498_12_gram32_right : Option (Grid 12) := box30498_12_gram32_rightRows.map Grid.ofRows
private theorem box30498_12_gram32_right_eq : splitChild? row30498Orientation.signs box30498_12_gram32_run0 0 0 2 10 (-104065979444149) true = box30498_12_gram32_right := by decide +kernel

private def box30498_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram32_left.bind (run row30498Orientation.signs 10 0x732032a7a382703282a032a032a7a382a07232a0))).map Grid.toRows)
private def box30498_12_gram33_run0 : Option (Grid 12) := box30498_12_gram33_run0Rows.map Grid.ofRows
private theorem box30498_12_gram33_run0_eq : (box30498_12_gram32_left.bind (run row30498Orientation.signs 10 0x732032a7a382703282a032a032a7a382a07232a0)) = box30498_12_gram33_run0 := by decide +kernel

private theorem box30498_12_gram33_run : box30498_12_gram32_left.bind (run row30498Orientation.signs 10 0x732032a7a382703282a032a032a7a382a07232a0) = box30498_12_gram33_run0 :=
  box30498_12_gram33_run0_eq

def box30498_12_gram33 : Tree 12 := .close 10 0x732032a7a382703282a032a032a7a382a07232a0
private theorem box30498_12_gram33_checked : box30498_12_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram33_run (by decide +kernel)

private def box30498_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram32_right.bind (run row30498Orientation.signs 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_12_gram34_run0 : Option (Grid 12) := box30498_12_gram34_run0Rows.map Grid.ofRows
private theorem box30498_12_gram34_run0_eq : (box30498_12_gram32_right.bind (run row30498Orientation.signs 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072)) = box30498_12_gram34_run0 := by decide +kernel

private theorem box30498_12_gram34_run : box30498_12_gram32_right.bind (run row30498Orientation.signs 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072) = box30498_12_gram34_run0 :=
  box30498_12_gram34_run0_eq

private def box30498_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram34_run0 0 0 5 10 (70971604988718) false).map Grid.toRows)
private def box30498_12_gram34_left : Option (Grid 12) := box30498_12_gram34_leftRows.map Grid.ofRows
private theorem box30498_12_gram34_left_eq : splitChild? row30498Orientation.signs box30498_12_gram34_run0 0 0 5 10 (70971604988718) false = box30498_12_gram34_left := by decide +kernel

private def box30498_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram34_run0 0 0 5 10 (70971604988718) true).map Grid.toRows)
private def box30498_12_gram34_right : Option (Grid 12) := box30498_12_gram34_rightRows.map Grid.ofRows
private theorem box30498_12_gram34_right_eq : splitChild? row30498Orientation.signs box30498_12_gram34_run0 0 0 5 10 (70971604988718) true = box30498_12_gram34_right := by decide +kernel

private def box30498_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram34_left.bind (run row30498Orientation.signs 32 0x7296927697b596b576b592b5b795967595a4547195b792a797a574a592a571a5a975a1b4a194a9545471712095b7b497549774a5ba75a975b475b175917570a2a082b76275625471215095b7b7a574a5b2a582a5b765b26565a250a2))).map Grid.toRows)
private def box30498_12_gram35_run0 : Option (Grid 12) := box30498_12_gram35_run0Rows.map Grid.ofRows
private theorem box30498_12_gram35_run0_eq : (box30498_12_gram34_left.bind (run row30498Orientation.signs 32 0x7296927697b596b576b592b5b795967595a4547195b792a797a574a592a571a5a975a1b4a194a9545471712095b7b497549774a5ba75a975b475b175917570a2a082b76275625471215095b7b7a574a5b2a582a5b765b26565a250a2)) = box30498_12_gram35_run0 := by decide +kernel

private def box30498_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram35_run0.bind (run row30498Orientation.signs 14 0x7296927697b596b576b592b5b795967595a4547195b792a797a574a5))).map Grid.toRows)
private def box30498_12_gram35_run32 : Option (Grid 12) := box30498_12_gram35_run32Rows.map Grid.ofRows
private theorem box30498_12_gram35_run32_eq : (box30498_12_gram35_run0.bind (run row30498Orientation.signs 14 0x7296927697b596b576b592b5b795967595a4547195b792a797a574a5)) = box30498_12_gram35_run32 := by decide +kernel

private theorem box30498_12_gram35_run : box30498_12_gram34_left.bind (run row30498Orientation.signs 46 0x7296927697b596b576b592b5b795967595a4547195b792a797a574a592a571a5a975a1b4a194a9545471712095b7b497549774a5ba75a975b475b175917570a2a082b76275625471215095b7b7a574a5b2a582a5b765b26565a250a2) = box30498_12_gram35_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0x7296927697b596b576b592b5b795967595a4547195b792a797a574a592a571a5a975a1b4a194a9545471712095b7b497549774a5ba75a975b475b175917570a2a082b76275625471215095b7b7a574a5b2a582a5b765b26565a250a2 box30498_12_gram35_run0_eq (box30498_12_gram35_run32_eq)

def box30498_12_gram35 : Tree 12 := .close 46 0x7296927697b596b576b592b5b795967595a4547195b792a797a574a592a571a5a975a1b4a194a9545471712095b7b497549774a5ba75a975b475b175917570a2a082b76275625471215095b7b7a574a5b2a582a5b765b26565a250a2
private theorem box30498_12_gram35_checked : box30498_12_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram35_run (by decide +kernel)

private def box30498_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram34_right.bind (run row30498Orientation.signs 26 0x549774a59175549774a5a9755471712095b774a570a2a0826082b7627562b0525471215050a8b7a574a5b2a582a5b26565a250a2))).map Grid.toRows)
private def box30498_12_gram36_run0 : Option (Grid 12) := box30498_12_gram36_run0Rows.map Grid.ofRows
private theorem box30498_12_gram36_run0_eq : (box30498_12_gram34_right.bind (run row30498Orientation.signs 26 0x549774a59175549774a5a9755471712095b774a570a2a0826082b7627562b0525471215050a8b7a574a5b2a582a5b26565a250a2)) = box30498_12_gram36_run0 := by decide +kernel

private theorem box30498_12_gram36_run : box30498_12_gram34_right.bind (run row30498Orientation.signs 26 0x549774a59175549774a5a9755471712095b774a570a2a0826082b7627562b0525471215050a8b7a574a5b2a582a5b26565a250a2) = box30498_12_gram36_run0 :=
  box30498_12_gram36_run0_eq

private def box30498_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram36_run0 0 0 2 10 (-98531849589886) false).map Grid.toRows)
private def box30498_12_gram36_left : Option (Grid 12) := box30498_12_gram36_leftRows.map Grid.ofRows
private theorem box30498_12_gram36_left_eq : splitChild? row30498Orientation.signs box30498_12_gram36_run0 0 0 2 10 (-98531849589886) false = box30498_12_gram36_left := by decide +kernel

private def box30498_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram36_run0 0 0 2 10 (-98531849589886) true).map Grid.toRows)
private def box30498_12_gram36_right : Option (Grid 12) := box30498_12_gram36_rightRows.map Grid.ofRows
private theorem box30498_12_gram36_right_eq : splitChild? row30498Orientation.signs box30498_12_gram36_run0 0 0 2 10 (-98531849589886) true = box30498_12_gram36_right := by decide +kernel

private def box30498_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram36_left.bind (run row30498Orientation.signs 32 0xb41040baba97b49774a5b17571b4b0a4a954b762756254714051b041712095b754b7b49740a674a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a082a072ba6254714051))).map Grid.toRows)
private def box30498_12_gram37_run0 : Option (Grid 12) := box30498_12_gram37_run0Rows.map Grid.ofRows
private theorem box30498_12_gram37_run0_eq : (box30498_12_gram36_left.bind (run row30498Orientation.signs 32 0xb41040baba97b49774a5b17571b4b0a4a954b762756254714051b041712095b754b7b49740a674a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a082a072ba6254714051)) = box30498_12_gram37_run0 := by decide +kernel

private def box30498_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram37_run0.bind (run row30498Orientation.signs 6 0xb41040baba97b49774a5b175))).map Grid.toRows)
private def box30498_12_gram37_run32 : Option (Grid 12) := box30498_12_gram37_run32Rows.map Grid.ofRows
private theorem box30498_12_gram37_run32_eq : (box30498_12_gram37_run0.bind (run row30498Orientation.signs 6 0xb41040baba97b49774a5b175)) = box30498_12_gram37_run32 := by decide +kernel

private theorem box30498_12_gram37_run : box30498_12_gram36_left.bind (run row30498Orientation.signs 38 0xb41040baba97b49774a5b17571b4b0a4a954b762756254714051b041712095b754b7b49740a674a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a082a072ba6254714051) = box30498_12_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0xb41040baba97b49774a5b17571b4b0a4a954b762756254714051b041712095b754b7b49740a674a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a082a072ba6254714051 box30498_12_gram37_run0_eq (box30498_12_gram37_run32_eq)

def box30498_12_gram37 : Tree 12 := .close 38 0xb41040baba97b49774a5b17571b4b0a4a954b762756254714051b041712095b754b7b49740a674a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a082a072ba6254714051
private theorem box30498_12_gram37_checked : box30498_12_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram37_run (by decide +kernel)

private def box30498_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram36_right.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b49774a5b0a4a954ba62b762756254714051b041712095b754b7b49740a674a521a5b0a5b4756475b175a175b765b265b065a19476a275a265a270a250a2a0725471))).map Grid.toRows)
private def box30498_12_gram38_run0 : Option (Grid 12) := box30498_12_gram38_run0Rows.map Grid.ofRows
private theorem box30498_12_gram38_run0_eq : (box30498_12_gram36_right.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b49774a5b0a4a954ba62b762756254714051b041712095b754b7b49740a674a521a5b0a5b4756475b175a175b765b265b065a19476a275a265a270a250a2a0725471)) = box30498_12_gram38_run0 := by decide +kernel

private def box30498_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram38_run0.bind (run row30498Orientation.signs 5 0x504140ba54b7ba97b497))).map Grid.toRows)
private def box30498_12_gram38_run32 : Option (Grid 12) := box30498_12_gram38_run32Rows.map Grid.ofRows
private theorem box30498_12_gram38_run32_eq : (box30498_12_gram38_run0.bind (run row30498Orientation.signs 5 0x504140ba54b7ba97b497)) = box30498_12_gram38_run32 := by decide +kernel

private theorem box30498_12_gram38_run : box30498_12_gram36_right.bind (run row30498Orientation.signs 37 0x504140ba54b7ba97b49774a5b0a4a954ba62b762756254714051b041712095b754b7b49740a674a521a5b0a5b4756475b175a175b765b265b065a19476a275a265a270a250a2a0725471) = box30498_12_gram38_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0x504140ba54b7ba97b49774a5b0a4a954ba62b762756254714051b041712095b754b7b49740a674a521a5b0a5b4756475b175a175b765b265b065a19476a275a265a270a250a2a0725471 box30498_12_gram38_run0_eq (box30498_12_gram38_run32_eq)

def box30498_12_gram38 : Tree 12 := .close 37 0x504140ba54b7ba97b49774a5b0a4a954ba62b762756254714051b041712095b754b7b49740a674a521a5b0a5b4756475b175a175b765b265b065a19476a275a265a270a250a2a0725471
private theorem box30498_12_gram38_checked : box30498_12_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram38_run (by decide +kernel)

def box30498_12_gram36 : Tree 12 := .split 26 0x549774a59175549774a5a9755471712095b774a570a2a0826082b7627562b0525471215050a8b7a574a5b2a582a5b26565a250a2 2 10 (-98531849589886) box30498_12_gram37 box30498_12_gram38
private theorem box30498_12_gram36_checked : box30498_12_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram36_run box30498_12_gram36_left_eq box30498_12_gram36_right_eq box30498_12_gram37_checked box30498_12_gram38_checked

def box30498_12_gram34 : Tree 12 := .split 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072 5 10 (70971604988718) box30498_12_gram35 box30498_12_gram36
private theorem box30498_12_gram34_checked : box30498_12_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram34_run box30498_12_gram34_left_eq box30498_12_gram34_right_eq box30498_12_gram35_checked box30498_12_gram36_checked

def box30498_12_gram32 : Tree 12 := .split 4 0x65a0a082608250a8 2 10 (-104065979444149) box30498_12_gram33 box30498_12_gram34
private theorem box30498_12_gram32_checked : box30498_12_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram32_run box30498_12_gram32_left_eq box30498_12_gram32_right_eq box30498_12_gram33_checked box30498_12_gram34_checked

private def box30498_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram31_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_12_gram39_run0 : Option (Grid 12) := box30498_12_gram39_run0Rows.map Grid.ofRows
private theorem box30498_12_gram39_run0_eq : (box30498_12_gram31_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_12_gram39_run0 := by decide +kernel

private theorem box30498_12_gram39_run : box30498_12_gram31_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_12_gram39_run0 :=
  box30498_12_gram39_run0_eq

private def box30498_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram39_run0 0 0 2 10 (-104065979444149) false).map Grid.toRows)
private def box30498_12_gram39_left : Option (Grid 12) := box30498_12_gram39_leftRows.map Grid.ofRows
private theorem box30498_12_gram39_left_eq : splitChild? row30498Orientation.signs box30498_12_gram39_run0 0 0 2 10 (-104065979444149) false = box30498_12_gram39_left := by decide +kernel

private def box30498_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram39_run0 0 0 2 10 (-104065979444149) true).map Grid.toRows)
private def box30498_12_gram39_right : Option (Grid 12) := box30498_12_gram39_rightRows.map Grid.ofRows
private theorem box30498_12_gram39_right_eq : splitChild? row30498Orientation.signs box30498_12_gram39_run0 0 0 2 10 (-104065979444149) true = box30498_12_gram39_right := by decide +kernel

private def box30498_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram39_left.bind (run row30498Orientation.signs 10 0x732032a7a382703282a032a032a7a382a07232a0))).map Grid.toRows)
private def box30498_12_gram40_run0 : Option (Grid 12) := box30498_12_gram40_run0Rows.map Grid.ofRows
private theorem box30498_12_gram40_run0_eq : (box30498_12_gram39_left.bind (run row30498Orientation.signs 10 0x732032a7a382703282a032a032a7a382a07232a0)) = box30498_12_gram40_run0 := by decide +kernel

private theorem box30498_12_gram40_run : box30498_12_gram39_left.bind (run row30498Orientation.signs 10 0x732032a7a382703282a032a032a7a382a07232a0) = box30498_12_gram40_run0 :=
  box30498_12_gram40_run0_eq

def box30498_12_gram40 : Tree 12 := .close 10 0x732032a7a382703282a032a032a7a382a07232a0
private theorem box30498_12_gram40_checked : box30498_12_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram40_run (by decide +kernel)

private def box30498_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram39_right.bind (run row30498Orientation.signs 10 0x70a2b860a08260728762b05250a876a250a2a072))).map Grid.toRows)
private def box30498_12_gram41_run0 : Option (Grid 12) := box30498_12_gram41_run0Rows.map Grid.ofRows
private theorem box30498_12_gram41_run0_eq : (box30498_12_gram39_right.bind (run row30498Orientation.signs 10 0x70a2b860a08260728762b05250a876a250a2a072)) = box30498_12_gram41_run0 := by decide +kernel

private theorem box30498_12_gram41_run : box30498_12_gram39_right.bind (run row30498Orientation.signs 10 0x70a2b860a08260728762b05250a876a250a2a072) = box30498_12_gram41_run0 :=
  box30498_12_gram41_run0_eq

private def box30498_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram41_run0 0 0 5 10 (88724982390422) false).map Grid.toRows)
private def box30498_12_gram41_left : Option (Grid 12) := box30498_12_gram41_leftRows.map Grid.ofRows
private theorem box30498_12_gram41_left_eq : splitChild? row30498Orientation.signs box30498_12_gram41_run0 0 0 5 10 (88724982390422) false = box30498_12_gram41_left := by decide +kernel

private def box30498_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram41_run0 0 0 5 10 (88724982390422) true).map Grid.toRows)
private def box30498_12_gram41_right : Option (Grid 12) := box30498_12_gram41_rightRows.map Grid.ofRows
private theorem box30498_12_gram41_right_eq : splitChild? row30498Orientation.signs box30498_12_gram41_run0 0 0 5 10 (88724982390422) true = box30498_12_gram41_right := by decide +kernel

private def box30498_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram41_left.bind (run row30498Orientation.signs 11 0x647554717120b762215050a8b7a575a2a38265a032a0))).map Grid.toRows)
private def box30498_12_gram42_run0 : Option (Grid 12) := box30498_12_gram42_run0Rows.map Grid.ofRows
private theorem box30498_12_gram42_run0_eq : (box30498_12_gram41_left.bind (run row30498Orientation.signs 11 0x647554717120b762215050a8b7a575a2a38265a032a0)) = box30498_12_gram42_run0 := by decide +kernel

private theorem box30498_12_gram42_run : box30498_12_gram41_left.bind (run row30498Orientation.signs 11 0x647554717120b762215050a8b7a575a2a38265a032a0) = box30498_12_gram42_run0 :=
  box30498_12_gram42_run0_eq

private def box30498_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram42_run0 0 0 2 10 (-98531849589886) false).map Grid.toRows)
private def box30498_12_gram42_left : Option (Grid 12) := box30498_12_gram42_leftRows.map Grid.ofRows
private theorem box30498_12_gram42_left_eq : splitChild? row30498Orientation.signs box30498_12_gram42_run0 0 0 2 10 (-98531849589886) false = box30498_12_gram42_left := by decide +kernel

private def box30498_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram42_run0 0 0 2 10 (-98531849589886) true).map Grid.toRows)
private def box30498_12_gram42_right : Option (Grid 12) := box30498_12_gram42_rightRows.map Grid.ofRows
private theorem box30498_12_gram42_right_eq : splitChild? row30498Orientation.signs box30498_12_gram42_run0 0 0 2 10 (-98531849589886) true = box30498_12_gram42_right := by decide +kernel

private def box30498_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram42_left.bind (run row30498Orientation.signs 32 0xa1959175716595a491a461a4a194a954a9535471a1b0ba60a320712053a895b791b732a7b175a3826072b7627562b052703232a071502150a320712050a832a7b2a5b26576a275a265a270a250a2a382a07232a0))).map Grid.toRows)
private def box30498_12_gram43_run0 : Option (Grid 12) := box30498_12_gram43_run0Rows.map Grid.ofRows
private theorem box30498_12_gram43_run0_eq : (box30498_12_gram42_left.bind (run row30498Orientation.signs 32 0xa1959175716595a491a461a4a194a954a9535471a1b0ba60a320712053a895b791b732a7b175a3826072b7627562b052703232a071502150a320712050a832a7b2a5b26576a275a265a270a250a2a382a07232a0)) = box30498_12_gram43_run0 := by decide +kernel

private def box30498_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram43_run0.bind (run row30498Orientation.signs 10 0xa1959175716595a491a461a4a194a954a9535471))).map Grid.toRows)
private def box30498_12_gram43_run32 : Option (Grid 12) := box30498_12_gram43_run32Rows.map Grid.ofRows
private theorem box30498_12_gram43_run32_eq : (box30498_12_gram43_run0.bind (run row30498Orientation.signs 10 0xa1959175716595a491a461a4a194a954a9535471)) = box30498_12_gram43_run32 := by decide +kernel

private theorem box30498_12_gram43_run : box30498_12_gram42_left.bind (run row30498Orientation.signs 42 0xa1959175716595a491a461a4a194a954a9535471a1b0ba60a320712053a895b791b732a7b175a3826072b7627562b052703232a071502150a320712050a832a7b2a5b26576a275a265a270a250a2a382a07232a0) = box30498_12_gram43_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0xa1959175716595a491a461a4a194a954a9535471a1b0ba60a320712053a895b791b732a7b175a3826072b7627562b052703232a071502150a320712050a832a7b2a5b26576a275a265a270a250a2a382a07232a0 box30498_12_gram43_run0_eq (box30498_12_gram43_run32_eq)

def box30498_12_gram43 : Tree 12 := .close 42 0xa1959175716595a491a461a4a194a954a9535471a1b0ba60a320712053a895b791b732a7b175a3826072b7627562b052703232a071502150a320712050a832a7b2a5b26576a275a265a270a250a2a382a07232a0
private theorem box30498_12_gram43_checked : box30498_12_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram43_run (by decide +kernel)

private def box30498_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram42_right.bind (run row30498Orientation.signs 32 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5a9759675b4756475b175a175917554714051712095b7549787a270a2a08260826072ba62b7627562215050a895b742a682a5b765b26576a275a265a250a2a072))).map Grid.toRows)
private def box30498_12_gram44_run0 : Option (Grid 12) := box30498_12_gram44_run0Rows.map Grid.ofRows
private theorem box30498_12_gram44_run0_eq : (box30498_12_gram42_right.bind (run row30498Orientation.signs 32 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5a9759675b4756475b175a175917554714051712095b7549787a270a2a08260826072ba62b7627562215050a895b742a682a5b765b26576a275a265a250a2a072)) = box30498_12_gram44_run0 := by decide +kernel

private def box30498_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram44_run0.bind (run row30498Orientation.signs 32 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5))).map Grid.toRows)
private def box30498_12_gram44_run32 : Option (Grid 12) := box30498_12_gram44_run32Rows.map Grid.ofRows
private theorem box30498_12_gram44_run32_eq : (box30498_12_gram44_run0.bind (run row30498Orientation.signs 32 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5)) = box30498_12_gram44_run32 := by decide +kernel

private def box30498_12_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram44_run32.bind (run row30498Orientation.signs 14 0x20757594978370a2984250a15471a05184a042a0a120712095b792a7))).map Grid.toRows)
private def box30498_12_gram44_run64 : Option (Grid 12) := box30498_12_gram44_run64Rows.map Grid.ofRows
private theorem box30498_12_gram44_run64_eq : (box30498_12_gram44_run32.bind (run row30498Orientation.signs 14 0x20757594978370a2984250a15471a05184a042a0a120712095b792a7)) = box30498_12_gram44_run64 := by decide +kernel

private theorem box30498_12_gram44_run : box30498_12_gram42_right.bind (run row30498Orientation.signs 78 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5a9759675b4756475b175a175917554714051712095b7549787a270a2a08260826072ba62b7627562215050a895b742a682a5b765b26576a275a265a250a2a072) = box30498_12_gram44_run64 :=
  run_from_eq row30498Orientation.signs 32 46 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5a9759675b4756475b175a175917554714051712095b7549787a270a2a08260826072ba62b7627562215050a895b742a682a5b765b26576a275a265a250a2a072 box30498_12_gram44_run0_eq (run_from_eq row30498Orientation.signs 32 14 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5 box30498_12_gram44_run32_eq (box30498_12_gram44_run64_eq))

def box30498_12_gram44 : Tree 12 := .close 78 0x20757594978370a2984250a15471a05184a042a0a120712095b792a740a697a584a574a592a542a571a5a1b4a954807370a260a2b4715471a051405121507120b497549774a571a521a5a1b4a19454715041b497549792b640a674a5a9759675b4756475b175a175917554714051712095b7549787a270a2a08260826072ba62b7627562215050a895b742a682a5b765b26576a275a265a250a2a072
private theorem box30498_12_gram44_checked : box30498_12_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram44_run (by decide +kernel)

def box30498_12_gram42 : Tree 12 := .split 11 0x647554717120b762215050a8b7a575a2a38265a032a0 2 10 (-98531849589886) box30498_12_gram43 box30498_12_gram44
private theorem box30498_12_gram42_checked : box30498_12_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram42_run box30498_12_gram42_left_eq box30498_12_gram42_right_eq box30498_12_gram43_checked box30498_12_gram44_checked

private def box30498_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram41_right.bind (run row30498Orientation.signs 32 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0ba602150541092ba4051504140a664a254a270a2a082608242a682b5b8a542a564755471ba607120b762b0524051215050a8b7a5b2a5a97565a250a2a38232a0))).map Grid.toRows)
private def box30498_12_gram45_run0 : Option (Grid 12) := box30498_12_gram45_run0Rows.map Grid.ofRows
private theorem box30498_12_gram45_run0_eq : (box30498_12_gram41_right.bind (run row30498Orientation.signs 32 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0ba602150541092ba4051504140a664a254a270a2a082608242a682b5b8a542a564755471ba607120b762b0524051215050a8b7a5b2a5a97565a250a2a38232a0)) = box30498_12_gram45_run0 := by decide +kernel

private def box30498_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram45_run0.bind (run row30498Orientation.signs 32 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0))).map Grid.toRows)
private def box30498_12_gram45_run32 : Option (Grid 12) := box30498_12_gram45_run32Rows.map Grid.ofRows
private theorem box30498_12_gram45_run32_eq : (box30498_12_gram45_run0.bind (run row30498Orientation.signs 32 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0)) = box30498_12_gram45_run32 := by decide +kernel

private def box30498_12_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram45_run32.bind (run row30498Orientation.signs 15 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140))).map Grid.toRows)
private def box30498_12_gram45_run64 : Option (Grid 12) := box30498_12_gram45_run64Rows.map Grid.ofRows
private theorem box30498_12_gram45_run64_eq : (box30498_12_gram45_run32.bind (run row30498Orientation.signs 15 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140)) = box30498_12_gram45_run64 := by decide +kernel

private theorem box30498_12_gram45_run : box30498_12_gram41_right.bind (run row30498Orientation.signs 79 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0ba602150541092ba4051504140a664a254a270a2a082608242a682b5b8a542a564755471ba607120b762b0524051215050a8b7a5b2a5a97565a250a2a38232a0) = box30498_12_gram45_run64 :=
  run_from_eq row30498Orientation.signs 32 47 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0ba602150541092ba4051504140a664a254a270a2a082608242a682b5b8a542a564755471ba607120b762b0524051215050a8b7a5b2a5a97565a250a2a38232a0 box30498_12_gram45_run0_eq (run_from_eq row30498Orientation.signs 32 15 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0 box30498_12_gram45_run32_eq (box30498_12_gram45_run64_eq))

private def box30498_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram45_run64 0 0 2 10 (-98531849589886) false).map Grid.toRows)
private def box30498_12_gram45_left : Option (Grid 12) := box30498_12_gram45_leftRows.map Grid.ofRows
private theorem box30498_12_gram45_left_eq : splitChild? row30498Orientation.signs box30498_12_gram45_run64 0 0 2 10 (-98531849589886) false = box30498_12_gram45_left := by decide +kernel

private def box30498_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram45_run64 0 0 2 10 (-98531849589886) true).map Grid.toRows)
private def box30498_12_gram45_right : Option (Grid 12) := box30498_12_gram45_rightRows.map Grid.ofRows
private theorem box30498_12_gram45_right_eq : splitChild? row30498Orientation.signs box30498_12_gram45_run64 0 0 2 10 (-98531849589886) true = box30498_12_gram45_right := by decide +kernel

private def box30498_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram45_left.bind (run row30498Orientation.signs 7 0xa510a15454a250a2a072a0525471))).map Grid.toRows)
private def box30498_12_gram46_run0 : Option (Grid 12) := box30498_12_gram46_run0Rows.map Grid.ofRows
private theorem box30498_12_gram46_run0_eq : (box30498_12_gram45_left.bind (run row30498Orientation.signs 7 0xa510a15454a250a2a072a0525471)) = box30498_12_gram46_run0 := by decide +kernel

private theorem box30498_12_gram46_run : box30498_12_gram45_left.bind (run row30498Orientation.signs 7 0xa510a15454a250a2a072a0525471) = box30498_12_gram46_run0 :=
  box30498_12_gram46_run0_eq

def box30498_12_gram46 : Tree 12 := .close 7 0xa510a15454a250a2a072a0525471
private theorem box30498_12_gram46_checked : box30498_12_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram46_run (by decide +kernel)

private def box30498_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram45_right.bind (run row30498Orientation.signs 32 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a742a640a6b8a584a574a582a542a5b175716561a49574a954a154807387a276a275a265a264a254a270a250a2a072b05254715041a1b065a0ba60215021407120))).map Grid.toRows)
private def box30498_12_gram47_run0 : Option (Grid 12) := box30498_12_gram47_run0Rows.map Grid.ofRows
private theorem box30498_12_gram47_run0_eq : (box30498_12_gram45_right.bind (run row30498Orientation.signs 32 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a742a640a6b8a584a574a582a542a5b175716561a49574a954a154807387a276a275a265a264a254a270a250a2a072b05254715041a1b065a0ba60215021407120)) = box30498_12_gram47_run0 := by decide +kernel

private def box30498_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram47_run0.bind (run row30498Orientation.signs 32 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a7))).map Grid.toRows)
private def box30498_12_gram47_run32 : Option (Grid 12) := box30498_12_gram47_run32Rows.map Grid.ofRows
private theorem box30498_12_gram47_run32_eq : (box30498_12_gram47_run0.bind (run row30498Orientation.signs 32 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a7)) = box30498_12_gram47_run32 := by decide +kernel

private def box30498_12_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram47_run32.bind (run row30498Orientation.signs 32 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a154))).map Grid.toRows)
private def box30498_12_gram47_run64 : Option (Grid 12) := box30498_12_gram47_run64Rows.map Grid.ofRows
private theorem box30498_12_gram47_run64_eq : (box30498_12_gram47_run32.bind (run row30498Orientation.signs 32 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a154)) = box30498_12_gram47_run64 := by decide +kernel

private def box30498_12_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram47_run64.bind (run row30498Orientation.signs 18 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a2))).map Grid.toRows)
private def box30498_12_gram47_run96 : Option (Grid 12) := box30498_12_gram47_run96Rows.map Grid.ofRows
private theorem box30498_12_gram47_run96_eq : (box30498_12_gram47_run64.bind (run row30498Orientation.signs 18 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a2)) = box30498_12_gram47_run96 := by decide +kernel

private theorem box30498_12_gram47_run : box30498_12_gram45_right.bind (run row30498Orientation.signs 114 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a742a640a6b8a584a574a582a542a5b175716561a49574a954a154807387a276a275a265a264a254a270a250a2a072b05254715041a1b065a0ba60215021407120) = box30498_12_gram47_run96 :=
  run_from_eq row30498Orientation.signs 32 82 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a742a640a6b8a584a574a582a542a5b175716561a49574a954a154807387a276a275a265a264a254a270a250a2a072b05254715041a1b065a0ba60215021407120 box30498_12_gram47_run0_eq (run_from_eq row30498Orientation.signs 32 50 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a7 box30498_12_gram47_run32_eq (run_from_eq row30498Orientation.signs 32 18 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a154 box30498_12_gram47_run64_eq (box30498_12_gram47_run96_eq)))

def box30498_12_gram47 : Tree 12 := .close 114 0x319791b671b6318697b581a5b79563959675b1756175a1b461a495749174a154978374a29842534296b15471b761a1b086a064a042a0ba6081607430712096ba43b953a895b7b3a763a792a732a7b49740a684a5b485b175617561a49174a9549254a15471549783807387a284a274a254a270a2a3824382a0826072b762b052605298425471b06140515041a1b086a064a032a0ba6021502140a320712092ba95b792a742a640a6b8a584a574a582a542a5b175716561a49574a954a154807387a276a275a265a264a254a270a250a2a072b05254715041a1b065a0ba60215021407120
private theorem box30498_12_gram47_checked : box30498_12_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram47_run (by decide +kernel)

def box30498_12_gram45 : Tree 12 := .split 79 0x95b732a740a674a542a5b17570a2a382a082608275425471504132a02140712040a682b5b8a574a542a570a2a382a08260827542547164a032a0ba6021507120a382b0527542547150412140712040a682b5b8a542a5754264a042a032a0ba602150541092ba4051504140a664a254a270a2a082608242a682b5b8a542a564755471ba607120b762b0524051215050a8b7a5b2a5a97565a250a2a38232a0 2 10 (-98531849589886) box30498_12_gram46 box30498_12_gram47
private theorem box30498_12_gram45_checked : box30498_12_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram45_run box30498_12_gram45_left_eq box30498_12_gram45_right_eq box30498_12_gram46_checked box30498_12_gram47_checked

def box30498_12_gram41 : Tree 12 := .split 10 0x70a2b860a08260728762b05250a876a250a2a072 5 10 (88724982390422) box30498_12_gram42 box30498_12_gram45
private theorem box30498_12_gram41_checked : box30498_12_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram41_run box30498_12_gram41_left_eq box30498_12_gram41_right_eq box30498_12_gram42_checked box30498_12_gram45_checked

def box30498_12_gram39 : Tree 12 := .split 1 0xb2a5 2 10 (-104065979444149) box30498_12_gram40 box30498_12_gram41
private theorem box30498_12_gram39_checked : box30498_12_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram39_run box30498_12_gram39_left_eq box30498_12_gram39_right_eq box30498_12_gram40_checked box30498_12_gram41_checked

def box30498_12_gram31 : Tree 12 := .split 6 0xa382a07232a070a2a382a072 5 10 (79848293689570) box30498_12_gram32 box30498_12_gram39
theorem box30498_12_gram31_checked : box30498_12_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram31_run box30498_12_gram31_left_eq box30498_12_gram31_right_eq box30498_12_gram32_checked box30498_12_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
