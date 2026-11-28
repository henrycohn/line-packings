module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_15_gram112_run : box30129_15_gram92_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram92_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram92_right

private def box30129_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram92_right 0 0 4 5 (75518390487554) false).map Grid.toRows)
private def box30129_15_gram112_left : Option (Grid 12) := box30129_15_gram112_leftRows.map Grid.ofRows
private theorem box30129_15_gram112_left_eq : splitChild? row30129Orientation.signs box30129_15_gram92_right 0 0 4 5 (75518390487554) false = box30129_15_gram112_left := by decide +kernel

private def box30129_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram92_right 0 0 4 5 (75518390487554) true).map Grid.toRows)
private def box30129_15_gram112_right : Option (Grid 12) := box30129_15_gram112_rightRows.map Grid.ofRows
private theorem box30129_15_gram112_right_eq : splitChild? row30129Orientation.signs box30129_15_gram92_right 0 0 4 5 (75518390487554) true = box30129_15_gram112_right := by decide +kernel

private def box30129_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram112_left.bind (run row30129Orientation.signs 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154))).map Grid.toRows)
private def box30129_15_gram113_run0 : Option (Grid 12) := box30129_15_gram113_run0Rows.map Grid.ofRows
private theorem box30129_15_gram113_run0_eq : (box30129_15_gram112_left.bind (run row30129Orientation.signs 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154)) = box30129_15_gram113_run0 := by decide +kernel

private theorem box30129_15_gram113_run : box30129_15_gram112_left.bind (run row30129Orientation.signs 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154) = box30129_15_gram113_run0 :=
  box30129_15_gram113_run0_eq

def box30129_15_gram113 : Tree 12 := .close 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154
private theorem box30129_15_gram113_checked : box30129_15_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram113_run (by decide +kernel)

private def box30129_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram112_right.bind (run row30129Orientation.signs 2 0xb4859154))).map Grid.toRows)
private def box30129_15_gram114_run0 : Option (Grid 12) := box30129_15_gram114_run0Rows.map Grid.ofRows
private theorem box30129_15_gram114_run0_eq : (box30129_15_gram112_right.bind (run row30129Orientation.signs 2 0xb4859154)) = box30129_15_gram114_run0 := by decide +kernel

private theorem box30129_15_gram114_run : box30129_15_gram112_right.bind (run row30129Orientation.signs 2 0xb4859154) = box30129_15_gram114_run0 :=
  box30129_15_gram114_run0_eq

private def box30129_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram114_run0 0 0 2 8 (-108850583747741) false).map Grid.toRows)
private def box30129_15_gram114_left : Option (Grid 12) := box30129_15_gram114_leftRows.map Grid.ofRows
private theorem box30129_15_gram114_left_eq : splitChild? row30129Orientation.signs box30129_15_gram114_run0 0 0 2 8 (-108850583747741) false = box30129_15_gram114_left := by decide +kernel

private def box30129_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram114_run0 0 0 2 8 (-108850583747741) true).map Grid.toRows)
private def box30129_15_gram114_right : Option (Grid 12) := box30129_15_gram114_rightRows.map Grid.ofRows
private theorem box30129_15_gram114_right_eq : splitChild? row30129Orientation.signs box30129_15_gram114_run0 0 0 2 8 (-108850583747741) true = box30129_15_gram114_right := by decide +kernel

private def box30129_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram114_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_15_gram115_run0 : Option (Grid 12) := box30129_15_gram115_run0Rows.map Grid.ofRows
private theorem box30129_15_gram115_run0_eq : (box30129_15_gram114_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_15_gram115_run0 := by decide +kernel

private theorem box30129_15_gram115_run : box30129_15_gram114_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_15_gram115_run0 :=
  box30129_15_gram115_run0_eq

private def box30129_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram115_run0 0 0 5 8 (-58796253506730) false).map Grid.toRows)
private def box30129_15_gram115_left : Option (Grid 12) := box30129_15_gram115_leftRows.map Grid.ofRows
private theorem box30129_15_gram115_left_eq : splitChild? row30129Orientation.signs box30129_15_gram115_run0 0 0 5 8 (-58796253506730) false = box30129_15_gram115_left := by decide +kernel

private def box30129_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram115_run0 0 0 5 8 (-58796253506730) true).map Grid.toRows)
private def box30129_15_gram115_right : Option (Grid 12) := box30129_15_gram115_rightRows.map Grid.ofRows
private theorem box30129_15_gram115_right_eq : splitChild? row30129Orientation.signs box30129_15_gram115_run0 0 0 5 8 (-58796253506730) true = box30129_15_gram115_right := by decide +kernel

private def box30129_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram115_left.bind (run row30129Orientation.signs 18 0x42b8b2652194658242b886b5b265658286b5658286b56582425186b5ba85b485b2856582))).map Grid.toRows)
private def box30129_15_gram116_run0 : Option (Grid 12) := box30129_15_gram116_run0Rows.map Grid.ofRows
private theorem box30129_15_gram116_run0_eq : (box30129_15_gram115_left.bind (run row30129Orientation.signs 18 0x42b8b2652194658242b886b5b265658286b5658286b56582425186b5ba85b485b2856582)) = box30129_15_gram116_run0 := by decide +kernel

private theorem box30129_15_gram116_run : box30129_15_gram115_left.bind (run row30129Orientation.signs 18 0x42b8b2652194658242b886b5b265658286b5658286b56582425186b5ba85b485b2856582) = box30129_15_gram116_run0 :=
  box30129_15_gram116_run0_eq

private def box30129_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram116_run0 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram116_left : Option (Grid 12) := box30129_15_gram116_leftRows.map Grid.ofRows
private theorem box30129_15_gram116_left_eq : splitChild? row30129Orientation.signs box30129_15_gram116_run0 0 0 4 5 (96400643942885) false = box30129_15_gram116_left := by decide +kernel

private def box30129_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram116_run0 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram116_right : Option (Grid 12) := box30129_15_gram116_rightRows.map Grid.ofRows
private theorem box30129_15_gram116_right_eq : splitChild? row30129Orientation.signs box30129_15_gram116_run0 0 0 4 5 (96400643942885) true = box30129_15_gram116_right := by decide +kernel

private def box30129_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram116_left.bind (run row30129Orientation.signs 11 0x321086b5658250213120321086b52154428575944251))).map Grid.toRows)
private def box30129_15_gram117_run0 : Option (Grid 12) := box30129_15_gram117_run0Rows.map Grid.ofRows
private theorem box30129_15_gram117_run0_eq : (box30129_15_gram116_left.bind (run row30129Orientation.signs 11 0x321086b5658250213120321086b52154428575944251)) = box30129_15_gram117_run0 := by decide +kernel

private theorem box30129_15_gram117_run : box30129_15_gram116_left.bind (run row30129Orientation.signs 11 0x321086b5658250213120321086b52154428575944251) = box30129_15_gram117_run0 :=
  box30129_15_gram117_run0_eq

private def box30129_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram117_run0 0 0 2 8 (-125658629398024) false).map Grid.toRows)
private def box30129_15_gram117_left : Option (Grid 12) := box30129_15_gram117_leftRows.map Grid.ofRows
private theorem box30129_15_gram117_left_eq : splitChild? row30129Orientation.signs box30129_15_gram117_run0 0 0 2 8 (-125658629398024) false = box30129_15_gram117_left := by decide +kernel

private def box30129_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram117_run0 0 0 2 8 (-125658629398024) true).map Grid.toRows)
private def box30129_15_gram117_right : Option (Grid 12) := box30129_15_gram117_rightRows.map Grid.ofRows
private theorem box30129_15_gram117_right_eq : splitChild? row30129Orientation.signs box30129_15_gram117_run0 0 0 2 8 (-125658629398024) true = box30129_15_gram117_right := by decide +kernel

private def box30129_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram117_left.bind (run row30129Orientation.signs 32 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582406280526052504186b5648565824062865286b564856085658250828062865286b56085658280628652605264b886b5658286b572a5a2856582865281528052))).map Grid.toRows)
private def box30129_15_gram118_run0 : Option (Grid 12) := box30129_15_gram118_run0Rows.map Grid.ofRows
private theorem box30129_15_gram118_run0_eq : (box30129_15_gram117_left.bind (run row30129Orientation.signs 32 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582406280526052504186b5648565824062865286b564856085658250828062865286b56085658280628652605264b886b5658286b572a5a2856582865281528052)) = box30129_15_gram118_run0 := by decide +kernel

private def box30129_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram118_run0.bind (run row30129Orientation.signs 32 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582))).map Grid.toRows)
private def box30129_15_gram118_run32 : Option (Grid 12) := box30129_15_gram118_run32Rows.map Grid.ofRows
private theorem box30129_15_gram118_run32_eq : (box30129_15_gram118_run0.bind (run row30129Orientation.signs 32 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582)) = box30129_15_gram118_run32 := by decide +kernel

private def box30129_15_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram118_run32.bind (run row30129Orientation.signs 17 0x50646073604250424071704171207210719576547254706376426451758064507230))).map Grid.toRows)
private def box30129_15_gram118_run64 : Option (Grid 12) := box30129_15_gram118_run64Rows.map Grid.ofRows
private theorem box30129_15_gram118_run64_eq : (box30129_15_gram118_run32.bind (run row30129Orientation.signs 17 0x50646073604250424071704171207210719576547254706376426451758064507230)) = box30129_15_gram118_run64 := by decide +kernel

private theorem box30129_15_gram118_run : box30129_15_gram117_left.bind (run row30129Orientation.signs 81 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582406280526052504186b5648565824062865286b564856085658250828062865286b56085658280628652605264b886b5658286b572a5a2856582865281528052) = box30129_15_gram118_run64 :=
  run_from_eq row30129Orientation.signs 32 49 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582406280526052504186b5648565824062865286b564856085658250828062865286b56085658280628652605264b886b5658286b572a5a2856582865281528052 box30129_15_gram118_run0_eq (run_from_eq row30129Orientation.signs 32 17 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582 box30129_15_gram118_run32_eq (box30129_15_gram118_run64_eq))

def box30129_15_gram118 : Tree 12 := .close 81 0x506460736042504240717041712072107195765472547063764264517580645072306120608587647654725470638062805240515041645060857654406280526052504240515041645064856085508280624062805260524081504186b564856582406280526052504186b5648565824062865286b564856085658250828062865286b56085658280628652605264b886b5658286b572a5a2856582865281528052
private theorem box30129_15_gram118_checked : box30129_15_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram118_run (by decide +kernel)

private def box30129_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram117_right.bind (run row30129Orientation.signs 6 0x528482545482854242858542))).map Grid.toRows)
private def box30129_15_gram119_run0 : Option (Grid 12) := box30129_15_gram119_run0Rows.map Grid.ofRows
private theorem box30129_15_gram119_run0_eq : (box30129_15_gram117_right.bind (run row30129Orientation.signs 6 0x528482545482854242858542)) = box30129_15_gram119_run0 := by decide +kernel

private theorem box30129_15_gram119_run : box30129_15_gram117_right.bind (run row30129Orientation.signs 6 0x528482545482854242858542) = box30129_15_gram119_run0 :=
  box30129_15_gram119_run0_eq

def box30129_15_gram119 : Tree 12 := .close 6 0x528482545482854242858542
private theorem box30129_15_gram119_checked : box30129_15_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram117_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram119_run (by decide +kernel)

def box30129_15_gram117 : Tree 12 := .split 11 0x321086b5658250213120321086b52154428575944251 2 8 (-125658629398024) box30129_15_gram118 box30129_15_gram119
private theorem box30129_15_gram117_checked : box30129_15_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram117_run box30129_15_gram117_left_eq box30129_15_gram117_right_eq box30129_15_gram118_checked box30129_15_gram119_checked

private def box30129_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram116_right.bind (run row30129Orientation.signs 22 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5b485b194985491544251))).map Grid.toRows)
private def box30129_15_gram120_run0 : Option (Grid 12) := box30129_15_gram120_run0Rows.map Grid.ofRows
private theorem box30129_15_gram120_run0_eq : (box30129_15_gram116_right.bind (run row30129Orientation.signs 22 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5b485b194985491544251)) = box30129_15_gram120_run0 := by decide +kernel

private theorem box30129_15_gram120_run : box30129_15_gram116_right.bind (run row30129Orientation.signs 22 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5b485b194985491544251) = box30129_15_gram120_run0 :=
  box30129_15_gram120_run0_eq

private def box30129_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram120_run0 0 0 2 8 (-125658629398024) false).map Grid.toRows)
private def box30129_15_gram120_left : Option (Grid 12) := box30129_15_gram120_leftRows.map Grid.ofRows
private theorem box30129_15_gram120_left_eq : splitChild? row30129Orientation.signs box30129_15_gram120_run0 0 0 2 8 (-125658629398024) false = box30129_15_gram120_left := by decide +kernel

private def box30129_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram120_run0 0 0 2 8 (-125658629398024) true).map Grid.toRows)
private def box30129_15_gram120_right : Option (Grid 12) := box30129_15_gram120_rightRows.map Grid.ofRows
private theorem box30129_15_gram120_right_eq : splitChild? row30129Orientation.signs box30129_15_gram120_run0 0 0 2 8 (-125658629398024) true = box30129_15_gram120_right := by decide +kernel

private def box30129_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram120_left.bind (run row30129Orientation.signs 32 0x54b954b664b5b465b5646582b4826451612064b886b56085b465b265615465828652805250426451504161ba86b5a6826582406261526052502164b842b886b5b265b2942194658242b886b5a6856485b285a285b185b26565828652))).map Grid.toRows)
private def box30129_15_gram121_run0 : Option (Grid 12) := box30129_15_gram121_run0Rows.map Grid.ofRows
private theorem box30129_15_gram121_run0_eq : (box30129_15_gram120_left.bind (run row30129Orientation.signs 32 0x54b954b664b5b465b5646582b4826451612064b886b56085b465b265615465828652805250426451504161ba86b5a6826582406261526052502164b842b886b5b265b2942194658242b886b5a6856485b285a285b185b26565828652)) = box30129_15_gram121_run0 := by decide +kernel

private def box30129_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram121_run0.bind (run row30129Orientation.signs 14 0x54b954b664b5b465b5646582b4826451612064b886b56085b465b265))).map Grid.toRows)
private def box30129_15_gram121_run32 : Option (Grid 12) := box30129_15_gram121_run32Rows.map Grid.ofRows
private theorem box30129_15_gram121_run32_eq : (box30129_15_gram121_run0.bind (run row30129Orientation.signs 14 0x54b954b664b5b465b5646582b4826451612064b886b56085b465b265)) = box30129_15_gram121_run32 := by decide +kernel

private theorem box30129_15_gram121_run : box30129_15_gram120_left.bind (run row30129Orientation.signs 46 0x54b954b664b5b465b5646582b4826451612064b886b56085b465b265615465828652805250426451504161ba86b5a6826582406261526052502164b842b886b5b265b2942194658242b886b5a6856485b285a285b185b26565828652) = box30129_15_gram121_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x54b954b664b5b465b5646582b4826451612064b886b56085b465b265615465828652805250426451504161ba86b5a6826582406261526052502164b842b886b5b265b2942194658242b886b5a6856485b285a285b185b26565828652 box30129_15_gram121_run0_eq (box30129_15_gram121_run32_eq)

def box30129_15_gram121 : Tree 12 := .close 46 0x54b954b664b5b465b5646582b4826451612064b886b56085b465b265615465828652805250426451504161ba86b5a6826582406261526052502164b842b886b5b265b2942194658242b886b5a6856485b285a285b185b26565828652
private theorem box30129_15_gram121_checked : box30129_15_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram121_run (by decide +kernel)

private def box30129_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram120_right.bind (run row30129Orientation.signs 23 0xb051b165b19450b2b482b562b06261526052502142b8b265b5942194b2846582b48242b8b49886b5b26565829842))).map Grid.toRows)
private def box30129_15_gram122_run0 : Option (Grid 12) := box30129_15_gram122_run0Rows.map Grid.ofRows
private theorem box30129_15_gram122_run0_eq : (box30129_15_gram120_right.bind (run row30129Orientation.signs 23 0xb051b165b19450b2b482b562b06261526052502142b8b265b5942194b2846582b48242b8b49886b5b26565829842)) = box30129_15_gram122_run0 := by decide +kernel

private theorem box30129_15_gram122_run : box30129_15_gram120_right.bind (run row30129Orientation.signs 23 0xb051b165b19450b2b482b562b06261526052502142b8b265b5942194b2846582b48242b8b49886b5b26565829842) = box30129_15_gram122_run0 :=
  box30129_15_gram122_run0_eq

def box30129_15_gram122 : Tree 12 := .close 23 0xb051b165b19450b2b482b562b06261526052502142b8b265b5942194b2846582b48242b8b49886b5b26565829842
private theorem box30129_15_gram122_checked : box30129_15_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram122_run (by decide +kernel)

def box30129_15_gram120 : Tree 12 := .split 22 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5b485b194985491544251 2 8 (-125658629398024) box30129_15_gram121 box30129_15_gram122
private theorem box30129_15_gram120_checked : box30129_15_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram120_run box30129_15_gram120_left_eq box30129_15_gram120_right_eq box30129_15_gram121_checked box30129_15_gram122_checked

def box30129_15_gram116 : Tree 12 := .split 18 0x42b8b2652194658242b886b5b265658286b5658286b56582425186b5ba85b485b2856582 4 5 (96400643942885) box30129_15_gram117 box30129_15_gram120
private theorem box30129_15_gram116_checked : box30129_15_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram116_run box30129_15_gram116_left_eq box30129_15_gram116_right_eq box30129_15_gram117_checked box30129_15_gram120_checked

private def box30129_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram115_right.bind (run row30129Orientation.signs 15 0x86b5219465828652425164b842b886b5b2652194658242b8b485b285a285))).map Grid.toRows)
private def box30129_15_gram123_run0 : Option (Grid 12) := box30129_15_gram123_run0Rows.map Grid.ofRows
private theorem box30129_15_gram123_run0_eq : (box30129_15_gram115_right.bind (run row30129Orientation.signs 15 0x86b5219465828652425164b842b886b5b2652194658242b8b485b285a285)) = box30129_15_gram123_run0 := by decide +kernel

private theorem box30129_15_gram123_run : box30129_15_gram115_right.bind (run row30129Orientation.signs 15 0x86b5219465828652425164b842b886b5b2652194658242b8b485b285a285) = box30129_15_gram123_run0 :=
  box30129_15_gram123_run0_eq

private def box30129_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram123_run0 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram123_left : Option (Grid 12) := box30129_15_gram123_leftRows.map Grid.ofRows
private theorem box30129_15_gram123_left_eq : splitChild? row30129Orientation.signs box30129_15_gram123_run0 0 0 4 5 (96400643942885) false = box30129_15_gram123_left := by decide +kernel

private def box30129_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram123_run0 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram123_right : Option (Grid 12) := box30129_15_gram123_rightRows.map Grid.ofRows
private theorem box30129_15_gram123_right_eq : splitChild? row30129Orientation.signs box30129_15_gram123_run0 0 0 4 5 (96400643942885) true = box30129_15_gram123_right := by decide +kernel

private def box30129_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram123_left.bind (run row30129Orientation.signs 21 0x85748754754287b974b942b8b48798b472b4b784b7548754725472a5b495b4854285b265759465824251))).map Grid.toRows)
private def box30129_15_gram124_run0 : Option (Grid 12) := box30129_15_gram124_run0Rows.map Grid.ofRows
private theorem box30129_15_gram124_run0_eq : (box30129_15_gram123_left.bind (run row30129Orientation.signs 21 0x85748754754287b974b942b8b48798b472b4b784b7548754725472a5b495b4854285b265759465824251)) = box30129_15_gram124_run0 := by decide +kernel

private theorem box30129_15_gram124_run : box30129_15_gram123_left.bind (run row30129Orientation.signs 21 0x85748754754287b974b942b8b48798b472b4b784b7548754725472a5b495b4854285b265759465824251) = box30129_15_gram124_run0 :=
  box30129_15_gram124_run0_eq

def box30129_15_gram124 : Tree 12 := .close 21 0x85748754754287b974b942b8b48798b472b4b784b7548754725472a5b495b4854285b265759465824251
private theorem box30129_15_gram124_checked : box30129_15_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram124_run (by decide +kernel)

private def box30129_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram123_right.bind (run row30129Orientation.signs 22 0x61426485865286b56582615286b56582865242b886b5b265b19421946582865242b886b5b485658286524251))).map Grid.toRows)
private def box30129_15_gram125_run0 : Option (Grid 12) := box30129_15_gram125_run0Rows.map Grid.ofRows
private theorem box30129_15_gram125_run0_eq : (box30129_15_gram123_right.bind (run row30129Orientation.signs 22 0x61426485865286b56582615286b56582865242b886b5b265b19421946582865242b886b5b485658286524251)) = box30129_15_gram125_run0 := by decide +kernel

private theorem box30129_15_gram125_run : box30129_15_gram123_right.bind (run row30129Orientation.signs 22 0x61426485865286b56582615286b56582865242b886b5b265b19421946582865242b886b5b485658286524251) = box30129_15_gram125_run0 :=
  box30129_15_gram125_run0_eq

private def box30129_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram125_run0 0 0 2 8 (-125658629398024) false).map Grid.toRows)
private def box30129_15_gram125_left : Option (Grid 12) := box30129_15_gram125_leftRows.map Grid.ofRows
private theorem box30129_15_gram125_left_eq : splitChild? row30129Orientation.signs box30129_15_gram125_run0 0 0 2 8 (-125658629398024) false = box30129_15_gram125_left := by decide +kernel

private def box30129_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram125_run0 0 0 2 8 (-125658629398024) true).map Grid.toRows)
private def box30129_15_gram125_right : Option (Grid 12) := box30129_15_gram125_rightRows.map Grid.ofRows
private theorem box30129_15_gram125_right_eq : splitChild? row30129Orientation.signs box30129_15_gram125_run0 0 0 2 8 (-125658629398024) true = box30129_15_gram125_right := by decide +kernel

private def box30129_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram125_left.bind (run row30129Orientation.signs 14 0x654161ba64b8b1a686b5ba85a685b485b185a6826582856286528152))).map Grid.toRows)
private def box30129_15_gram126_run0 : Option (Grid 12) := box30129_15_gram126_run0Rows.map Grid.ofRows
private theorem box30129_15_gram126_run0_eq : (box30129_15_gram125_left.bind (run row30129Orientation.signs 14 0x654161ba64b8b1a686b5ba85a685b485b185a6826582856286528152)) = box30129_15_gram126_run0 := by decide +kernel

private theorem box30129_15_gram126_run : box30129_15_gram125_left.bind (run row30129Orientation.signs 14 0x654161ba64b8b1a686b5ba85a685b485b185a6826582856286528152) = box30129_15_gram126_run0 :=
  box30129_15_gram126_run0_eq

def box30129_15_gram126 : Tree 12 := .close 14 0x654161ba64b8b1a686b5ba85a685b485b185a6826582856286528152
private theorem box30129_15_gram126_checked : box30129_15_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram126_run (by decide +kernel)

private def box30129_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram125_right.bind (run row30129Orientation.signs 2 0x85424285))).map Grid.toRows)
private def box30129_15_gram127_run0 : Option (Grid 12) := box30129_15_gram127_run0Rows.map Grid.ofRows
private theorem box30129_15_gram127_run0_eq : (box30129_15_gram125_right.bind (run row30129Orientation.signs 2 0x85424285)) = box30129_15_gram127_run0 := by decide +kernel

private theorem box30129_15_gram127_run : box30129_15_gram125_right.bind (run row30129Orientation.signs 2 0x85424285) = box30129_15_gram127_run0 :=
  box30129_15_gram127_run0_eq

def box30129_15_gram127 : Tree 12 := .close 2 0x85424285
private theorem box30129_15_gram127_checked : box30129_15_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram127_run (by decide +kernel)

def box30129_15_gram125 : Tree 12 := .split 22 0x61426485865286b56582615286b56582865242b886b5b265b19421946582865242b886b5b485658286524251 2 8 (-125658629398024) box30129_15_gram126 box30129_15_gram127
private theorem box30129_15_gram125_checked : box30129_15_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram123_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram125_run box30129_15_gram125_left_eq box30129_15_gram125_right_eq box30129_15_gram126_checked box30129_15_gram127_checked

def box30129_15_gram123 : Tree 12 := .split 15 0x86b5219465828652425164b842b886b5b2652194658242b8b485b285a285 4 5 (96400643942885) box30129_15_gram124 box30129_15_gram125
private theorem box30129_15_gram123_checked : box30129_15_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram123_run box30129_15_gram123_left_eq box30129_15_gram123_right_eq box30129_15_gram124_checked box30129_15_gram125_checked

def box30129_15_gram115 : Tree 12 := .split 1 0x8652 5 8 (-58796253506730) box30129_15_gram116 box30129_15_gram123
private theorem box30129_15_gram115_checked : box30129_15_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram115_run box30129_15_gram115_left_eq box30129_15_gram115_right_eq box30129_15_gram116_checked box30129_15_gram123_checked

private def box30129_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram114_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582))).map Grid.toRows)
private def box30129_15_gram128_run0 : Option (Grid 12) := box30129_15_gram128_run0Rows.map Grid.ofRows
private theorem box30129_15_gram128_run0_eq : (box30129_15_gram114_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582)) = box30129_15_gram128_run0 := by decide +kernel

private theorem box30129_15_gram128_run : box30129_15_gram114_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582) = box30129_15_gram128_run0 :=
  box30129_15_gram128_run0_eq

private def box30129_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram128_run0 0 0 5 8 (-58796253506730) false).map Grid.toRows)
private def box30129_15_gram128_left : Option (Grid 12) := box30129_15_gram128_leftRows.map Grid.ofRows
private theorem box30129_15_gram128_left_eq : splitChild? row30129Orientation.signs box30129_15_gram128_run0 0 0 5 8 (-58796253506730) false = box30129_15_gram128_left := by decide +kernel

private def box30129_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram128_run0 0 0 5 8 (-58796253506730) true).map Grid.toRows)
private def box30129_15_gram128_right : Option (Grid 12) := box30129_15_gram128_rightRows.map Grid.ofRows
private theorem box30129_15_gram128_right_eq : splitChild? row30129Orientation.signs box30129_15_gram128_run0 0 0 5 8 (-58796253506730) true = box30129_15_gram128_right := by decide +kernel

private def box30129_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram128_left.bind (run row30129Orientation.signs 32 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582a482b562a45242b8b265b28486b265823120321042b8b26586b26582b5622194b28486b242b8b284425142b8b4982194984242b886b5b2a5ba85b485a2859852))).map Grid.toRows)
private def box30129_15_gram129_run0 : Option (Grid 12) := box30129_15_gram129_run0Rows.map Grid.ofRows
private theorem box30129_15_gram129_run0_eq : (box30129_15_gram128_left.bind (run row30129Orientation.signs 32 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582a482b562a45242b8b265b28486b265823120321042b8b26586b26582b5622194b28486b242b8b284425142b8b4982194984242b886b5b2a5ba85b485a2859852)) = box30129_15_gram129_run0 := by decide +kernel

private def box30129_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram129_run0.bind (run row30129Orientation.signs 32 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582))).map Grid.toRows)
private def box30129_15_gram129_run32 : Option (Grid 12) := box30129_15_gram129_run32Rows.map Grid.ofRows
private theorem box30129_15_gram129_run32_eq : (box30129_15_gram129_run0.bind (run row30129Orientation.signs 32 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582)) = box30129_15_gram129_run32 := by decide +kernel

private def box30129_15_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram129_run32.bind (run row30129Orientation.signs 32 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a682))).map Grid.toRows)
private def box30129_15_gram129_run64 : Option (Grid 12) := box30129_15_gram129_run64Rows.map Grid.ofRows
private theorem box30129_15_gram129_run64_eq : (box30129_15_gram129_run32.bind (run row30129Orientation.signs 32 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a682)) = box30129_15_gram129_run64 := by decide +kernel

private def box30129_15_gram129_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram129_run64.bind (run row30129Orientation.signs 25 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582))).map Grid.toRows)
private def box30129_15_gram129_run96 : Option (Grid 12) := box30129_15_gram129_run96Rows.map Grid.ofRows
private theorem box30129_15_gram129_run96_eq : (box30129_15_gram129_run64.bind (run row30129Orientation.signs 25 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582)) = box30129_15_gram129_run96 := by decide +kernel

private theorem box30129_15_gram129_run : box30129_15_gram128_left.bind (run row30129Orientation.signs 121 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582a482b562a45242b8b265b28486b265823120321042b8b26586b26582b5622194b28486b242b8b284425142b8b4982194984242b886b5b2a5ba85b485a2859852) = box30129_15_gram129_run96 :=
  run_from_eq row30129Orientation.signs 32 89 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582a482b562a45242b8b265b28486b265823120321042b8b26586b26582b5622194b28486b242b8b284425142b8b4982194984242b886b5b2a5ba85b485a2859852 box30129_15_gram129_run0_eq (run_from_eq row30129Orientation.signs 32 57 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582 box30129_15_gram129_run32_eq (run_from_eq row30129Orientation.signs 32 25 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a682 box30129_15_gram129_run64_eq (box30129_15_gram129_run96_eq)))

private def box30129_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram129_run96 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram129_left : Option (Grid 12) := box30129_15_gram129_leftRows.map Grid.ofRows
private theorem box30129_15_gram129_left_eq : splitChild? row30129Orientation.signs box30129_15_gram129_run96 0 0 4 5 (96400643942885) false = box30129_15_gram129_left := by decide +kernel

private def box30129_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram129_run96 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram129_right : Option (Grid 12) := box30129_15_gram129_rightRows.map Grid.ofRows
private theorem box30129_15_gram129_right_eq : splitChild? row30129Orientation.signs box30129_15_gram129_run96 0 0 4 5 (96400643942885) true = box30129_15_gram129_right := by decide +kernel

private def box30129_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram129_left.bind (run row30129Orientation.signs 11 0x52848564865482548642854265b1b561645142516120))).map Grid.toRows)
private def box30129_15_gram130_run0 : Option (Grid 12) := box30129_15_gram130_run0Rows.map Grid.ofRows
private theorem box30129_15_gram130_run0_eq : (box30129_15_gram129_left.bind (run row30129Orientation.signs 11 0x52848564865482548642854265b1b561645142516120)) = box30129_15_gram130_run0 := by decide +kernel

private theorem box30129_15_gram130_run : box30129_15_gram129_left.bind (run row30129Orientation.signs 11 0x52848564865482548642854265b1b561645142516120) = box30129_15_gram130_run0 :=
  box30129_15_gram130_run0_eq

def box30129_15_gram130 : Tree 12 := .close 11 0x52848564865482548642854265b1b561645142516120
private theorem box30129_15_gram130_checked : box30129_15_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram130_run (by decide +kernel)

private def box30129_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram129_right.bind (run row30129Orientation.signs 4 0xb56465b1b5616451))).map Grid.toRows)
private def box30129_15_gram131_run0 : Option (Grid 12) := box30129_15_gram131_run0Rows.map Grid.ofRows
private theorem box30129_15_gram131_run0_eq : (box30129_15_gram129_right.bind (run row30129Orientation.signs 4 0xb56465b1b5616451)) = box30129_15_gram131_run0 := by decide +kernel

private theorem box30129_15_gram131_run : box30129_15_gram129_right.bind (run row30129Orientation.signs 4 0xb56465b1b5616451) = box30129_15_gram131_run0 :=
  box30129_15_gram131_run0_eq

def box30129_15_gram131 : Tree 12 := .close 4 0xb56465b1b5616451
private theorem box30129_15_gram131_checked : box30129_15_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram131_run (by decide +kernel)

def box30129_15_gram129 : Tree 12 := .split 121 0x42b864b561b5b265b165b1848164615460b26582b5628152b052864250b16451612061ba64b581b52194b284b18460b26582b482b562b0628152b052605250b142b881b5b185b2652194b284b18486b26582b562b06281526152605250b164b842b881b5ba85b2652194b284b18486b2a6826582b562b0628152b052605250b1502142b8b185b26581a42194b284b18486b26582a482b562b0628152b05260325021321042b8b26581a42194b28486b26582a482b562a45242b8b265b28486b265823120321042b8b26586b26582b5622194b28486b242b8b284425142b8b4982194984242b886b5b2a5ba85b485a2859852 4 5 (96400643942885) box30129_15_gram130 box30129_15_gram131
private theorem box30129_15_gram129_checked : box30129_15_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram129_run box30129_15_gram129_left_eq box30129_15_gram129_right_eq box30129_15_gram130_checked box30129_15_gram131_checked

private def box30129_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram128_right.bind (run row30129Orientation.signs 24 0x82548542425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152))).map Grid.toRows)
private def box30129_15_gram132_run0 : Option (Grid 12) := box30129_15_gram132_run0Rows.map Grid.ofRows
private theorem box30129_15_gram132_run0_eq : (box30129_15_gram128_right.bind (run row30129Orientation.signs 24 0x82548542425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152)) = box30129_15_gram132_run0 := by decide +kernel

private theorem box30129_15_gram132_run : box30129_15_gram128_right.bind (run row30129Orientation.signs 24 0x82548542425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152) = box30129_15_gram132_run0 :=
  box30129_15_gram132_run0_eq

def box30129_15_gram132 : Tree 12 := .close 24 0x82548542425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152
private theorem box30129_15_gram132_checked : box30129_15_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram128_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram132_run (by decide +kernel)

def box30129_15_gram128 : Tree 12 := .split 7 0x425121944251219442b8b2656582 5 8 (-58796253506730) box30129_15_gram129 box30129_15_gram132
private theorem box30129_15_gram128_checked : box30129_15_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram128_run box30129_15_gram128_left_eq box30129_15_gram128_right_eq box30129_15_gram129_checked box30129_15_gram132_checked

def box30129_15_gram114 : Tree 12 := .split 2 0xb4859154 2 8 (-108850583747741) box30129_15_gram115 box30129_15_gram128
private theorem box30129_15_gram114_checked : box30129_15_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram114_run box30129_15_gram114_left_eq box30129_15_gram114_right_eq box30129_15_gram115_checked box30129_15_gram128_checked

def box30129_15_gram112 : Tree 12 := .split 0 0x0 4 5 (75518390487554) box30129_15_gram113 box30129_15_gram114
theorem box30129_15_gram112_checked : box30129_15_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram112_run box30129_15_gram112_left_eq box30129_15_gram112_right_eq box30129_15_gram113_checked box30129_15_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
