module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box07.Bounds

/-! # Gram checks for row 27773 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram1_right.bind (run row27773Orientation.signs 22 0x81326132703282718231732150212130321021303210637281322130321021303210a2877642827121303210))).map Grid.toRows)
private def box27773_7_gram31_run0 : Option (Grid 12) := box27773_7_gram31_run0Rows.map Grid.ofRows
private theorem box27773_7_gram31_run0_eq : (box27773_7_gram1_right.bind (run row27773Orientation.signs 22 0x81326132703282718231732150212130321021303210637281322130321021303210a2877642827121303210)) = box27773_7_gram31_run0 := by decide +kernel

private theorem box27773_7_gram31_run : box27773_7_gram1_right.bind (run row27773Orientation.signs 22 0x81326132703282718231732150212130321021303210637281322130321021303210a2877642827121303210) = box27773_7_gram31_run0 :=
  box27773_7_gram31_run0_eq

private def box27773_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram31_run0 0 0 0 5 (71738157913549) false).map Grid.toRows)
private def box27773_7_gram31_left : Option (Grid 12) := box27773_7_gram31_leftRows.map Grid.ofRows
private theorem box27773_7_gram31_left_eq : splitChild? row27773Orientation.signs box27773_7_gram31_run0 0 0 0 5 (71738157913549) false = box27773_7_gram31_left := by decide +kernel

private def box27773_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram31_run0 0 0 0 5 (71738157913549) true).map Grid.toRows)
private def box27773_7_gram31_right : Option (Grid 12) := box27773_7_gram31_rightRows.map Grid.ofRows
private theorem box27773_7_gram31_right_eq : splitChild? row27773Orientation.signs box27773_7_gram31_run0 0 0 0 5 (71738157913549) true = box27773_7_gram31_right := by decide +kernel

private def box27773_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram31_left.bind (run row27773Orientation.signs 32 0x60a5a083a321a021a2b6a352a621a2b6a621b26490534231403143509540a2b6b264905342314031a62143509540a083a67390536072a3527632a781a28140319540a265715490536352615275328132827143515321802143505210))).map Grid.toRows)
private def box27773_7_gram32_run0 : Option (Grid 12) := box27773_7_gram32_run0Rows.map Grid.ofRows
private theorem box27773_7_gram32_run0_eq : (box27773_7_gram31_left.bind (run row27773Orientation.signs 32 0x60a5a083a321a021a2b6a352a621a2b6a621b26490534231403143509540a2b6b264905342314031a62143509540a083a67390536072a3527632a781a28140319540a265715490536352615275328132827143515321802143505210)) = box27773_7_gram32_run0 := by decide +kernel

private def box27773_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram32_run0.bind (run row27773Orientation.signs 14 0x60a5a083a321a021a2b6a352a621a2b6a621b2649053423140314350))).map Grid.toRows)
private def box27773_7_gram32_run32 : Option (Grid 12) := box27773_7_gram32_run32Rows.map Grid.ofRows
private theorem box27773_7_gram32_run32_eq : (box27773_7_gram32_run0.bind (run row27773Orientation.signs 14 0x60a5a083a321a021a2b6a352a621a2b6a621b2649053423140314350)) = box27773_7_gram32_run32 := by decide +kernel

private theorem box27773_7_gram32_run : box27773_7_gram31_left.bind (run row27773Orientation.signs 46 0x60a5a083a321a021a2b6a352a621a2b6a621b26490534231403143509540a2b6b264905342314031a62143509540a083a67390536072a3527632a781a28140319540a265715490536352615275328132827143515321802143505210) = box27773_7_gram32_run32 :=
  run_from_eq row27773Orientation.signs 32 14 0x60a5a083a321a021a2b6a352a621a2b6a621b26490534231403143509540a2b6b264905342314031a62143509540a083a67390536072a3527632a781a28140319540a265715490536352615275328132827143515321802143505210 box27773_7_gram32_run0_eq (box27773_7_gram32_run32_eq)

private def box27773_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram32_run32 0 0 0 5 (49537340430827) false).map Grid.toRows)
private def box27773_7_gram32_left : Option (Grid 12) := box27773_7_gram32_leftRows.map Grid.ofRows
private theorem box27773_7_gram32_left_eq : splitChild? row27773Orientation.signs box27773_7_gram32_run32 0 0 0 5 (49537340430827) false = box27773_7_gram32_left := by decide +kernel

private def box27773_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram32_run32 0 0 0 5 (49537340430827) true).map Grid.toRows)
private def box27773_7_gram32_right : Option (Grid 12) := box27773_7_gram32_rightRows.map Grid.ofRows
private theorem box27773_7_gram32_right_eq : splitChild? row27773Orientation.signs box27773_7_gram32_run32 0 0 0 5 (49537340430827) true = box27773_7_gram32_right := by decide +kernel

private def box27773_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram32_left.bind (run row27773Orientation.signs 32 0xba65b593a67363a2b562b362a362a35263527632a781a2815341732143509540a6b9b3a9a9b6a2b6b2a5a265a1657154b593a67396539053b362a35263526152763275324051a341534140315021a9509650a4506350435095405210))).map Grid.toRows)
private def box27773_7_gram33_run0 : Option (Grid 12) := box27773_7_gram33_run0Rows.map Grid.ofRows
private theorem box27773_7_gram33_run0_eq : (box27773_7_gram32_left.bind (run row27773Orientation.signs 32 0xba65b593a67363a2b562b362a362a35263527632a781a2815341732143509540a6b9b3a9a9b6a2b6b2a5a265a1657154b593a67396539053b362a35263526152763275324051a341534140315021a9509650a4506350435095405210)) = box27773_7_gram33_run0 := by decide +kernel

private def box27773_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram33_run0.bind (run row27773Orientation.signs 14 0xba65b593a67363a2b562b362a362a35263527632a781a28153417321))).map Grid.toRows)
private def box27773_7_gram33_run32 : Option (Grid 12) := box27773_7_gram33_run32Rows.map Grid.ofRows
private theorem box27773_7_gram33_run32_eq : (box27773_7_gram33_run0.bind (run row27773Orientation.signs 14 0xba65b593a67363a2b562b362a362a35263527632a781a28153417321)) = box27773_7_gram33_run32 := by decide +kernel

private theorem box27773_7_gram33_run : box27773_7_gram32_left.bind (run row27773Orientation.signs 46 0xba65b593a67363a2b562b362a362a35263527632a781a2815341732143509540a6b9b3a9a9b6a2b6b2a5a265a1657154b593a67396539053b362a35263526152763275324051a341534140315021a9509650a4506350435095405210) = box27773_7_gram33_run32 :=
  run_from_eq row27773Orientation.signs 32 14 0xba65b593a67363a2b562b362a362a35263527632a781a2815341732143509540a6b9b3a9a9b6a2b6b2a5a265a1657154b593a67396539053b362a35263526152763275324051a341534140315021a9509650a4506350435095405210 box27773_7_gram33_run0_eq (box27773_7_gram33_run32_eq)

def box27773_7_gram33 : Tree 12 := .close 46 0xba65b593a67363a2b562b362a362a35263527632a781a2815341732143509540a6b9b3a9a9b6a2b6b2a5a265a1657154b593a67396539053b362a35263526152763275324051a341534140315021a9509650a4506350435095405210
private theorem box27773_7_gram33_checked : box27773_7_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram33_run (by decide +kernel)

private def box27773_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram32_right.bind (run row27773Orientation.signs 5 0x60a59753905395404051))).map Grid.toRows)
private def box27773_7_gram34_run0 : Option (Grid 12) := box27773_7_gram34_run0Rows.map Grid.ofRows
private theorem box27773_7_gram34_run0_eq : (box27773_7_gram32_right.bind (run row27773Orientation.signs 5 0x60a59753905395404051)) = box27773_7_gram34_run0 := by decide +kernel

private theorem box27773_7_gram34_run : box27773_7_gram32_right.bind (run row27773Orientation.signs 5 0x60a59753905395404051) = box27773_7_gram34_run0 :=
  box27773_7_gram34_run0_eq

private def box27773_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram34_run0 0 0 0 5 (60637749172188) false).map Grid.toRows)
private def box27773_7_gram34_left : Option (Grid 12) := box27773_7_gram34_leftRows.map Grid.ofRows
private theorem box27773_7_gram34_left_eq : splitChild? row27773Orientation.signs box27773_7_gram34_run0 0 0 0 5 (60637749172188) false = box27773_7_gram34_left := by decide +kernel

private def box27773_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram34_run0 0 0 0 5 (60637749172188) true).map Grid.toRows)
private def box27773_7_gram34_right : Option (Grid 12) := box27773_7_gram34_rightRows.map Grid.ofRows
private theorem box27773_7_gram34_right_eq : splitChild? row27773Orientation.signs box27773_7_gram34_run0 0 0 0 5 (60637749172188) true = box27773_7_gram34_right := by decide +kernel

private def box27773_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram34_left.bind (run row27773Orientation.signs 30 0x90baa0b9b065a065b593a0836072b362a341a950a45063504350954060a5a065b2647054a083905375324051a3414231a45043503250954053105210))).map Grid.toRows)
private def box27773_7_gram35_run0 : Option (Grid 12) := box27773_7_gram35_run0Rows.map Grid.ofRows
private theorem box27773_7_gram35_run0_eq : (box27773_7_gram34_left.bind (run row27773Orientation.signs 30 0x90baa0b9b065a065b593a0836072b362a341a950a45063504350954060a5a065b2647054a083905375324051a3414231a45043503250954053105210)) = box27773_7_gram35_run0 := by decide +kernel

private theorem box27773_7_gram35_run : box27773_7_gram34_left.bind (run row27773Orientation.signs 30 0x90baa0b9b065a065b593a0836072b362a341a950a45063504350954060a5a065b2647054a083905375324051a3414231a45043503250954053105210) = box27773_7_gram35_run0 :=
  box27773_7_gram35_run0_eq

def box27773_7_gram35 : Tree 12 := .close 30 0x90baa0b9b065a065b593a0836072b362a341a950a45063504350954060a5a065b2647054a083905375324051a3414231a45043503250954053105210
private theorem box27773_7_gram35_checked : box27773_7_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram35_run (by decide +kernel)

private def box27773_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram34_right.bind (run row27773Orientation.signs 30 0x52b6b5a6b2a5b265b593a283b362a352a6506350b37660a5a265a065b794b264a0839753b792a3526352605276327532423163504350925053105210))).map Grid.toRows)
private def box27773_7_gram36_run0 : Option (Grid 12) := box27773_7_gram36_run0Rows.map Grid.ofRows
private theorem box27773_7_gram36_run0_eq : (box27773_7_gram34_right.bind (run row27773Orientation.signs 30 0x52b6b5a6b2a5b265b593a283b362a352a6506350b37660a5a265a065b794b264a0839753b792a3526352605276327532423163504350925053105210)) = box27773_7_gram36_run0 := by decide +kernel

private theorem box27773_7_gram36_run : box27773_7_gram34_right.bind (run row27773Orientation.signs 30 0x52b6b5a6b2a5b265b593a283b362a352a6506350b37660a5a265a065b794b264a0839753b792a3526352605276327532423163504350925053105210) = box27773_7_gram36_run0 :=
  box27773_7_gram36_run0_eq

def box27773_7_gram36 : Tree 12 := .close 30 0x52b6b5a6b2a5b265b593a283b362a352a6506350b37660a5a265a065b794b264a0839753b792a3526352605276327532423163504350925053105210
private theorem box27773_7_gram36_checked : box27773_7_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram36_run (by decide +kernel)

def box27773_7_gram34 : Tree 12 := .split 5 0x60a59753905395404051 0 5 (60637749172188) box27773_7_gram35 box27773_7_gram36
private theorem box27773_7_gram34_checked : box27773_7_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram34_run box27773_7_gram34_left_eq box27773_7_gram34_right_eq box27773_7_gram35_checked box27773_7_gram36_checked

def box27773_7_gram32 : Tree 12 := .split 46 0x60a5a083a321a021a2b6a352a621a2b6a621b26490534231403143509540a2b6b264905342314031a62143509540a083a67390536072a3527632a781a28140319540a265715490536352615275328132827143515321802143505210 0 5 (49537340430827) box27773_7_gram33 box27773_7_gram34
private theorem box27773_7_gram32_checked : box27773_7_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram32_run box27773_7_gram32_left_eq box27773_7_gram32_right_eq box27773_7_gram33_checked box27773_7_gram34_checked

private def box27773_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram31_right.bind (run row27773Orientation.signs 8 0xa2818271a3218021a2838132a2818271))).map Grid.toRows)
private def box27773_7_gram37_run0 : Option (Grid 12) := box27773_7_gram37_run0Rows.map Grid.ofRows
private theorem box27773_7_gram37_run0_eq : (box27773_7_gram31_right.bind (run row27773Orientation.signs 8 0xa2818271a3218021a2838132a2818271)) = box27773_7_gram37_run0 := by decide +kernel

private theorem box27773_7_gram37_run : box27773_7_gram31_right.bind (run row27773Orientation.signs 8 0xa2818271a3218021a2838132a2818271) = box27773_7_gram37_run0 :=
  box27773_7_gram37_run0_eq

private def box27773_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram37_run0 0 0 0 5 (93938975396271) false).map Grid.toRows)
private def box27773_7_gram37_left : Option (Grid 12) := box27773_7_gram37_leftRows.map Grid.ofRows
private theorem box27773_7_gram37_left_eq : splitChild? row27773Orientation.signs box27773_7_gram37_run0 0 0 0 5 (93938975396271) false = box27773_7_gram37_left := by decide +kernel

private def box27773_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram37_run0 0 0 0 5 (93938975396271) true).map Grid.toRows)
private def box27773_7_gram37_right : Option (Grid 12) := box27773_7_gram37_rightRows.map Grid.ofRows
private theorem box27773_7_gram37_right_eq : splitChild? row27773Orientation.signs box27773_7_gram37_run0 0 0 0 5 (93938975396271) true = box27773_7_gram37_right := by decide +kernel

private def box27773_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram37_left.bind (run row27773Orientation.signs 32 0x216561a2a281a6b9a9b6a1656182813282a1a621a950965096409540612086a560a5a265a065a0839053a352a621a32195408530a265a653905363526152605285324051532195405210))).map Grid.toRows)
private def box27773_7_gram38_run0 : Option (Grid 12) := box27773_7_gram38_run0Rows.map Grid.ofRows
private theorem box27773_7_gram38_run0_eq : (box27773_7_gram37_left.bind (run row27773Orientation.signs 32 0x216561a2a281a6b9a9b6a1656182813282a1a621a950965096409540612086a560a5a265a065a0839053a352a621a32195408530a265a653905363526152605285324051532195405210)) = box27773_7_gram38_run0 := by decide +kernel

private def box27773_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram38_run0.bind (run row27773Orientation.signs 5 0x216561a2a281a6b9a9b6))).map Grid.toRows)
private def box27773_7_gram38_run32 : Option (Grid 12) := box27773_7_gram38_run32Rows.map Grid.ofRows
private theorem box27773_7_gram38_run32_eq : (box27773_7_gram38_run0.bind (run row27773Orientation.signs 5 0x216561a2a281a6b9a9b6)) = box27773_7_gram38_run32 := by decide +kernel

private theorem box27773_7_gram38_run : box27773_7_gram37_left.bind (run row27773Orientation.signs 37 0x216561a2a281a6b9a9b6a1656182813282a1a621a950965096409540612086a560a5a265a065a0839053a352a621a32195408530a265a653905363526152605285324051532195405210) = box27773_7_gram38_run32 :=
  run_from_eq row27773Orientation.signs 32 5 0x216561a2a281a6b9a9b6a1656182813282a1a621a950965096409540612086a560a5a265a065a0839053a352a621a32195408530a265a653905363526152605285324051532195405210 box27773_7_gram38_run0_eq (box27773_7_gram38_run32_eq)

def box27773_7_gram38 : Tree 12 := .close 37 0x216561a2a281a6b9a9b6a1656182813282a1a621a950965096409540612086a560a5a265a065a0839053a352a621a32195408530a265a653905363526152605285324051532195405210
private theorem box27773_7_gram38_checked : box27773_7_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram38_run (by decide +kernel)

private def box27773_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram37_right.bind (run row27773Orientation.signs 17 0x8162615282315210321021a886a5a265853282a1a621a265a6536352853053105210))).map Grid.toRows)
private def box27773_7_gram39_run0 : Option (Grid 12) := box27773_7_gram39_run0Rows.map Grid.ofRows
private theorem box27773_7_gram39_run0_eq : (box27773_7_gram37_right.bind (run row27773Orientation.signs 17 0x8162615282315210321021a886a5a265853282a1a621a265a6536352853053105210)) = box27773_7_gram39_run0 := by decide +kernel

private theorem box27773_7_gram39_run : box27773_7_gram37_right.bind (run row27773Orientation.signs 17 0x8162615282315210321021a886a5a265853282a1a621a265a6536352853053105210) = box27773_7_gram39_run0 :=
  box27773_7_gram39_run0_eq

def box27773_7_gram39 : Tree 12 := .close 17 0x8162615282315210321021a886a5a265853282a1a621a265a6536352853053105210
private theorem box27773_7_gram39_checked : box27773_7_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram39_run (by decide +kernel)

def box27773_7_gram37 : Tree 12 := .split 8 0xa2818271a3218021a2838132a2818271 0 5 (93938975396271) box27773_7_gram38 box27773_7_gram39
private theorem box27773_7_gram37_checked : box27773_7_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram37_run box27773_7_gram37_left_eq box27773_7_gram37_right_eq box27773_7_gram38_checked box27773_7_gram39_checked

def box27773_7_gram31 : Tree 12 := .split 22 0x81326132703282718231732150212130321021303210637281322130321021303210a2877642827121303210 0 5 (71738157913549) box27773_7_gram32 box27773_7_gram37
theorem box27773_7_gram31_checked : box27773_7_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram31_run box27773_7_gram31_left_eq box27773_7_gram31_right_eq box27773_7_gram32_checked box27773_7_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
