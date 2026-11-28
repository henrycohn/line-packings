module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box06.Bounds

/-! # Gram checks for row 27773 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram1_right.bind (run row27773Orientation.signs 28 0x813261327032827182317321502121303210637281328271823121303210813282712130321021303210764221303210a287823121303210))).map Grid.toRows)
private def box27773_6_gram29_run0 : Option (Grid 12) := box27773_6_gram29_run0Rows.map Grid.ofRows
private theorem box27773_6_gram29_run0_eq : (box27773_6_gram1_right.bind (run row27773Orientation.signs 28 0x813261327032827182317321502121303210637281328271823121303210813282712130321021303210764221303210a287823121303210)) = box27773_6_gram29_run0 := by decide +kernel

private theorem box27773_6_gram29_run : box27773_6_gram1_right.bind (run row27773Orientation.signs 28 0x813261327032827182317321502121303210637281328271823121303210813282712130321021303210764221303210a287823121303210) = box27773_6_gram29_run0 :=
  box27773_6_gram29_run0_eq

private def box27773_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram29_run0 0 0 0 5 (70749107952831) false).map Grid.toRows)
private def box27773_6_gram29_left : Option (Grid 12) := box27773_6_gram29_leftRows.map Grid.ofRows
private theorem box27773_6_gram29_left_eq : splitChild? row27773Orientation.signs box27773_6_gram29_run0 0 0 0 5 (70749107952831) false = box27773_6_gram29_left := by decide +kernel

private def box27773_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram29_run0 0 0 0 5 (70749107952831) true).map Grid.toRows)
private def box27773_6_gram29_right : Option (Grid 12) := box27773_6_gram29_rightRows.map Grid.ofRows
private theorem box27773_6_gram29_right_eq : splitChild? row27773Orientation.signs box27773_6_gram29_run0 0 0 0 5 (70749107952831) true = box27773_6_gram29_right := by decide +kernel

private def box27773_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram29_left.bind (run row27773Orientation.signs 32 0x60a5a083a321a021a2b6a352a621a2b6a62190539540a2b661a4b264905342314031a621a45043509540a083a67390536072a3527632a7814031a3218021702143509540a475a26571549053635261527532a2814351a051532195405210))).map Grid.toRows)
private def box27773_6_gram30_run0 : Option (Grid 12) := box27773_6_gram30_run0Rows.map Grid.ofRows
private theorem box27773_6_gram30_run0_eq : (box27773_6_gram29_left.bind (run row27773Orientation.signs 32 0x60a5a083a321a021a2b6a352a621a2b6a62190539540a2b661a4b264905342314031a621a45043509540a083a67390536072a3527632a7814031a3218021702143509540a475a26571549053635261527532a2814351a051532195405210)) = box27773_6_gram30_run0 := by decide +kernel

private def box27773_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram30_run0.bind (run row27773Orientation.signs 15 0x60a5a083a321a021a2b6a352a621a2b6a62190539540a2b661a4b2649053))).map Grid.toRows)
private def box27773_6_gram30_run32 : Option (Grid 12) := box27773_6_gram30_run32Rows.map Grid.ofRows
private theorem box27773_6_gram30_run32_eq : (box27773_6_gram30_run0.bind (run row27773Orientation.signs 15 0x60a5a083a321a021a2b6a352a621a2b6a62190539540a2b661a4b2649053)) = box27773_6_gram30_run32 := by decide +kernel

private theorem box27773_6_gram30_run : box27773_6_gram29_left.bind (run row27773Orientation.signs 47 0x60a5a083a321a021a2b6a352a621a2b6a62190539540a2b661a4b264905342314031a621a45043509540a083a67390536072a3527632a7814031a3218021702143509540a475a26571549053635261527532a2814351a051532195405210) = box27773_6_gram30_run32 :=
  run_from_eq row27773Orientation.signs 32 15 0x60a5a083a321a021a2b6a352a621a2b6a62190539540a2b661a4b264905342314031a621a45043509540a083a67390536072a3527632a7814031a3218021702143509540a475a26571549053635261527532a2814351a051532195405210 box27773_6_gram30_run0_eq (box27773_6_gram30_run32_eq)

private def box27773_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram30_run32 0 0 0 5 (48399971486767) false).map Grid.toRows)
private def box27773_6_gram30_left : Option (Grid 12) := box27773_6_gram30_leftRows.map Grid.ofRows
private theorem box27773_6_gram30_left_eq : splitChild? row27773Orientation.signs box27773_6_gram30_run32 0 0 0 5 (48399971486767) false = box27773_6_gram30_left := by decide +kernel

private def box27773_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram30_run32 0 0 0 5 (48399971486767) true).map Grid.toRows)
private def box27773_6_gram30_right : Option (Grid 12) := box27773_6_gram30_rightRows.map Grid.ofRows
private theorem box27773_6_gram30_right_eq : splitChild? row27773Orientation.signs box27773_6_gram30_run32 0 0 0 5 (48399971486767) true = box27773_6_gram30_right := by decide +kernel

private def box27773_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram30_left.bind (run row27773Orientation.signs 32 0xa05353a2a3626342a281a261534164a06490a650a450435096baa6b9a9b660a5a265a165a083a67396539053a35263526152605276324251a0514051a341534140315021a9509650a4506350435095405210))).map Grid.toRows)
private def box27773_6_gram31_run0 : Option (Grid 12) := box27773_6_gram31_run0Rows.map Grid.ofRows
private theorem box27773_6_gram31_run0_eq : (box27773_6_gram30_left.bind (run row27773Orientation.signs 32 0xa05353a2a3626342a281a261534164a06490a650a450435096baa6b9a9b660a5a265a165a083a67396539053a35263526152605276324251a0514051a341534140315021a9509650a4506350435095405210)) = box27773_6_gram31_run0 := by decide +kernel

private def box27773_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram31_run0.bind (run row27773Orientation.signs 9 0xa05353a2a3626342a281a261534164a06490))).map Grid.toRows)
private def box27773_6_gram31_run32 : Option (Grid 12) := box27773_6_gram31_run32Rows.map Grid.ofRows
private theorem box27773_6_gram31_run32_eq : (box27773_6_gram31_run0.bind (run row27773Orientation.signs 9 0xa05353a2a3626342a281a261534164a06490)) = box27773_6_gram31_run32 := by decide +kernel

private theorem box27773_6_gram31_run : box27773_6_gram30_left.bind (run row27773Orientation.signs 41 0xa05353a2a3626342a281a261534164a06490a650a450435096baa6b9a9b660a5a265a165a083a67396539053a35263526152605276324251a0514051a341534140315021a9509650a4506350435095405210) = box27773_6_gram31_run32 :=
  run_from_eq row27773Orientation.signs 32 9 0xa05353a2a3626342a281a261534164a06490a650a450435096baa6b9a9b660a5a265a165a083a67396539053a35263526152605276324251a0514051a341534140315021a9509650a4506350435095405210 box27773_6_gram31_run0_eq (box27773_6_gram31_run32_eq)

def box27773_6_gram31 : Tree 12 := .close 41 0xa05353a2a3626342a281a261534164a06490a650a450435096baa6b9a9b660a5a265a165a083a67396539053a35263526152605276324251a0514051a341534140315021a9509650a4506350435095405210
private theorem box27773_6_gram31_checked : box27773_6_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram31_run (by decide +kernel)

private def box27773_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram30_right.bind (run row27773Orientation.signs 6 0x97539053954060a5a0654051))).map Grid.toRows)
private def box27773_6_gram32_run0 : Option (Grid 12) := box27773_6_gram32_run0Rows.map Grid.ofRows
private theorem box27773_6_gram32_run0_eq : (box27773_6_gram30_right.bind (run row27773Orientation.signs 6 0x97539053954060a5a0654051)) = box27773_6_gram32_run0 := by decide +kernel

private theorem box27773_6_gram32_run : box27773_6_gram30_right.bind (run row27773Orientation.signs 6 0x97539053954060a5a0654051) = box27773_6_gram32_run0 :=
  box27773_6_gram32_run0_eq

private def box27773_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram32_run0 0 0 0 5 (59574539719799) false).map Grid.toRows)
private def box27773_6_gram32_left : Option (Grid 12) := box27773_6_gram32_leftRows.map Grid.ofRows
private theorem box27773_6_gram32_left_eq : splitChild? row27773Orientation.signs box27773_6_gram32_run0 0 0 0 5 (59574539719799) false = box27773_6_gram32_left := by decide +kernel

private def box27773_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram32_run0 0 0 0 5 (59574539719799) true).map Grid.toRows)
private def box27773_6_gram32_right : Option (Grid 12) := box27773_6_gram32_rightRows.map Grid.ofRows
private theorem box27773_6_gram32_right_eq : splitChild? row27773Orientation.signs box27773_6_gram32_run0 0 0 0 5 (59574539719799) true = box27773_6_gram32_right := by decide +kernel

private def box27773_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram32_left.bind (run row27773Orientation.signs 32 0x50b6b0a5b065a06560a4a674b593a0836072b3627632a341a450635043509540a6b9a9b660a5a065a674b2647054a083a352763275324051a3414231a9509650a450635043503250954053105210))).map Grid.toRows)
private def box27773_6_gram33_run0 : Option (Grid 12) := box27773_6_gram33_run0Rows.map Grid.ofRows
private theorem box27773_6_gram33_run0_eq : (box27773_6_gram32_left.bind (run row27773Orientation.signs 32 0x50b6b0a5b065a06560a4a674b593a0836072b3627632a341a450635043509540a6b9a9b660a5a065a674b2647054a083a352763275324051a3414231a9509650a450635043503250954053105210)) = box27773_6_gram33_run0 := by decide +kernel

private def box27773_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram33_run0.bind (run row27773Orientation.signs 7 0x50b6b0a5b065a06560a4a674b593))).map Grid.toRows)
private def box27773_6_gram33_run32 : Option (Grid 12) := box27773_6_gram33_run32Rows.map Grid.ofRows
private theorem box27773_6_gram33_run32_eq : (box27773_6_gram33_run0.bind (run row27773Orientation.signs 7 0x50b6b0a5b065a06560a4a674b593)) = box27773_6_gram33_run32 := by decide +kernel

private theorem box27773_6_gram33_run : box27773_6_gram32_left.bind (run row27773Orientation.signs 39 0x50b6b0a5b065a06560a4a674b593a0836072b3627632a341a450635043509540a6b9a9b660a5a065a674b2647054a083a352763275324051a3414231a9509650a450635043503250954053105210) = box27773_6_gram33_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0x50b6b0a5b065a06560a4a674b593a0836072b3627632a341a450635043509540a6b9a9b660a5a065a674b2647054a083a352763275324051a3414231a9509650a450635043503250954053105210 box27773_6_gram33_run0_eq (box27773_6_gram33_run32_eq)

def box27773_6_gram33 : Tree 12 := .close 39 0x50b6b0a5b065a06560a4a674b593a0836072b3627632a341a450635043509540a6b9a9b660a5a065a674b2647054a083a352763275324051a3414231a9509650a450635043503250954053105210
private theorem box27773_6_gram33_checked : box27773_6_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram33_run (by decide +kernel)

private def box27773_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram32_right.bind (run row27773Orientation.signs 32 0xb076b7a5b0a560a5b065a0657094b593a0839053b362a352763263509540a6b9a9b6b37660a5a265b794b2647054a08397539653b792a35263526052763275324051a3414231a9509650a450635043509250954053105210))).map Grid.toRows)
private def box27773_6_gram34_run0 : Option (Grid 12) := box27773_6_gram34_run0Rows.map Grid.ofRows
private theorem box27773_6_gram34_run0_eq : (box27773_6_gram32_right.bind (run row27773Orientation.signs 32 0xb076b7a5b0a560a5b065a0657094b593a0839053b362a352763263509540a6b9a9b6b37660a5a265b794b2647054a08397539653b792a35263526052763275324051a3414231a9509650a450635043509250954053105210)) = box27773_6_gram34_run0 := by decide +kernel

private def box27773_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram34_run0.bind (run row27773Orientation.signs 12 0xb076b7a5b0a560a5b065a0657094b593a0839053b362a352))).map Grid.toRows)
private def box27773_6_gram34_run32 : Option (Grid 12) := box27773_6_gram34_run32Rows.map Grid.ofRows
private theorem box27773_6_gram34_run32_eq : (box27773_6_gram34_run0.bind (run row27773Orientation.signs 12 0xb076b7a5b0a560a5b065a0657094b593a0839053b362a352)) = box27773_6_gram34_run32 := by decide +kernel

private theorem box27773_6_gram34_run : box27773_6_gram32_right.bind (run row27773Orientation.signs 44 0xb076b7a5b0a560a5b065a0657094b593a0839053b362a352763263509540a6b9a9b6b37660a5a265b794b2647054a08397539653b792a35263526052763275324051a3414231a9509650a450635043509250954053105210) = box27773_6_gram34_run32 :=
  run_from_eq row27773Orientation.signs 32 12 0xb076b7a5b0a560a5b065a0657094b593a0839053b362a352763263509540a6b9a9b6b37660a5a265b794b2647054a08397539653b792a35263526052763275324051a3414231a9509650a450635043509250954053105210 box27773_6_gram34_run0_eq (box27773_6_gram34_run32_eq)

def box27773_6_gram34 : Tree 12 := .close 44 0xb076b7a5b0a560a5b065a0657094b593a0839053b362a352763263509540a6b9a9b6b37660a5a265b794b2647054a08397539653b792a35263526052763275324051a3414231a9509650a450635043509250954053105210
private theorem box27773_6_gram34_checked : box27773_6_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram34_run (by decide +kernel)

def box27773_6_gram32 : Tree 12 := .split 6 0x97539053954060a5a0654051 0 5 (59574539719799) box27773_6_gram33 box27773_6_gram34
private theorem box27773_6_gram32_checked : box27773_6_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram32_run box27773_6_gram32_left_eq box27773_6_gram32_right_eq box27773_6_gram33_checked box27773_6_gram34_checked

def box27773_6_gram30 : Tree 12 := .split 47 0x60a5a083a321a021a2b6a352a621a2b6a62190539540a2b661a4b264905342314031a621a45043509540a083a67390536072a3527632a7814031a3218021702143509540a475a26571549053635261527532a2814351a051532195405210 0 5 (48399971486767) box27773_6_gram31 box27773_6_gram32
private theorem box27773_6_gram30_checked : box27773_6_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram30_run box27773_6_gram30_left_eq box27773_6_gram30_right_eq box27773_6_gram31_checked box27773_6_gram32_checked

private def box27773_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram29_right.bind (run row27773Orientation.signs 15 0xa265a653a321a265a653a321a265a653a3218021a265a281405153215210))).map Grid.toRows)
private def box27773_6_gram35_run0 : Option (Grid 12) := box27773_6_gram35_run0Rows.map Grid.ofRows
private theorem box27773_6_gram35_run0_eq : (box27773_6_gram29_right.bind (run row27773Orientation.signs 15 0xa265a653a321a265a653a321a265a653a3218021a265a281405153215210)) = box27773_6_gram35_run0 := by decide +kernel

private theorem box27773_6_gram35_run : box27773_6_gram29_right.bind (run row27773Orientation.signs 15 0xa265a653a321a265a653a321a265a653a3218021a265a281405153215210) = box27773_6_gram35_run0 :=
  box27773_6_gram35_run0_eq

private def box27773_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram35_run0 0 0 0 5 (93098244418894) false).map Grid.toRows)
private def box27773_6_gram35_left : Option (Grid 12) := box27773_6_gram35_leftRows.map Grid.ofRows
private theorem box27773_6_gram35_left_eq : splitChild? row27773Orientation.signs box27773_6_gram35_run0 0 0 0 5 (93098244418894) false = box27773_6_gram35_left := by decide +kernel

private def box27773_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram35_run0 0 0 0 5 (93098244418894) true).map Grid.toRows)
private def box27773_6_gram35_right : Option (Grid 12) := box27773_6_gram35_rightRows.map Grid.ofRows
private theorem box27773_6_gram35_right_eq : splitChild? row27773Orientation.signs box27773_6_gram35_run0 0 0 0 5 (93098244418894) true = box27773_6_gram35_right := by decide +kernel

private def box27773_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram35_left.bind (run row27773Orientation.signs 32 0xa6216150a6b921a8a9b660a5a165a08361a2a182618282a1a281a621a321a950965096409540612086a560a5a265a065a0839053a3528532813282a1a621a32195408530a265a65390536352615260524051a321532195405210))).map Grid.toRows)
private def box27773_6_gram36_run0 : Option (Grid 12) := box27773_6_gram36_run0Rows.map Grid.ofRows
private theorem box27773_6_gram36_run0_eq : (box27773_6_gram35_left.bind (run row27773Orientation.signs 32 0xa6216150a6b921a8a9b660a5a165a08361a2a182618282a1a281a621a321a950965096409540612086a560a5a265a065a0839053a3528532813282a1a621a32195408530a265a65390536352615260524051a321532195405210)) = box27773_6_gram36_run0 := by decide +kernel

private def box27773_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram36_run0.bind (run row27773Orientation.signs 13 0xa6216150a6b921a8a9b660a5a165a08361a2a182618282a1a281))).map Grid.toRows)
private def box27773_6_gram36_run32 : Option (Grid 12) := box27773_6_gram36_run32Rows.map Grid.ofRows
private theorem box27773_6_gram36_run32_eq : (box27773_6_gram36_run0.bind (run row27773Orientation.signs 13 0xa6216150a6b921a8a9b660a5a165a08361a2a182618282a1a281)) = box27773_6_gram36_run32 := by decide +kernel

private theorem box27773_6_gram36_run : box27773_6_gram35_left.bind (run row27773Orientation.signs 45 0xa6216150a6b921a8a9b660a5a165a08361a2a182618282a1a281a621a321a950965096409540612086a560a5a265a065a0839053a3528532813282a1a621a32195408530a265a65390536352615260524051a321532195405210) = box27773_6_gram36_run32 :=
  run_from_eq row27773Orientation.signs 32 13 0xa6216150a6b921a8a9b660a5a165a08361a2a182618282a1a281a621a321a950965096409540612086a560a5a265a065a0839053a3528532813282a1a621a32195408530a265a65390536352615260524051a321532195405210 box27773_6_gram36_run0_eq (box27773_6_gram36_run32_eq)

def box27773_6_gram36 : Tree 12 := .close 45 0xa6216150a6b921a8a9b660a5a165a08361a2a182618282a1a281a621a321a950965096409540612086a560a5a265a065a0839053a3528532813282a1a621a32195408530a265a65390536352615260524051a321532195405210
private theorem box27773_6_gram36_checked : box27773_6_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram36_run (by decide +kernel)

private def box27773_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram35_right.bind (run row27773Orientation.signs 6 0x21a8a265a621a65363525210))).map Grid.toRows)
private def box27773_6_gram37_run0 : Option (Grid 12) := box27773_6_gram37_run0Rows.map Grid.ofRows
private theorem box27773_6_gram37_run0_eq : (box27773_6_gram35_right.bind (run row27773Orientation.signs 6 0x21a8a265a621a65363525210)) = box27773_6_gram37_run0 := by decide +kernel

private theorem box27773_6_gram37_run : box27773_6_gram35_right.bind (run row27773Orientation.signs 6 0x21a8a265a621a65363525210) = box27773_6_gram37_run0 :=
  box27773_6_gram37_run0_eq

def box27773_6_gram37 : Tree 12 := .close 6 0x21a8a265a621a65363525210
private theorem box27773_6_gram37_checked : box27773_6_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram37_run (by decide +kernel)

def box27773_6_gram35 : Tree 12 := .split 15 0xa265a653a321a265a653a321a265a653a3218021a265a281405153215210 0 5 (93098244418894) box27773_6_gram36 box27773_6_gram37
private theorem box27773_6_gram35_checked : box27773_6_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram35_run box27773_6_gram35_left_eq box27773_6_gram35_right_eq box27773_6_gram36_checked box27773_6_gram37_checked

def box27773_6_gram29 : Tree 12 := .split 28 0x813261327032827182317321502121303210637281328271823121303210813282712130321021303210764221303210a287823121303210 0 5 (70749107952831) box27773_6_gram30 box27773_6_gram35
theorem box27773_6_gram29_checked : box27773_6_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram29_run box27773_6_gram29_left_eq box27773_6_gram29_right_eq box27773_6_gram30_checked box27773_6_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
