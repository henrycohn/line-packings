module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1288_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_17_gram1289_run0 : Option (Grid 12) := box27686_17_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1289_run0_eq : (box27686_17_gram1288_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_17_gram1289_run0 := by decide +kernel

private theorem box27686_17_gram1289_run : box27686_17_gram1288_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_17_gram1289_run0 :=
  box27686_17_gram1289_run0_eq

private def box27686_17_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1289_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram1289_left : Option (Grid 12) := box27686_17_gram1289_leftRows.map Grid.ofRows
private theorem box27686_17_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1289_run0 0 0 3 7 (75957669076354) false = box27686_17_gram1289_left := by decide +kernel

private def box27686_17_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1289_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram1289_right : Option (Grid 12) := box27686_17_gram1289_rightRows.map Grid.ofRows
private theorem box27686_17_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1289_run0 0 0 3 7 (75957669076354) true = box27686_17_gram1289_right := by decide +kernel

private theorem box27686_17_gram1290_run : box27686_17_gram1289_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1289_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1289_left

private def box27686_17_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1289_left 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1290_left : Option (Grid 12) := box27686_17_gram1290_leftRows.map Grid.ofRows
private theorem box27686_17_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1289_left 0 0 1 7 (-80379861973071) false = box27686_17_gram1290_left := by decide +kernel

private def box27686_17_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1289_left 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1290_right : Option (Grid 12) := box27686_17_gram1290_rightRows.map Grid.ofRows
private theorem box27686_17_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1289_left 0 0 1 7 (-80379861973071) true = box27686_17_gram1290_right := by decide +kernel

private def box27686_17_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1290_left.bind (run row27686Orientation.signs 21 0x84938193987398a084a0a9409840974084a787a38493a0738073a341403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1291_run0 : Option (Grid 12) := box27686_17_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1291_run0_eq : (box27686_17_gram1290_left.bind (run row27686Orientation.signs 21 0x84938193987398a084a0a9409840974084a787a38493a0738073a341403187a39143a471a37143717031)) = box27686_17_gram1291_run0 := by decide +kernel

private theorem box27686_17_gram1291_run : box27686_17_gram1290_left.bind (run row27686Orientation.signs 21 0x84938193987398a084a0a9409840974084a787a38493a0738073a341403187a39143a471a37143717031) = box27686_17_gram1291_run0 :=
  box27686_17_gram1291_run0_eq

private def box27686_17_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1291_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1291_left : Option (Grid 12) := box27686_17_gram1291_leftRows.map Grid.ofRows
private theorem box27686_17_gram1291_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1291_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1291_left := by decide +kernel

private def box27686_17_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1291_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1291_right : Option (Grid 12) := box27686_17_gram1291_rightRows.map Grid.ofRows
private theorem box27686_17_gram1291_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1291_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1291_right := by decide +kernel

private def box27686_17_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1291_left.bind (run row27686Orientation.signs 5 0xa084807387a1a471a051))).map Grid.toRows)
private def box27686_17_gram1292_run0 : Option (Grid 12) := box27686_17_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1292_run0_eq : (box27686_17_gram1291_left.bind (run row27686Orientation.signs 5 0xa084807387a1a471a051)) = box27686_17_gram1292_run0 := by decide +kernel

private theorem box27686_17_gram1292_run : box27686_17_gram1291_left.bind (run row27686Orientation.signs 5 0xa084807387a1a471a051) = box27686_17_gram1292_run0 :=
  box27686_17_gram1292_run0_eq

def box27686_17_gram1292 : Tree 12 := .close 5 0xa084807387a1a471a051
private theorem box27686_17_gram1292_checked : box27686_17_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1291_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1292_run (by decide +kernel)

private def box27686_17_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1291_right.bind (run row27686Orientation.signs 12 0x93a898a3a983a341a490a94090a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram1293_run0 : Option (Grid 12) := box27686_17_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1293_run0_eq : (box27686_17_gram1291_right.bind (run row27686Orientation.signs 12 0x93a898a3a983a341a490a94090a3a983a073a471a051a341)) = box27686_17_gram1293_run0 := by decide +kernel

private theorem box27686_17_gram1293_run : box27686_17_gram1291_right.bind (run row27686Orientation.signs 12 0x93a898a3a983a341a490a94090a3a983a073a471a051a341) = box27686_17_gram1293_run0 :=
  box27686_17_gram1293_run0_eq

def box27686_17_gram1293 : Tree 12 := .close 12 0x93a898a3a983a341a490a94090a3a983a073a471a051a341
private theorem box27686_17_gram1293_checked : box27686_17_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1291_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1293_run (by decide +kernel)

def box27686_17_gram1291 : Tree 12 := .split 21 0x84938193987398a084a0a9409840974084a787a38493a0738073a341403187a39143a471a37143717031 1 10 (126464569001375) box27686_17_gram1292 box27686_17_gram1293
private theorem box27686_17_gram1291_checked : box27686_17_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1290_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1291_run box27686_17_gram1291_left_eq box27686_17_gram1291_right_eq box27686_17_gram1292_checked box27686_17_gram1293_checked

private def box27686_17_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1290_right.bind (run row27686Orientation.signs 23 0x874181939840849398a084a0a9409840974091408493217380734031327084a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1294_run0 : Option (Grid 12) := box27686_17_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1294_run0_eq : (box27686_17_gram1290_right.bind (run row27686Orientation.signs 23 0x874181939840849398a084a0a9409840974091408493217380734031327084a787a3a0739143a471a37143717031)) = box27686_17_gram1294_run0 := by decide +kernel

private theorem box27686_17_gram1294_run : box27686_17_gram1290_right.bind (run row27686Orientation.signs 23 0x874181939840849398a084a0a9409840974091408493217380734031327084a787a3a0739143a471a37143717031) = box27686_17_gram1294_run0 :=
  box27686_17_gram1294_run0_eq

private def box27686_17_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1294_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1294_left : Option (Grid 12) := box27686_17_gram1294_leftRows.map Grid.ofRows
private theorem box27686_17_gram1294_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1294_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1294_left := by decide +kernel

private def box27686_17_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1294_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1294_right : Option (Grid 12) := box27686_17_gram1294_rightRows.map Grid.ofRows
private theorem box27686_17_gram1294_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1294_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1294_right := by decide +kernel

private def box27686_17_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1294_left.bind (run row27686Orientation.signs 19 0x91a891748193a98397839873917387a19731a940a0849174819397839873807387a1a471a371))).map Grid.toRows)
private def box27686_17_gram1295_run0 : Option (Grid 12) := box27686_17_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1295_run0_eq : (box27686_17_gram1294_left.bind (run row27686Orientation.signs 19 0x91a891748193a98397839873917387a19731a940a0849174819397839873807387a1a471a371)) = box27686_17_gram1295_run0 := by decide +kernel

private theorem box27686_17_gram1295_run : box27686_17_gram1294_left.bind (run row27686Orientation.signs 19 0x91a891748193a98397839873917387a19731a940a0849174819397839873807387a1a471a371) = box27686_17_gram1295_run0 :=
  box27686_17_gram1295_run0_eq

def box27686_17_gram1295 : Tree 12 := .close 19 0x91a891748193a98397839873917387a19731a940a0849174819397839873807387a1a471a371
private theorem box27686_17_gram1295_checked : box27686_17_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1294_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1295_run (by decide +kernel)

private def box27686_17_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1294_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b781b28187418490b398b198b265b1848193b5739173b78190319840b398b19884a782a79174b7939783b1838273807387a1874190319840b39881939173903184a0984084a791749783807387a181935273917387419174978387a181935341984084a787a3a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1296_run0 : Option (Grid 12) := box27686_17_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1296_run0_eq : (box27686_17_gram1294_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b781b28187418490b398b198b265b1848193b5739173b78190319840b398b19884a782a79174b7939783b1838273807387a1874190319840b39881939173903184a0984084a791749783807387a181935273917387419174978387a181935341984084a787a3a07375a154a1a471a051a341)) = box27686_17_gram1296_run0 := by decide +kernel

private def box27686_17_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1296_run0.bind (run row27686Orientation.signs 30 0xb265b573b273b753b562b781b28187418490b398b198b265b1848193b5739173b78190319840b398b19884a782a79174b7939783b1838273807387a1))).map Grid.toRows)
private def box27686_17_gram1296_run32 : Option (Grid 12) := box27686_17_gram1296_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1296_run32_eq : (box27686_17_gram1296_run0.bind (run row27686Orientation.signs 30 0xb265b573b273b753b562b781b28187418490b398b198b265b1848193b5739173b78190319840b398b19884a782a79174b7939783b1838273807387a1)) = box27686_17_gram1296_run32 := by decide +kernel

private theorem box27686_17_gram1296_run : box27686_17_gram1294_right.bind (run row27686Orientation.signs 62 0xb265b573b273b753b562b781b28187418490b398b198b265b1848193b5739173b78190319840b398b19884a782a79174b7939783b1838273807387a1874190319840b39881939173903184a0984084a791749783807387a181935273917387419174978387a181935341984084a787a3a07375a154a1a471a051a341) = box27686_17_gram1296_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb265b573b273b753b562b781b28187418490b398b198b265b1848193b5739173b78190319840b398b19884a782a79174b7939783b1838273807387a1874190319840b39881939173903184a0984084a791749783807387a181935273917387419174978387a181935341984084a787a3a07375a154a1a471a051a341 box27686_17_gram1296_run0_eq (box27686_17_gram1296_run32_eq)

def box27686_17_gram1296 : Tree 12 := .close 62 0xb265b573b273b753b562b781b28187418490b398b198b265b1848193b5739173b78190319840b398b19884a782a79174b7939783b1838273807387a1874190319840b39881939173903184a0984084a791749783807387a181935273917387419174978387a181935341984084a787a3a07375a154a1a471a051a341
private theorem box27686_17_gram1296_checked : box27686_17_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1294_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1296_run (by decide +kernel)

def box27686_17_gram1294 : Tree 12 := .split 23 0x874181939840849398a084a0a9409840974091408493217380734031327084a787a3a0739143a471a37143717031 1 10 (126464569001375) box27686_17_gram1295 box27686_17_gram1296
private theorem box27686_17_gram1294_checked : box27686_17_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1290_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1294_run box27686_17_gram1294_left_eq box27686_17_gram1294_right_eq box27686_17_gram1295_checked box27686_17_gram1296_checked

def box27686_17_gram1290 : Tree 12 := .split 0 0x0 1 7 (-80379861973071) box27686_17_gram1291 box27686_17_gram1294
private theorem box27686_17_gram1290_checked : box27686_17_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1289_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1290_run box27686_17_gram1290_left_eq box27686_17_gram1290_right_eq box27686_17_gram1291_checked box27686_17_gram1294_checked

private def box27686_17_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1289_right.bind (run row27686Orientation.signs 2 0x92403271))).map Grid.toRows)
private def box27686_17_gram1297_run0 : Option (Grid 12) := box27686_17_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1297_run0_eq : (box27686_17_gram1289_right.bind (run row27686Orientation.signs 2 0x92403271)) = box27686_17_gram1297_run0 := by decide +kernel

private theorem box27686_17_gram1297_run : box27686_17_gram1289_right.bind (run row27686Orientation.signs 2 0x92403271) = box27686_17_gram1297_run0 :=
  box27686_17_gram1297_run0_eq

private def box27686_17_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1297_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1297_left : Option (Grid 12) := box27686_17_gram1297_leftRows.map Grid.ofRows
private theorem box27686_17_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1297_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1297_left := by decide +kernel

private def box27686_17_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1297_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1297_right : Option (Grid 12) := box27686_17_gram1297_rightRows.map Grid.ofRows
private theorem box27686_17_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1297_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1297_right := by decide +kernel

private def box27686_17_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1297_left.bind (run row27686Orientation.signs 32 0xa094908484a0a4908490a980984090a880a4a0848073984387a1403187a084a08493819380739143435198a0a940984087a35471403184a7a37584939173a073807375a1a471a37153714371873175317031))).map Grid.toRows)
private def box27686_17_gram1298_run0 : Option (Grid 12) := box27686_17_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1298_run0_eq : (box27686_17_gram1297_left.bind (run row27686Orientation.signs 32 0xa094908484a0a4908490a980984090a880a4a0848073984387a1403187a084a08493819380739143435198a0a940984087a35471403184a7a37584939173a073807375a1a471a37153714371873175317031)) = box27686_17_gram1298_run0 := by decide +kernel

private def box27686_17_gram1298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1298_run0.bind (run row27686Orientation.signs 9 0xa094908484a0a4908490a980984090a880a4))).map Grid.toRows)
private def box27686_17_gram1298_run32 : Option (Grid 12) := box27686_17_gram1298_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1298_run32_eq : (box27686_17_gram1298_run0.bind (run row27686Orientation.signs 9 0xa094908484a0a4908490a980984090a880a4)) = box27686_17_gram1298_run32 := by decide +kernel

private theorem box27686_17_gram1298_run : box27686_17_gram1297_left.bind (run row27686Orientation.signs 41 0xa094908484a0a4908490a980984090a880a4a0848073984387a1403187a084a08493819380739143435198a0a940984087a35471403184a7a37584939173a073807375a1a471a37153714371873175317031) = box27686_17_gram1298_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa094908484a0a4908490a980984090a880a4a0848073984387a1403187a084a08493819380739143435198a0a940984087a35471403184a7a37584939173a073807375a1a471a37153714371873175317031 box27686_17_gram1298_run0_eq (box27686_17_gram1298_run32_eq)

def box27686_17_gram1298 : Tree 12 := .close 41 0xa094908484a0a4908490a980984090a880a4a0848073984387a1403187a084a08493819380739143435198a0a940984087a35471403184a7a37584939173a073807375a1a471a37153714371873175317031
private theorem box27686_17_gram1298_checked : box27686_17_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1297_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1298_run (by decide +kernel)

private def box27686_17_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1297_right.bind (run row27686Orientation.signs 20 0x819398408493503198a084a0a94098408073403184a787a38493a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_17_gram1299_run0 : Option (Grid 12) := box27686_17_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1299_run0_eq : (box27686_17_gram1297_right.bind (run row27686Orientation.signs 20 0x819398408493503198a084a0a94098408073403184a787a38493a0739143a471a371537143717031)) = box27686_17_gram1299_run0 := by decide +kernel

private theorem box27686_17_gram1299_run : box27686_17_gram1297_right.bind (run row27686Orientation.signs 20 0x819398408493503198a084a0a94098408073403184a787a38493a0739143a471a371537143717031) = box27686_17_gram1299_run0 :=
  box27686_17_gram1299_run0_eq

private def box27686_17_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1299_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1299_left : Option (Grid 12) := box27686_17_gram1299_leftRows.map Grid.ofRows
private theorem box27686_17_gram1299_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1299_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1299_left := by decide +kernel

private def box27686_17_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1299_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1299_right : Option (Grid 12) := box27686_17_gram1299_rightRows.map Grid.ofRows
private theorem box27686_17_gram1299_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1299_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1299_right := by decide +kernel

private def box27686_17_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1299_left.bind (run row27686Orientation.signs 11 0x917397a191a0a980a08491749783807387a1a471a051))).map Grid.toRows)
private def box27686_17_gram1300_run0 : Option (Grid 12) := box27686_17_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1300_run0_eq : (box27686_17_gram1299_left.bind (run row27686Orientation.signs 11 0x917397a191a0a980a08491749783807387a1a471a051)) = box27686_17_gram1300_run0 := by decide +kernel

private theorem box27686_17_gram1300_run : box27686_17_gram1299_left.bind (run row27686Orientation.signs 11 0x917397a191a0a980a08491749783807387a1a471a051) = box27686_17_gram1300_run0 :=
  box27686_17_gram1300_run0_eq

def box27686_17_gram1300 : Tree 12 := .close 11 0x917397a191a0a980a08491749783807387a1a471a051
private theorem box27686_17_gram1300_checked : box27686_17_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1299_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1300_run (by decide +kernel)

private def box27686_17_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1299_right.bind (run row27686Orientation.signs 32 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840b3988193917384a091749783807387a18193a2735273917321739843a0518741503184a0327091749783807387a1547153717051874187a375a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram1301_run0 : Option (Grid 12) := box27686_17_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1301_run0_eq : (box27686_17_gram1299_right.bind (run row27686Orientation.signs 32 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840b3988193917384a091749783807387a18193a2735273917321739843a0518741503184a0327091749783807387a1547153717051874187a375a1a471a371a051)) = box27686_17_gram1301_run0 := by decide +kernel

private def box27686_17_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1301_run0.bind (run row27686Orientation.signs 32 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840))).map Grid.toRows)
private def box27686_17_gram1301_run32 : Option (Grid 12) := box27686_17_gram1301_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1301_run32_eq : (box27686_17_gram1301_run0.bind (run row27686Orientation.signs 32 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840)) = box27686_17_gram1301_run32 := by decide +kernel

private def box27686_17_gram1301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1301_run32.bind (run row27686Orientation.signs 9 0xb7949783b453b792b56287a1b481b2819731))).map Grid.toRows)
private def box27686_17_gram1301_run64 : Option (Grid 12) := box27686_17_gram1301_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1301_run64_eq : (box27686_17_gram1301_run32.bind (run row27686Orientation.signs 9 0xb7949783b453b792b56287a1b481b2819731)) = box27686_17_gram1301_run64 := by decide +kernel

private theorem box27686_17_gram1301_run : box27686_17_gram1299_right.bind (run row27686Orientation.signs 73 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840b3988193917384a091749783807387a18193a2735273917321739843a0518741503184a0327091749783807387a1547153717051874187a375a1a471a371a051) = box27686_17_gram1301_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840b3988193917384a091749783807387a18193a2735273917321739843a0518741503184a0327091749783807387a1547153717051874187a375a1a471a371a051 box27686_17_gram1301_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840 box27686_17_gram1301_run32_eq (box27686_17_gram1301_run64_eq))

def box27686_17_gram1301 : Tree 12 := .close 73 0xb7949783b453b792b56287a1b481b2819731873192a0b398b19882a752b6b265b1849174b2a381939783b5739173ba81b781874190318490a9809840b398b1989174b7939783b1838273807387a190319840b3988193917384a091749783807387a18193a2735273917321739843a0518741503184a0327091749783807387a1547153717051874187a375a1a471a371a051
private theorem box27686_17_gram1301_checked : box27686_17_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1299_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1301_run (by decide +kernel)

def box27686_17_gram1299 : Tree 12 := .split 20 0x819398408493503198a084a0a94098408073403184a787a38493a0739143a471a371537143717031 1 10 (126464569001375) box27686_17_gram1300 box27686_17_gram1301
private theorem box27686_17_gram1299_checked : box27686_17_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1297_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1299_run box27686_17_gram1299_left_eq box27686_17_gram1299_right_eq box27686_17_gram1300_checked box27686_17_gram1301_checked

def box27686_17_gram1297 : Tree 12 := .split 2 0x92403271 1 7 (-80379861973071) box27686_17_gram1298 box27686_17_gram1299
private theorem box27686_17_gram1297_checked : box27686_17_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1289_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1297_run box27686_17_gram1297_left_eq box27686_17_gram1297_right_eq box27686_17_gram1298_checked box27686_17_gram1299_checked

def box27686_17_gram1289 : Tree 12 := .split 3 0xa051507375a1 3 7 (75957669076354) box27686_17_gram1290 box27686_17_gram1297
theorem box27686_17_gram1289_checked : box27686_17_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1288_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1289_run box27686_17_gram1289_left_eq box27686_17_gram1289_right_eq box27686_17_gram1290_checked box27686_17_gram1297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
