module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1162_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_15_gram1163_run0 : Option (Grid 12) := box27686_15_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1163_run0_eq : (box27686_15_gram1162_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_15_gram1163_run0 := by decide +kernel

private theorem box27686_15_gram1163_run : box27686_15_gram1162_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_15_gram1163_run0 :=
  box27686_15_gram1163_run0_eq

private def box27686_15_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1163_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram1163_left : Option (Grid 12) := box27686_15_gram1163_leftRows.map Grid.ofRows
private theorem box27686_15_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1163_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1163_left := by decide +kernel

private def box27686_15_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1163_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram1163_right : Option (Grid 12) := box27686_15_gram1163_rightRows.map Grid.ofRows
private theorem box27686_15_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1163_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1163_right := by decide +kernel

private theorem box27686_15_gram1164_run : box27686_15_gram1163_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1163_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1163_left

private def box27686_15_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1163_left 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1164_left : Option (Grid 12) := box27686_15_gram1164_leftRows.map Grid.ofRows
private theorem box27686_15_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1163_left 0 0 1 7 (-79518198899638) false = box27686_15_gram1164_left := by decide +kernel

private def box27686_15_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1163_left 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1164_right : Option (Grid 12) := box27686_15_gram1164_rightRows.map Grid.ofRows
private theorem box27686_15_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1163_left 0 0 1 7 (-79518198899638) true = box27686_15_gram1164_right := by decide +kernel

private def box27686_15_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1164_left.bind (run row27686Orientation.signs 32 0x41a881a585a4a174819385739173857198a084a0a4908490a98090a880a4a084917497839873807387a184a0a940a0848793849381939873807398a084a0a94098409740914087a38493a07380735471a3415431403184a787a39143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1165_run0 : Option (Grid 12) := box27686_15_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1165_run0_eq : (box27686_15_gram1164_left.bind (run row27686Orientation.signs 32 0x41a881a585a4a174819385739173857198a084a0a4908490a98090a880a4a084917497839873807387a184a0a940a0848793849381939873807398a084a0a94098409740914087a38493a07380735471a3415431403184a787a39143a471a37143717031)) = box27686_15_gram1165_run0 := by decide +kernel

private def box27686_15_gram1165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1165_run0.bind (run row27686Orientation.signs 18 0x41a881a585a4a174819385739173857198a084a0a4908490a98090a880a4a08491749783))).map Grid.toRows)
private def box27686_15_gram1165_run32 : Option (Grid 12) := box27686_15_gram1165_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1165_run32_eq : (box27686_15_gram1165_run0.bind (run row27686Orientation.signs 18 0x41a881a585a4a174819385739173857198a084a0a4908490a98090a880a4a08491749783)) = box27686_15_gram1165_run32 := by decide +kernel

private theorem box27686_15_gram1165_run : box27686_15_gram1164_left.bind (run row27686Orientation.signs 50 0x41a881a585a4a174819385739173857198a084a0a4908490a98090a880a4a084917497839873807387a184a0a940a0848793849381939873807398a084a0a94098409740914087a38493a07380735471a3415431403184a787a39143a471a37143717031) = box27686_15_gram1165_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x41a881a585a4a174819385739173857198a084a0a4908490a98090a880a4a084917497839873807387a184a0a940a0848793849381939873807398a084a0a94098409740914087a38493a07380735471a3415431403184a787a39143a471a37143717031 box27686_15_gram1165_run0_eq (box27686_15_gram1165_run32_eq)

def box27686_15_gram1165 : Tree 12 := .close 50 0x41a881a585a4a174819385739173857198a084a0a4908490a98090a880a4a084917497839873807387a184a0a940a0848793849381939873807398a084a0a94098409740914087a38493a07380735471a3415431403184a787a39143a471a37143717031
private theorem box27686_15_gram1165_checked : box27686_15_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1164_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1165_run (by decide +kernel)

private def box27686_15_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1164_right.bind (run row27686Orientation.signs 32 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a79174819397839173807387a1874184a7917481939783987387a1874181939840849398a084a0a9409740914098105273807353714031327084a787a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1166_run0 : Option (Grid 12) := box27686_15_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1166_run0_eq : (box27686_15_gram1164_right.bind (run row27686Orientation.signs 32 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a79174819397839173807387a1874184a7917481939783987387a1874181939840849398a084a0a9409740914098105273807353714031327084a787a3a073914375a1a471a37143717031)) = box27686_15_gram1166_run0 := by decide +kernel

private def box27686_15_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1166_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a791748193978391738073))).map Grid.toRows)
private def box27686_15_gram1166_run32 : Option (Grid 12) := box27686_15_gram1166_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1166_run32_eq : (box27686_15_gram1166_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a791748193978391738073)) = box27686_15_gram1166_run32 := by decide +kernel

private def box27686_15_gram1166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1166_run32.bind (run row27686Orientation.signs 30 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b78184718741973190318490))).map Grid.toRows)
private def box27686_15_gram1166_run64 : Option (Grid 12) := box27686_15_gram1166_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1166_run64_eq : (box27686_15_gram1166_run32.bind (run row27686Orientation.signs 30 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b78184718741973190318490)) = box27686_15_gram1166_run64 := by decide +kernel

private theorem box27686_15_gram1166_run : box27686_15_gram1164_right.bind (run row27686Orientation.signs 94 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a79174819397839173807387a1874184a7917481939783987387a1874181939840849398a084a0a9409740914098105273807353714031327084a787a3a073914375a1a471a37143717031) = box27686_15_gram1166_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a79174819397839173807387a1874184a7917481939783987387a1874181939840849398a084a0a9409740914098105273807353714031327084a787a3a073914375a1a471a37143717031 box27686_15_gram1166_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a791748193978391738073 box27686_15_gram1166_run32_eq (box27686_15_gram1166_run64_eq))

def box27686_15_gram1166 : Tree 12 := .close 94 0xb753b562b732b781b28121803270b398b19882a752b6b2657094b1849174819397839873b573b27382739173807387a1b781847187419731903184909840b398b19884a7b1849174b793b193819397839173807387a190319840b39884a79174819397839173807387a187419031984084a79174819397839173807387a1874184a7917481939783987387a1874181939840849398a084a0a9409740914098105273807353714031327084a787a3a073914375a1a471a37143717031
private theorem box27686_15_gram1166_checked : box27686_15_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1164_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1166_run (by decide +kernel)

def box27686_15_gram1164 : Tree 12 := .split 0 0x0 1 7 (-79518198899638) box27686_15_gram1165 box27686_15_gram1166
private theorem box27686_15_gram1164_checked : box27686_15_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1163_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1164_run box27686_15_gram1164_left_eq box27686_15_gram1164_right_eq box27686_15_gram1165_checked box27686_15_gram1166_checked

private theorem box27686_15_gram1167_run : box27686_15_gram1163_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1163_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1163_right

private def box27686_15_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1163_right 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1167_left : Option (Grid 12) := box27686_15_gram1167_leftRows.map Grid.ofRows
private theorem box27686_15_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1163_right 0 0 1 7 (-79518198899638) false = box27686_15_gram1167_left := by decide +kernel

private def box27686_15_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1163_right 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1167_right : Option (Grid 12) := box27686_15_gram1167_rightRows.map Grid.ofRows
private theorem box27686_15_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1163_right 0 0 1 7 (-79518198899638) true = box27686_15_gram1167_right := by decide +kernel

private def box27686_15_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1167_left.bind (run row27686Orientation.signs 32 0xa980a94090a880a4a084807387a187a084a0a490a940a08484938193a98380739143435198a084a0a940984087a38493a07380735471403184a7a375917375a1a471a37153714371873175317031))).map Grid.toRows)
private def box27686_15_gram1168_run0 : Option (Grid 12) := box27686_15_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1168_run0_eq : (box27686_15_gram1167_left.bind (run row27686Orientation.signs 32 0xa980a94090a880a4a084807387a187a084a0a490a940a08484938193a98380739143435198a084a0a940984087a38493a07380735471403184a7a375917375a1a471a37153714371873175317031)) = box27686_15_gram1168_run0 := by decide +kernel

private def box27686_15_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1168_run0.bind (run row27686Orientation.signs 7 0xa980a94090a880a4a084807387a1))).map Grid.toRows)
private def box27686_15_gram1168_run32 : Option (Grid 12) := box27686_15_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1168_run32_eq : (box27686_15_gram1168_run0.bind (run row27686Orientation.signs 7 0xa980a94090a880a4a084807387a1)) = box27686_15_gram1168_run32 := by decide +kernel

private theorem box27686_15_gram1168_run : box27686_15_gram1167_left.bind (run row27686Orientation.signs 39 0xa980a94090a880a4a084807387a187a084a0a490a940a08484938193a98380739143435198a084a0a940984087a38493a07380735471403184a7a375917375a1a471a37153714371873175317031) = box27686_15_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa980a94090a880a4a084807387a187a084a0a490a940a08484938193a98380739143435198a084a0a940984087a38493a07380735471403184a7a375917375a1a471a37153714371873175317031 box27686_15_gram1168_run0_eq (box27686_15_gram1168_run32_eq)

def box27686_15_gram1168 : Tree 12 := .close 39 0xa980a94090a880a4a084807387a187a084a0a490a940a08484938193a98380739143435198a084a0a940984087a38493a07380735471403184a7a375917375a1a471a37153714371873175317031
private theorem box27686_15_gram1168_checked : box27686_15_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1167_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1168_run (by decide +kernel)

private def box27686_15_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1167_right.bind (run row27686Orientation.signs 16 0x87418493819398a084a0a9408073403184a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1169_run0 : Option (Grid 12) := box27686_15_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1169_run0_eq : (box27686_15_gram1167_right.bind (run row27686Orientation.signs 16 0x87418493819398a084a0a9408073403184a787a3a0739143a471a37143717031)) = box27686_15_gram1169_run0 := by decide +kernel

private theorem box27686_15_gram1169_run : box27686_15_gram1167_right.bind (run row27686Orientation.signs 16 0x87418493819398a084a0a9408073403184a787a3a0739143a471a37143717031) = box27686_15_gram1169_run0 :=
  box27686_15_gram1169_run0_eq

private def box27686_15_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1169_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1169_left : Option (Grid 12) := box27686_15_gram1169_leftRows.map Grid.ofRows
private theorem box27686_15_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1169_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1169_left := by decide +kernel

private def box27686_15_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1169_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1169_right : Option (Grid 12) := box27686_15_gram1169_rightRows.map Grid.ofRows
private theorem box27686_15_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1169_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1169_right := by decide +kernel

private def box27686_15_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1169_left.bind (run row27686Orientation.signs 8 0xa980a910a08491749783807387a1a471))).map Grid.toRows)
private def box27686_15_gram1170_run0 : Option (Grid 12) := box27686_15_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1170_run0_eq : (box27686_15_gram1169_left.bind (run row27686Orientation.signs 8 0xa980a910a08491749783807387a1a471)) = box27686_15_gram1170_run0 := by decide +kernel

private theorem box27686_15_gram1170_run : box27686_15_gram1169_left.bind (run row27686Orientation.signs 8 0xa980a910a08491749783807387a1a471) = box27686_15_gram1170_run0 :=
  box27686_15_gram1170_run0_eq

def box27686_15_gram1170 : Tree 12 := .close 8 0xa980a910a08491749783807387a1a471
private theorem box27686_15_gram1170_checked : box27686_15_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1169_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1170_run (by decide +kernel)

private def box27686_15_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1169_right.bind (run row27686Orientation.signs 32 0x41a884a781a7a497719487938193978398739173874197318490a980981091749783807387a1a051874190318193917350735371984084a79174978387a175a1a471))).map Grid.toRows)
private def box27686_15_gram1171_run0 : Option (Grid 12) := box27686_15_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1171_run0_eq : (box27686_15_gram1169_right.bind (run row27686Orientation.signs 32 0x41a884a781a7a497719487938193978398739173874197318490a980981091749783807387a1a051874190318193917350735371984084a79174978387a175a1a471)) = box27686_15_gram1171_run0 := by decide +kernel

private def box27686_15_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1171_run0.bind (run row27686Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box27686_15_gram1171_run32 : Option (Grid 12) := box27686_15_gram1171_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1171_run32_eq : (box27686_15_gram1171_run0.bind (run row27686Orientation.signs 1 0x41a8)) = box27686_15_gram1171_run32 := by decide +kernel

private theorem box27686_15_gram1171_run : box27686_15_gram1169_right.bind (run row27686Orientation.signs 33 0x41a884a781a7a497719487938193978398739173874197318490a980981091749783807387a1a051874190318193917350735371984084a79174978387a175a1a471) = box27686_15_gram1171_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x41a884a781a7a497719487938193978398739173874197318490a980981091749783807387a1a051874190318193917350735371984084a79174978387a175a1a471 box27686_15_gram1171_run0_eq (box27686_15_gram1171_run32_eq)

def box27686_15_gram1171 : Tree 12 := .close 33 0x41a884a781a7a497719487938193978398739173874197318490a980981091749783807387a1a051874190318193917350735371984084a79174978387a175a1a471
private theorem box27686_15_gram1171_checked : box27686_15_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1169_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1171_run (by decide +kernel)

def box27686_15_gram1169 : Tree 12 := .split 16 0x87418493819398a084a0a9408073403184a787a3a0739143a471a37143717031 1 10 (125781897624851) box27686_15_gram1170 box27686_15_gram1171
private theorem box27686_15_gram1169_checked : box27686_15_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1167_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1169_run box27686_15_gram1169_left_eq box27686_15_gram1169_right_eq box27686_15_gram1170_checked box27686_15_gram1171_checked

def box27686_15_gram1167 : Tree 12 := .split 0 0x0 1 7 (-79518198899638) box27686_15_gram1168 box27686_15_gram1169
private theorem box27686_15_gram1167_checked : box27686_15_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1163_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1167_run box27686_15_gram1167_left_eq box27686_15_gram1167_right_eq box27686_15_gram1168_checked box27686_15_gram1169_checked

def box27686_15_gram1163 : Tree 12 := .split 3 0xa051507375a1 3 7 (75275052380290) box27686_15_gram1164 box27686_15_gram1167
theorem box27686_15_gram1163_checked : box27686_15_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1162_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1163_run box27686_15_gram1163_left_eq box27686_15_gram1163_right_eq box27686_15_gram1164_checked box27686_15_gram1167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
