module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram1002_run : box27686_8_gram1001_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1001_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1001_left

private def box27686_8_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1001_left 0 0 1 7 (-35481739716750) false).map Grid.toRows)
private def box27686_8_gram1002_left : Option (Grid 12) := box27686_8_gram1002_leftRows.map Grid.ofRows
private theorem box27686_8_gram1002_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1001_left 0 0 1 7 (-35481739716750) false = box27686_8_gram1002_left := by decide +kernel

private def box27686_8_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1001_left 0 0 1 7 (-35481739716750) true).map Grid.toRows)
private def box27686_8_gram1002_right : Option (Grid 12) := box27686_8_gram1002_rightRows.map Grid.ofRows
private theorem box27686_8_gram1002_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1001_left 0 0 1 7 (-35481739716750) true = box27686_8_gram1002_right := by decide +kernel

private def box27686_8_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1002_left.bind (run row27686Orientation.signs 21 0x87a1874184909840718481748173807387a17081408184718490983084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_8_gram1003_run0 : Option (Grid 12) := box27686_8_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1003_run0_eq : (box27686_8_gram1002_left.bind (run row27686Orientation.signs 21 0x87a1874184909840718481748173807387a17081408184718490983084a78173807387a1a47187317031)) = box27686_8_gram1003_run0 := by decide +kernel

private theorem box27686_8_gram1003_run : box27686_8_gram1002_left.bind (run row27686Orientation.signs 21 0x87a1874184909840718481748173807387a17081408184718490983084a78173807387a1a47187317031) = box27686_8_gram1003_run0 :=
  box27686_8_gram1003_run0_eq

def box27686_8_gram1003 : Tree 12 := .close 21 0x87a1874184909840718481748173807387a17081408184718490983084a78173807387a1a47187317031
private theorem box27686_8_gram1003_checked : box27686_8_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1002_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1003_run (by decide +kernel)

private def box27686_8_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1002_right.bind (run row27686Orientation.signs 6 0x9230914387a1a273a3714371))).map Grid.toRows)
private def box27686_8_gram1004_run0 : Option (Grid 12) := box27686_8_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1004_run0_eq : (box27686_8_gram1002_right.bind (run row27686Orientation.signs 6 0x9230914387a1a273a3714371)) = box27686_8_gram1004_run0 := by decide +kernel

private theorem box27686_8_gram1004_run : box27686_8_gram1002_right.bind (run row27686Orientation.signs 6 0x9230914387a1a273a3714371) = box27686_8_gram1004_run0 :=
  box27686_8_gram1004_run0_eq

private def box27686_8_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1004_run0 0 0 3 7 (121105829024838) false).map Grid.toRows)
private def box27686_8_gram1004_left : Option (Grid 12) := box27686_8_gram1004_leftRows.map Grid.ofRows
private theorem box27686_8_gram1004_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1004_run0 0 0 3 7 (121105829024838) false = box27686_8_gram1004_left := by decide +kernel

private def box27686_8_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1004_run0 0 0 3 7 (121105829024838) true).map Grid.toRows)
private def box27686_8_gram1004_right : Option (Grid 12) := box27686_8_gram1004_rightRows.map Grid.ofRows
private theorem box27686_8_gram1004_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1004_run0 0 0 3 7 (121105829024838) true = box27686_8_gram1004_right := by decide +kernel

private def box27686_8_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1004_left.bind (run row27686Orientation.signs 6 0x217332709830a07380737031))).map Grid.toRows)
private def box27686_8_gram1005_run0 : Option (Grid 12) := box27686_8_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1005_run0_eq : (box27686_8_gram1004_left.bind (run row27686Orientation.signs 6 0x217332709830a07380737031)) = box27686_8_gram1005_run0 := by decide +kernel

private theorem box27686_8_gram1005_run : box27686_8_gram1004_left.bind (run row27686Orientation.signs 6 0x217332709830a07380737031) = box27686_8_gram1005_run0 :=
  box27686_8_gram1005_run0_eq

private def box27686_8_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1005_run0 0 0 1 10 (76512878925347) false).map Grid.toRows)
private def box27686_8_gram1005_left : Option (Grid 12) := box27686_8_gram1005_leftRows.map Grid.ofRows
private theorem box27686_8_gram1005_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1005_run0 0 0 1 10 (76512878925347) false = box27686_8_gram1005_left := by decide +kernel

private def box27686_8_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1005_run0 0 0 1 10 (76512878925347) true).map Grid.toRows)
private def box27686_8_gram1005_right : Option (Grid 12) := box27686_8_gram1005_rightRows.map Grid.ofRows
private theorem box27686_8_gram1005_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1005_run0 0 0 1 10 (76512878925347) true = box27686_8_gram1005_right := by decide +kernel

private def box27686_8_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1005_left.bind (run row27686Orientation.signs 32 0xb1976472b781864063204297b1832173645192a0849043903270b39861a5a6856072a08170814081a9719831903181738073765387a185a184a16320978391838173607287a170819830b0a8b193a983b7839183857384738173807387a175a154a1a081a471a371a271))).map Grid.toRows)
private def box27686_8_gram1006_run0 : Option (Grid 12) := box27686_8_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1006_run0_eq : (box27686_8_gram1005_left.bind (run row27686Orientation.signs 32 0xb1976472b781864063204297b1832173645192a0849043903270b39861a5a6856072a08170814081a9719831903181738073765387a185a184a16320978391838173607287a170819830b0a8b193a983b7839183857384738173807387a175a154a1a081a471a371a271)) = box27686_8_gram1006_run0 := by decide +kernel

private def box27686_8_gram1006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1006_run0.bind (run row27686Orientation.signs 21 0xb1976472b781864063204297b1832173645192a0849043903270b39861a5a6856072a08170814081a971))).map Grid.toRows)
private def box27686_8_gram1006_run32 : Option (Grid 12) := box27686_8_gram1006_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1006_run32_eq : (box27686_8_gram1006_run0.bind (run row27686Orientation.signs 21 0xb1976472b781864063204297b1832173645192a0849043903270b39861a5a6856072a08170814081a971)) = box27686_8_gram1006_run32 := by decide +kernel

private theorem box27686_8_gram1006_run : box27686_8_gram1005_left.bind (run row27686Orientation.signs 53 0xb1976472b781864063204297b1832173645192a0849043903270b39861a5a6856072a08170814081a9719831903181738073765387a185a184a16320978391838173607287a170819830b0a8b193a983b7839183857384738173807387a175a154a1a081a471a371a271) = box27686_8_gram1006_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb1976472b781864063204297b1832173645192a0849043903270b39861a5a6856072a08170814081a9719831903181738073765387a185a184a16320978391838173607287a170819830b0a8b193a983b7839183857384738173807387a175a154a1a081a471a371a271 box27686_8_gram1006_run0_eq (box27686_8_gram1006_run32_eq)

private def box27686_8_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1006_run32 0 0 1 7 (-26693339822330) false).map Grid.toRows)
private def box27686_8_gram1006_left : Option (Grid 12) := box27686_8_gram1006_leftRows.map Grid.ofRows
private theorem box27686_8_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1006_run32 0 0 1 7 (-26693339822330) false = box27686_8_gram1006_left := by decide +kernel

private def box27686_8_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1006_run32 0 0 1 7 (-26693339822330) true).map Grid.toRows)
private def box27686_8_gram1006_right : Option (Grid 12) := box27686_8_gram1006_rightRows.map Grid.ofRows
private theorem box27686_8_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1006_run32 0 0 1 7 (-26693339822330) true = box27686_8_gram1006_right := by decide +kernel

private def box27686_8_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1006_left.bind (run row27686Orientation.signs 32 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8b09882a7b297b1976084a97491748174978391838173a07380736453647287a175a184a154a142a1b7819871a4715471a371637153714371a271974187317031))).map Grid.toRows)
private def box27686_8_gram1007_run0 : Option (Grid 12) := box27686_8_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1007_run0_eq : (box27686_8_gram1006_left.bind (run row27686Orientation.signs 32 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8b09882a7b297b1976084a97491748174978391838173a07380736453647287a175a184a154a142a1b7819871a4715471a371637153714371a271974187317031)) = box27686_8_gram1007_run0 := by decide +kernel

private def box27686_8_gram1007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1007_run0.bind (run row27686Orientation.signs 32 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8))).map Grid.toRows)
private def box27686_8_gram1007_run32 : Option (Grid 12) := box27686_8_gram1007_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1007_run32_eq : (box27686_8_gram1007_run0.bind (run row27686Orientation.signs 32 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8)) = box27686_8_gram1007_run32 := by decide +kernel

private def box27686_8_gram1007_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1007_run32.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_8_gram1007_run64 : Option (Grid 12) := box27686_8_gram1007_run64Rows.map Grid.ofRows
private theorem box27686_8_gram1007_run64_eq : (box27686_8_gram1007_run32.bind (run row27686Orientation.signs 1 0x4098)) = box27686_8_gram1007_run64 := by decide +kernel

private theorem box27686_8_gram1007_run : box27686_8_gram1006_left.bind (run row27686Orientation.signs 65 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8b09882a7b297b1976084a97491748174978391838173a07380736453647287a175a184a154a142a1b7819871a4715471a371637153714371a271974187317031) = box27686_8_gram1007_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8b09882a7b297b1976084a97491748174978391838173a07380736453647287a175a184a154a142a1b7819871a4715471a371637153714371a271974187317031 box27686_8_gram1007_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8 box27686_8_gram1007_run32_eq (box27686_8_gram1007_run64_eq))

def box27686_8_gram1007 : Tree 12 := .close 65 0x409880b784a7b097a48797b6768570848073b79276929672b07287a1b781b28170814081857184719271827197418741854192a021a08490a980b1809840762096b8b09882a7b297b1976084a97491748174978391838173a07380736453647287a175a184a154a142a1b7819871a4715471a371637153714371a271974187317031
private theorem box27686_8_gram1007_checked : box27686_8_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1006_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1007_run (by decide +kernel)

private def box27686_8_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1006_right.bind (run row27686Orientation.signs 32 0x406364536472637260726371768086b960a996b8429761a5a68596726072857192a08640a983a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_8_gram1008_run0 : Option (Grid 12) := box27686_8_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1008_run0_eq : (box27686_8_gram1006_right.bind (run row27686Orientation.signs 32 0x406364536472637260726371768086b960a996b8429761a5a68596726072857192a08640a983a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031)) = box27686_8_gram1008_run0 := by decide +kernel

private def box27686_8_gram1008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1008_run0.bind (run row27686Orientation.signs 6 0x406364536472637260726371))).map Grid.toRows)
private def box27686_8_gram1008_run32 : Option (Grid 12) := box27686_8_gram1008_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1008_run32_eq : (box27686_8_gram1008_run0.bind (run row27686Orientation.signs 6 0x406364536472637260726371)) = box27686_8_gram1008_run32 := by decide +kernel

private theorem box27686_8_gram1008_run : box27686_8_gram1006_right.bind (run row27686Orientation.signs 38 0x406364536472637260726371768086b960a996b8429761a5a68596726072857192a08640a983a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031) = box27686_8_gram1008_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x406364536472637260726371768086b960a996b8429761a5a68596726072857192a08640a983a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031 box27686_8_gram1008_run0_eq (box27686_8_gram1008_run32_eq)

def box27686_8_gram1008 : Tree 12 := .close 38 0x406364536472637260726371768086b960a996b8429761a5a68596726072857192a08640a983a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031
private theorem box27686_8_gram1008_checked : box27686_8_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1006_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1008_run (by decide +kernel)

def box27686_8_gram1006 : Tree 12 := .split 53 0xb1976472b781864063204297b1832173645192a0849043903270b39861a5a6856072a08170814081a9719831903181738073765387a185a184a16320978391838173607287a170819830b0a8b193a983b7839183857384738173807387a175a154a1a081a471a371a271 1 7 (-26693339822330) box27686_8_gram1007 box27686_8_gram1008
private theorem box27686_8_gram1006_checked : box27686_8_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1005_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1006_run box27686_8_gram1006_left_eq box27686_8_gram1006_right_eq box27686_8_gram1007_checked box27686_8_gram1008_checked

private def box27686_8_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1005_right.bind (run row27686Orientation.signs 17 0xa081405184908173807387a150a1a0815471847381738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_8_gram1009_run0 : Option (Grid 12) := box27686_8_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1009_run0_eq : (box27686_8_gram1005_right.bind (run row27686Orientation.signs 17 0xa081405184908173807387a150a1a0815471847381738073507387a175a154a1a471)) = box27686_8_gram1009_run0 := by decide +kernel

private theorem box27686_8_gram1009_run : box27686_8_gram1005_right.bind (run row27686Orientation.signs 17 0xa081405184908173807387a150a1a0815471847381738073507387a175a154a1a471) = box27686_8_gram1009_run0 :=
  box27686_8_gram1009_run0_eq

private def box27686_8_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1009_run0 0 0 1 7 (-26693339822330) false).map Grid.toRows)
private def box27686_8_gram1009_left : Option (Grid 12) := box27686_8_gram1009_leftRows.map Grid.ofRows
private theorem box27686_8_gram1009_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1009_run0 0 0 1 7 (-26693339822330) false = box27686_8_gram1009_left := by decide +kernel

private def box27686_8_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1009_run0 0 0 1 7 (-26693339822330) true).map Grid.toRows)
private def box27686_8_gram1009_right : Option (Grid 12) := box27686_8_gram1009_rightRows.map Grid.ofRows
private theorem box27686_8_gram1009_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1009_run0 0 0 1 7 (-26693339822330) true = box27686_8_gram1009_right := by decide +kernel

private def box27686_8_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1009_left.bind (run row27686Orientation.signs 32 0x86b996b89672974192a0a9809840864086b9608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a97491838173a0738073607287a175a184a154a1a471a3716371a27187317031))).map Grid.toRows)
private def box27686_8_gram1010_run0 : Option (Grid 12) := box27686_8_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1010_run0_eq : (box27686_8_gram1009_left.bind (run row27686Orientation.signs 32 0x86b996b89672974192a0a9809840864086b9608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a97491838173a0738073607287a175a184a154a1a471a3716371a27187317031)) = box27686_8_gram1010_run0 := by decide +kernel

private def box27686_8_gram1010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1010_run0.bind (run row27686Orientation.signs 25 0x86b996b89672974192a0a9809840864086b9608491749783918381738073645398439672647287a142a1a081408184715471))).map Grid.toRows)
private def box27686_8_gram1010_run32 : Option (Grid 12) := box27686_8_gram1010_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1010_run32_eq : (box27686_8_gram1010_run0.bind (run row27686Orientation.signs 25 0x86b996b89672974192a0a9809840864086b9608491749783918381738073645398439672647287a142a1a081408184715471)) = box27686_8_gram1010_run32 := by decide +kernel

private theorem box27686_8_gram1010_run : box27686_8_gram1009_left.bind (run row27686Orientation.signs 57 0x86b996b89672974192a0a9809840864086b9608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a97491838173a0738073607287a175a184a154a1a471a3716371a27187317031) = box27686_8_gram1010_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x86b996b89672974192a0a9809840864086b9608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a97491838173a0738073607287a175a184a154a1a471a3716371a27187317031 box27686_8_gram1010_run0_eq (box27686_8_gram1010_run32_eq)

def box27686_8_gram1010 : Tree 12 := .close 57 0x86b996b89672974192a0a9809840864086b9608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a97491838173a0738073607287a175a184a154a1a471a3716371a27187317031
private theorem box27686_8_gram1010_checked : box27686_8_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1009_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1010_run (by decide +kernel)

private def box27686_8_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1009_right.bind (run row27686Orientation.signs 32 0x6453914364726072a271954192a0439021a7978342737653a2714051983163208173217350a1a9715471537132709830a983a07380739143a072607287a175a184a1a471a37163714371765197317031))).map Grid.toRows)
private def box27686_8_gram1011_run0 : Option (Grid 12) := box27686_8_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1011_run0_eq : (box27686_8_gram1009_right.bind (run row27686Orientation.signs 32 0x6453914364726072a271954192a0439021a7978342737653a2714051983163208173217350a1a9715471537132709830a983a07380739143a072607287a175a184a1a471a37163714371765197317031)) = box27686_8_gram1011_run0 := by decide +kernel

private def box27686_8_gram1011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1011_run0.bind (run row27686Orientation.signs 8 0x6453914364726072a271954192a04390))).map Grid.toRows)
private def box27686_8_gram1011_run32 : Option (Grid 12) := box27686_8_gram1011_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1011_run32_eq : (box27686_8_gram1011_run0.bind (run row27686Orientation.signs 8 0x6453914364726072a271954192a04390)) = box27686_8_gram1011_run32 := by decide +kernel

private theorem box27686_8_gram1011_run : box27686_8_gram1009_right.bind (run row27686Orientation.signs 40 0x6453914364726072a271954192a0439021a7978342737653a2714051983163208173217350a1a9715471537132709830a983a07380739143a072607287a175a184a1a471a37163714371765197317031) = box27686_8_gram1011_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x6453914364726072a271954192a0439021a7978342737653a2714051983163208173217350a1a9715471537132709830a983a07380739143a072607287a175a184a1a471a37163714371765197317031 box27686_8_gram1011_run0_eq (box27686_8_gram1011_run32_eq)

private def box27686_8_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1011_run32 0 0 3 7 (115081220760919) false).map Grid.toRows)
private def box27686_8_gram1011_left : Option (Grid 12) := box27686_8_gram1011_leftRows.map Grid.ofRows
private theorem box27686_8_gram1011_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1011_run32 0 0 3 7 (115081220760919) false = box27686_8_gram1011_left := by decide +kernel

private def box27686_8_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1011_run32 0 0 3 7 (115081220760919) true).map Grid.toRows)
private def box27686_8_gram1011_right : Option (Grid 12) := box27686_8_gram1011_rightRows.map Grid.ofRows
private theorem box27686_8_gram1011_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1011_run32 0 0 3 7 (115081220760919) true = box27686_8_gram1011_right := by decide +kernel

private def box27686_8_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1011_left.bind (run row27686Orientation.signs 32 0x70637653604364929672647263726072763263717680637086b996b842a74273807376929672607287a1983192a03270864096b832a7978391838173a0738073975376536453a0726072a3715371703186406320))).map Grid.toRows)
private def box27686_8_gram1012_run0 : Option (Grid 12) := box27686_8_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1012_run0_eq : (box27686_8_gram1011_left.bind (run row27686Orientation.signs 32 0x70637653604364929672647263726072763263717680637086b996b842a74273807376929672607287a1983192a03270864096b832a7978391838173a0738073975376536453a0726072a3715371703186406320)) = box27686_8_gram1012_run0 := by decide +kernel

private def box27686_8_gram1012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1012_run0.bind (run row27686Orientation.signs 10 0x7063765360436492967264726372607276326371))).map Grid.toRows)
private def box27686_8_gram1012_run32 : Option (Grid 12) := box27686_8_gram1012_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1012_run32_eq : (box27686_8_gram1012_run0.bind (run row27686Orientation.signs 10 0x7063765360436492967264726372607276326371)) = box27686_8_gram1012_run32 := by decide +kernel

private theorem box27686_8_gram1012_run : box27686_8_gram1011_left.bind (run row27686Orientation.signs 42 0x70637653604364929672647263726072763263717680637086b996b842a74273807376929672607287a1983192a03270864096b832a7978391838173a0738073975376536453a0726072a3715371703186406320) = box27686_8_gram1012_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x70637653604364929672647263726072763263717680637086b996b842a74273807376929672607287a1983192a03270864096b832a7978391838173a0738073975376536453a0726072a3715371703186406320 box27686_8_gram1012_run0_eq (box27686_8_gram1012_run32_eq)

def box27686_8_gram1012 : Tree 12 := .close 42 0x70637653604364929672647263726072763263717680637086b996b842a74273807376929672607287a1983192a03270864096b832a7978391838173a0738073975376536453a0726072a3715371703186406320
private theorem box27686_8_gram1012_checked : box27686_8_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1011_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1012_run (by decide +kernel)

private def box27686_8_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1011_right.bind (run row27686Orientation.signs 28 0x86b996b898b6867585737692967287a185719831973192a086b996b8a98391838173a07390439672a072a971a37153714371973170318640))).map Grid.toRows)
private def box27686_8_gram1013_run0 : Option (Grid 12) := box27686_8_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1013_run0_eq : (box27686_8_gram1011_right.bind (run row27686Orientation.signs 28 0x86b996b898b6867585737692967287a185719831973192a086b996b8a98391838173a07390439672a072a971a37153714371973170318640)) = box27686_8_gram1013_run0 := by decide +kernel

private theorem box27686_8_gram1013_run : box27686_8_gram1011_right.bind (run row27686Orientation.signs 28 0x86b996b898b6867585737692967287a185719831973192a086b996b8a98391838173a07390439672a072a971a37153714371973170318640) = box27686_8_gram1013_run0 :=
  box27686_8_gram1013_run0_eq

def box27686_8_gram1013 : Tree 12 := .close 28 0x86b996b898b6867585737692967287a185719831973192a086b996b8a98391838173a07390439672a072a971a37153714371973170318640
private theorem box27686_8_gram1013_checked : box27686_8_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1011_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1013_run (by decide +kernel)

def box27686_8_gram1011 : Tree 12 := .split 40 0x6453914364726072a271954192a0439021a7978342737653a2714051983163208173217350a1a9715471537132709830a983a07380739143a072607287a175a184a1a471a37163714371765197317031 3 7 (115081220760919) box27686_8_gram1012 box27686_8_gram1013
private theorem box27686_8_gram1011_checked : box27686_8_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1009_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1011_run box27686_8_gram1011_left_eq box27686_8_gram1011_right_eq box27686_8_gram1012_checked box27686_8_gram1013_checked

def box27686_8_gram1009 : Tree 12 := .split 17 0xa081405184908173807387a150a1a0815471847381738073507387a175a154a1a471 1 7 (-26693339822330) box27686_8_gram1010 box27686_8_gram1011
private theorem box27686_8_gram1009_checked : box27686_8_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1005_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1009_run box27686_8_gram1009_left_eq box27686_8_gram1009_right_eq box27686_8_gram1010_checked box27686_8_gram1011_checked

def box27686_8_gram1005 : Tree 12 := .split 6 0x217332709830a07380737031 1 10 (76512878925347) box27686_8_gram1006 box27686_8_gram1009
private theorem box27686_8_gram1005_checked : box27686_8_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1004_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1005_run box27686_8_gram1005_left_eq box27686_8_gram1005_right_eq box27686_8_gram1006_checked box27686_8_gram1009_checked

private def box27686_8_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1004_right.bind (run row27686Orientation.signs 32 0xb781b197b781b183847392a0218032706320b3988173807387a1a0817081a971a27182719831973190312180b0a882a7b197a983b783918382738173a07380739871a3716371973187317031))).map Grid.toRows)
private def box27686_8_gram1014_run0 : Option (Grid 12) := box27686_8_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1014_run0_eq : (box27686_8_gram1004_right.bind (run row27686Orientation.signs 32 0xb781b197b781b183847392a0218032706320b3988173807387a1a0817081a971a27182719831973190312180b0a882a7b197a983b783918382738173a07380739871a3716371973187317031)) = box27686_8_gram1014_run0 := by decide +kernel

private def box27686_8_gram1014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1014_run0.bind (run row27686Orientation.signs 6 0xb781b197b781b183847392a0))).map Grid.toRows)
private def box27686_8_gram1014_run32 : Option (Grid 12) := box27686_8_gram1014_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1014_run32_eq : (box27686_8_gram1014_run0.bind (run row27686Orientation.signs 6 0xb781b197b781b183847392a0)) = box27686_8_gram1014_run32 := by decide +kernel

private theorem box27686_8_gram1014_run : box27686_8_gram1004_right.bind (run row27686Orientation.signs 38 0xb781b197b781b183847392a0218032706320b3988173807387a1a0817081a971a27182719831973190312180b0a882a7b197a983b783918382738173a07380739871a3716371973187317031) = box27686_8_gram1014_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb781b197b781b183847392a0218032706320b3988173807387a1a0817081a971a27182719831973190312180b0a882a7b197a983b783918382738173a07380739871a3716371973187317031 box27686_8_gram1014_run0_eq (box27686_8_gram1014_run32_eq)

private def box27686_8_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1014_run32 0 0 1 10 (76512878925347) false).map Grid.toRows)
private def box27686_8_gram1014_left : Option (Grid 12) := box27686_8_gram1014_leftRows.map Grid.ofRows
private theorem box27686_8_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1014_run32 0 0 1 10 (76512878925347) false = box27686_8_gram1014_left := by decide +kernel

private def box27686_8_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1014_run32 0 0 1 10 (76512878925347) true).map Grid.toRows)
private def box27686_8_gram1014_right : Option (Grid 12) := box27686_8_gram1014_rightRows.map Grid.ofRows
private theorem box27686_8_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1014_run32 0 0 1 10 (76512878925347) true = box27686_8_gram1014_right := by decide +kernel

private def box27686_8_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1014_left.bind (run row27686Orientation.signs 14 0x90b8b072b781b281827198312180b297b197978391838173807387a1))).map Grid.toRows)
private def box27686_8_gram1015_run0 : Option (Grid 12) := box27686_8_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1015_run0_eq : (box27686_8_gram1014_left.bind (run row27686Orientation.signs 14 0x90b8b072b781b281827198312180b297b197978391838173807387a1)) = box27686_8_gram1015_run0 := by decide +kernel

private theorem box27686_8_gram1015_run : box27686_8_gram1014_left.bind (run row27686Orientation.signs 14 0x90b8b072b781b281827198312180b297b197978391838173807387a1) = box27686_8_gram1015_run0 :=
  box27686_8_gram1015_run0_eq

def box27686_8_gram1015 : Tree 12 := .close 14 0x90b8b072b781b281827198312180b297b197978391838173807387a1
private theorem box27686_8_gram1015_checked : box27686_8_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1014_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1015_run (by decide +kernel)

private def box27686_8_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1014_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b68673b792769296726372b0726072b7816371b27192a0a9803270864086b976b9b1976453b79276929672607284a1b781a08170814081a9715371a271765198319731903192a08490a980213043a732a7b297b197978391838173807387a175a184a154a1a081a471a371a271))).map Grid.toRows)
private def box27686_8_gram1016_run0 : Option (Grid 12) := box27686_8_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1016_run0_eq : (box27686_8_gram1014_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b68673b792769296726372b0726072b7816371b27192a0a9803270864086b976b9b1976453b79276929672607284a1b781a08170814081a9715371a271765198319731903192a08490a980213043a732a7b297b197978391838173807387a175a184a154a1a081a471a371a271)) = box27686_8_gram1016_run0 := by decide +kernel

private def box27686_8_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1016_run0.bind (run row27686Orientation.signs 27 0x60b8b098609896b798b68673b792769296726372b0726072b7816371b27192a0a9803270864086b976b9b1976453b792769296726072))).map Grid.toRows)
private def box27686_8_gram1016_run32 : Option (Grid 12) := box27686_8_gram1016_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1016_run32_eq : (box27686_8_gram1016_run0.bind (run row27686Orientation.signs 27 0x60b8b098609896b798b68673b792769296726372b0726072b7816371b27192a0a9803270864086b976b9b1976453b792769296726072)) = box27686_8_gram1016_run32 := by decide +kernel

private theorem box27686_8_gram1016_run : box27686_8_gram1014_right.bind (run row27686Orientation.signs 59 0x60b8b098609896b798b68673b792769296726372b0726072b7816371b27192a0a9803270864086b976b9b1976453b79276929672607284a1b781a08170814081a9715371a271765198319731903192a08490a980213043a732a7b297b197978391838173807387a175a184a154a1a081a471a371a271) = box27686_8_gram1016_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x60b8b098609896b798b68673b792769296726372b0726072b7816371b27192a0a9803270864086b976b9b1976453b79276929672607284a1b781a08170814081a9715371a271765198319731903192a08490a980213043a732a7b297b197978391838173807387a175a184a154a1a081a471a371a271 box27686_8_gram1016_run0_eq (box27686_8_gram1016_run32_eq)

def box27686_8_gram1016 : Tree 12 := .close 59 0x60b8b098609896b798b68673b792769296726372b0726072b7816371b27192a0a9803270864086b976b9b1976453b79276929672607284a1b781a08170814081a9715371a271765198319731903192a08490a980213043a732a7b297b197978391838173807387a175a184a154a1a081a471a371a271
private theorem box27686_8_gram1016_checked : box27686_8_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1014_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1016_run (by decide +kernel)

def box27686_8_gram1014 : Tree 12 := .split 38 0xb781b197b781b183847392a0218032706320b3988173807387a1a0817081a971a27182719831973190312180b0a882a7b197a983b783918382738173a07380739871a3716371973187317031 1 10 (76512878925347) box27686_8_gram1015 box27686_8_gram1016
private theorem box27686_8_gram1014_checked : box27686_8_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1004_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1014_run box27686_8_gram1014_left_eq box27686_8_gram1014_right_eq box27686_8_gram1015_checked box27686_8_gram1016_checked

def box27686_8_gram1004 : Tree 12 := .split 6 0x9230914387a1a273a3714371 3 7 (121105829024838) box27686_8_gram1005 box27686_8_gram1014
private theorem box27686_8_gram1004_checked : box27686_8_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1002_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1004_run box27686_8_gram1004_left_eq box27686_8_gram1004_right_eq box27686_8_gram1005_checked box27686_8_gram1014_checked

def box27686_8_gram1002 : Tree 12 := .split 0 0x0 1 7 (-35481739716750) box27686_8_gram1003 box27686_8_gram1004
theorem box27686_8_gram1002_checked : box27686_8_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1001_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1002_run box27686_8_gram1002_left_eq box27686_8_gram1002_right_eq box27686_8_gram1003_checked box27686_8_gram1004_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
