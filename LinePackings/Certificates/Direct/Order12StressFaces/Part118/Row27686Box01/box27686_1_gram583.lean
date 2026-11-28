module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram575_right.bind (run row27686Orientation.signs 9 0x217332102173213032102173213032102173))).map Grid.toRows)
private def box27686_1_gram583_run0 : Option (Grid 12) := box27686_1_gram583_run0Rows.map Grid.ofRows
private theorem box27686_1_gram583_run0_eq : (box27686_1_gram575_right.bind (run row27686Orientation.signs 9 0x217332102173213032102173213032102173)) = box27686_1_gram583_run0 := by decide +kernel

private theorem box27686_1_gram583_run : box27686_1_gram575_right.bind (run row27686Orientation.signs 9 0x217332102173213032102173213032102173) = box27686_1_gram583_run0 :=
  box27686_1_gram583_run0_eq

private def box27686_1_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram583_run0 0 0 1 7 (-37896595626460) false).map Grid.toRows)
private def box27686_1_gram583_left : Option (Grid 12) := box27686_1_gram583_leftRows.map Grid.ofRows
private theorem box27686_1_gram583_left_eq : splitChild? row27686Orientation.signs box27686_1_gram583_run0 0 0 1 7 (-37896595626460) false = box27686_1_gram583_left := by decide +kernel

private def box27686_1_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram583_run0 0 0 1 7 (-37896595626460) true).map Grid.toRows)
private def box27686_1_gram583_right : Option (Grid 12) := box27686_1_gram583_rightRows.map Grid.ofRows
private theorem box27686_1_gram583_right_eq : splitChild? row27686Orientation.signs box27686_1_gram583_run0 0 0 1 7 (-37896595626460) true = box27686_1_gram583_right := by decide +kernel

private def box27686_1_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram583_left.bind (run row27686Orientation.signs 6 0x213032102173321021303210))).map Grid.toRows)
private def box27686_1_gram584_run0 : Option (Grid 12) := box27686_1_gram584_run0Rows.map Grid.ofRows
private theorem box27686_1_gram584_run0_eq : (box27686_1_gram583_left.bind (run row27686Orientation.signs 6 0x213032102173321021303210)) = box27686_1_gram584_run0 := by decide +kernel

private theorem box27686_1_gram584_run : box27686_1_gram583_left.bind (run row27686Orientation.signs 6 0x213032102173321021303210) = box27686_1_gram584_run0 :=
  box27686_1_gram584_run0_eq

private def box27686_1_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram584_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram584_left : Option (Grid 12) := box27686_1_gram584_leftRows.map Grid.ofRows
private theorem box27686_1_gram584_left_eq : splitChild? row27686Orientation.signs box27686_1_gram584_run0 0 0 1 10 (132902723294452) false = box27686_1_gram584_left := by decide +kernel

private def box27686_1_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram584_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram584_right : Option (Grid 12) := box27686_1_gram584_rightRows.map Grid.ofRows
private theorem box27686_1_gram584_right_eq : splitChild? row27686Orientation.signs box27686_1_gram584_run0 0 0 1 10 (132902723294452) true = box27686_1_gram584_right := by decide +kernel

private def box27686_1_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram584_left.bind (run row27686Orientation.signs 7 0x8471a941437587a175a154a1a471))).map Grid.toRows)
private def box27686_1_gram585_run0 : Option (Grid 12) := box27686_1_gram585_run0Rows.map Grid.ofRows
private theorem box27686_1_gram585_run0_eq : (box27686_1_gram584_left.bind (run row27686Orientation.signs 7 0x8471a941437587a175a154a1a471)) = box27686_1_gram585_run0 := by decide +kernel

private theorem box27686_1_gram585_run : box27686_1_gram584_left.bind (run row27686Orientation.signs 7 0x8471a941437587a175a154a1a471) = box27686_1_gram585_run0 :=
  box27686_1_gram585_run0_eq

private def box27686_1_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram585_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram585_left : Option (Grid 12) := box27686_1_gram585_leftRows.map Grid.ofRows
private theorem box27686_1_gram585_left_eq : splitChild? row27686Orientation.signs box27686_1_gram585_run0 0 0 3 7 (46291544848772) false = box27686_1_gram585_left := by decide +kernel

private def box27686_1_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram585_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram585_right : Option (Grid 12) := box27686_1_gram585_rightRows.map Grid.ofRows
private theorem box27686_1_gram585_right_eq : splitChild? row27686Orientation.signs box27686_1_gram585_run0 0 0 3 7 (46291544848772) true = box27686_1_gram585_right := by decide +kernel

private def box27686_1_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram585_left.bind (run row27686Orientation.signs 32 0x61a5849384324231a62121303210a27382739840213032102173807370322130321061a5a62121303210217391402130321061a58473a2732173a6537653635287a140312130321087a35273217391436372a371537143717031))).map Grid.toRows)
private def box27686_1_gram586_run0 : Option (Grid 12) := box27686_1_gram586_run0Rows.map Grid.ofRows
private theorem box27686_1_gram586_run0_eq : (box27686_1_gram585_left.bind (run row27686Orientation.signs 32 0x61a5849384324231a62121303210a27382739840213032102173807370322130321061a5a62121303210217391402130321061a58473a2732173a6537653635287a140312130321087a35273217391436372a371537143717031)) = box27686_1_gram586_run0 := by decide +kernel

private def box27686_1_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram586_run0.bind (run row27686Orientation.signs 13 0x61a5849384324231a62121303210a27382739840213032102173))).map Grid.toRows)
private def box27686_1_gram586_run32 : Option (Grid 12) := box27686_1_gram586_run32Rows.map Grid.ofRows
private theorem box27686_1_gram586_run32_eq : (box27686_1_gram586_run0.bind (run row27686Orientation.signs 13 0x61a5849384324231a62121303210a27382739840213032102173)) = box27686_1_gram586_run32 := by decide +kernel

private theorem box27686_1_gram586_run : box27686_1_gram585_left.bind (run row27686Orientation.signs 45 0x61a5849384324231a62121303210a27382739840213032102173807370322130321061a5a62121303210217391402130321061a58473a2732173a6537653635287a140312130321087a35273217391436372a371537143717031) = box27686_1_gram586_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5849384324231a62121303210a27382739840213032102173807370322130321061a5a62121303210217391402130321061a58473a2732173a6537653635287a140312130321087a35273217391436372a371537143717031 box27686_1_gram586_run0_eq (box27686_1_gram586_run32_eq)

private def box27686_1_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram586_run32 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram586_left : Option (Grid 12) := box27686_1_gram586_leftRows.map Grid.ofRows
private theorem box27686_1_gram586_left_eq : splitChild? row27686Orientation.signs box27686_1_gram586_run32 0 0 1 7 (-49772361584959) false = box27686_1_gram586_left := by decide +kernel

private def box27686_1_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram586_run32 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram586_right : Option (Grid 12) := box27686_1_gram586_rightRows.map Grid.ofRows
private theorem box27686_1_gram586_right_eq : splitChild? row27686Orientation.signs box27686_1_gram586_run32 0 0 1 7 (-49772361584959) true = box27686_1_gram586_right := by decide +kernel

private def box27686_1_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram586_left.bind (run row27686Orientation.signs 32 0x719661a597a491a4a493a9839783a38298719671826197419731a62186217621a940321098b686a587a382a38573a2732173a0739143a07287a175a19671a471a371537143719741973170317621))).map Grid.toRows)
private def box27686_1_gram587_run0 : Option (Grid 12) := box27686_1_gram587_run0Rows.map Grid.ofRows
private theorem box27686_1_gram587_run0_eq : (box27686_1_gram586_left.bind (run row27686Orientation.signs 32 0x719661a597a491a4a493a9839783a38298719671826197419731a62186217621a940321098b686a587a382a38573a2732173a0739143a07287a175a19671a471a371537143719741973170317621)) = box27686_1_gram587_run0 := by decide +kernel

private def box27686_1_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram587_run0.bind (run row27686Orientation.signs 7 0x719661a597a491a4a493a9839783))).map Grid.toRows)
private def box27686_1_gram587_run32 : Option (Grid 12) := box27686_1_gram587_run32Rows.map Grid.ofRows
private theorem box27686_1_gram587_run32_eq : (box27686_1_gram587_run0.bind (run row27686Orientation.signs 7 0x719661a597a491a4a493a9839783)) = box27686_1_gram587_run32 := by decide +kernel

private theorem box27686_1_gram587_run : box27686_1_gram586_left.bind (run row27686Orientation.signs 39 0x719661a597a491a4a493a9839783a38298719671826197419731a62186217621a940321098b686a587a382a38573a2732173a0739143a07287a175a19671a471a371537143719741973170317621) = box27686_1_gram587_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x719661a597a491a4a493a9839783a38298719671826197419731a62186217621a940321098b686a587a382a38573a2732173a0739143a07287a175a19671a471a371537143719741973170317621 box27686_1_gram587_run0_eq (box27686_1_gram587_run32_eq)

def box27686_1_gram587 : Tree 12 := .close 39 0x719661a597a491a4a493a9839783a38298719671826197419731a62186217621a940321098b686a587a382a38573a2732173a0739143a07287a175a19671a471a371537143719741973170317621
private theorem box27686_1_gram587_checked : box27686_1_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram587_run (by decide +kernel)

private def box27686_1_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram586_right.bind (run row27686Orientation.signs 32 0xa693a983a683a653a382967186716371537182617621a9402130321086b963b996b8b39898b661a587a3a27381732173a0739143a072a67196718671a471a371437187619731703176219840))).map Grid.toRows)
private def box27686_1_gram588_run0 : Option (Grid 12) := box27686_1_gram588_run0Rows.map Grid.ofRows
private theorem box27686_1_gram588_run0_eq : (box27686_1_gram586_right.bind (run row27686Orientation.signs 32 0xa693a983a683a653a382967186716371537182617621a9402130321086b963b996b8b39898b661a587a3a27381732173a0739143a072a67196718671a471a371437187619731703176219840)) = box27686_1_gram588_run0 := by decide +kernel

private def box27686_1_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram588_run0.bind (run row27686Orientation.signs 6 0xa693a983a683a653a3829671))).map Grid.toRows)
private def box27686_1_gram588_run32 : Option (Grid 12) := box27686_1_gram588_run32Rows.map Grid.ofRows
private theorem box27686_1_gram588_run32_eq : (box27686_1_gram588_run0.bind (run row27686Orientation.signs 6 0xa693a983a683a653a3829671)) = box27686_1_gram588_run32 := by decide +kernel

private theorem box27686_1_gram588_run : box27686_1_gram586_right.bind (run row27686Orientation.signs 38 0xa693a983a683a653a382967186716371537182617621a9402130321086b963b996b8b39898b661a587a3a27381732173a0739143a072a67196718671a471a371437187619731703176219840) = box27686_1_gram588_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa693a983a683a653a382967186716371537182617621a9402130321086b963b996b8b39898b661a587a3a27381732173a0739143a072a67196718671a471a371437187619731703176219840 box27686_1_gram588_run0_eq (box27686_1_gram588_run32_eq)

def box27686_1_gram588 : Tree 12 := .close 38 0xa693a983a683a653a382967186716371537182617621a9402130321086b963b996b8b39898b661a587a3a27381732173a0739143a072a67196718671a471a371437187619731703176219840
private theorem box27686_1_gram588_checked : box27686_1_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram586_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram588_run (by decide +kernel)

def box27686_1_gram586 : Tree 12 := .split 45 0x61a5849384324231a62121303210a27382739840213032102173807370322130321061a5a62121303210217391402130321061a58473a2732173a6537653635287a140312130321087a35273217391436372a371537143717031 1 7 (-49772361584959) box27686_1_gram587 box27686_1_gram588
private theorem box27686_1_gram586_checked : box27686_1_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram585_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram586_run box27686_1_gram586_left_eq box27686_1_gram586_right_eq box27686_1_gram587_checked box27686_1_gram588_checked

private def box27686_1_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram585_right.bind (run row27686Orientation.signs 8 0x321040312130321087a32173a3714371))).map Grid.toRows)
private def box27686_1_gram589_run0 : Option (Grid 12) := box27686_1_gram589_run0Rows.map Grid.ofRows
private theorem box27686_1_gram589_run0_eq : (box27686_1_gram585_right.bind (run row27686Orientation.signs 8 0x321040312130321087a32173a3714371)) = box27686_1_gram589_run0 := by decide +kernel

private theorem box27686_1_gram589_run : box27686_1_gram585_right.bind (run row27686Orientation.signs 8 0x321040312130321087a32173a3714371) = box27686_1_gram589_run0 :=
  box27686_1_gram589_run0_eq

private def box27686_1_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram589_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram589_left : Option (Grid 12) := box27686_1_gram589_leftRows.map Grid.ofRows
private theorem box27686_1_gram589_left_eq : splitChild? row27686Orientation.signs box27686_1_gram589_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram589_left := by decide +kernel

private def box27686_1_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram589_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram589_right : Option (Grid 12) := box27686_1_gram589_rightRows.map Grid.ofRows
private theorem box27686_1_gram589_right_eq : splitChild? row27686Orientation.signs box27686_1_gram589_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram589_right := by decide +kernel

private def box27686_1_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram589_left.bind (run row27686Orientation.signs 32 0x76919671976197417621914096b861a5217376a2a62186219840321061a5917484939783a2738273817321738073a653635284715371403198a084a0a9406320321084a787a352732173a0738073a072607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_1_gram590_run0 : Option (Grid 12) := box27686_1_gram590_run0Rows.map Grid.ofRows
private theorem box27686_1_gram590_run0_eq : (box27686_1_gram589_left.bind (run row27686Orientation.signs 32 0x76919671976197417621914096b861a5217376a2a62186219840321061a5917484939783a2738273817321738073a653635284715371403198a084a0a9406320321084a787a352732173a0738073a072607287a175a1a471a371537143717031)) = box27686_1_gram590_run0 := by decide +kernel

private def box27686_1_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram590_run0.bind (run row27686Orientation.signs 16 0x76919671976197417621914096b861a5217376a2a62186219840321061a59174))).map Grid.toRows)
private def box27686_1_gram590_run32 : Option (Grid 12) := box27686_1_gram590_run32Rows.map Grid.ofRows
private theorem box27686_1_gram590_run32_eq : (box27686_1_gram590_run0.bind (run row27686Orientation.signs 16 0x76919671976197417621914096b861a5217376a2a62186219840321061a59174)) = box27686_1_gram590_run32 := by decide +kernel

private theorem box27686_1_gram590_run : box27686_1_gram589_left.bind (run row27686Orientation.signs 48 0x76919671976197417621914096b861a5217376a2a62186219840321061a5917484939783a2738273817321738073a653635284715371403198a084a0a9406320321084a787a352732173a0738073a072607287a175a1a471a371537143717031) = box27686_1_gram590_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x76919671976197417621914096b861a5217376a2a62186219840321061a5917484939783a2738273817321738073a653635284715371403198a084a0a9406320321084a787a352732173a0738073a072607287a175a1a471a371537143717031 box27686_1_gram590_run0_eq (box27686_1_gram590_run32_eq)

def box27686_1_gram590 : Tree 12 := .close 48 0x76919671976197417621914096b861a5217376a2a62186219840321061a5917484939783a2738273817321738073a653635284715371403198a084a0a9406320321084a787a352732173a0738073a072607287a175a1a471a371537143717031
private theorem box27686_1_gram590_checked : box27686_1_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram589_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram590_run (by decide +kernel)

private def box27686_1_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram589_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a585739671a621762198409140213061a5849397838473a2738073a6537653635287a1987185715371973140316320321087a3527321739143607275a1a371537143717031))).map Grid.toRows)
private def box27686_1_gram591_run0 : Option (Grid 12) := box27686_1_gram591_run0Rows.map Grid.ofRows
private theorem box27686_1_gram591_run0_eq : (box27686_1_gram589_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a585739671a621762198409140213061a5849397838473a2738073a6537653635287a1987185715371973140316320321087a3527321739143607275a1a371537143717031)) = box27686_1_gram591_run0 := by decide +kernel

private def box27686_1_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram591_run0.bind (run row27686Orientation.signs 6 0x86b996b898b686a585739671))).map Grid.toRows)
private def box27686_1_gram591_run32 : Option (Grid 12) := box27686_1_gram591_run32Rows.map Grid.ofRows
private theorem box27686_1_gram591_run32_eq : (box27686_1_gram591_run0.bind (run row27686Orientation.signs 6 0x86b996b898b686a585739671)) = box27686_1_gram591_run32 := by decide +kernel

private theorem box27686_1_gram591_run : box27686_1_gram589_right.bind (run row27686Orientation.signs 38 0x86b996b898b686a585739671a621762198409140213061a5849397838473a2738073a6537653635287a1987185715371973140316320321087a3527321739143607275a1a371537143717031) = box27686_1_gram591_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b686a585739671a621762198409140213061a5849397838473a2738073a6537653635287a1987185715371973140316320321087a3527321739143607275a1a371537143717031 box27686_1_gram591_run0_eq (box27686_1_gram591_run32_eq)

def box27686_1_gram591 : Tree 12 := .close 38 0x86b996b898b686a585739671a621762198409140213061a5849397838473a2738073a6537653635287a1987185715371973140316320321087a3527321739143607275a1a371537143717031
private theorem box27686_1_gram591_checked : box27686_1_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram589_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram591_run (by decide +kernel)

def box27686_1_gram589 : Tree 12 := .split 8 0x321040312130321087a32173a3714371 1 7 (-49772361584959) box27686_1_gram590 box27686_1_gram591
private theorem box27686_1_gram589_checked : box27686_1_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram585_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram589_run box27686_1_gram589_left_eq box27686_1_gram589_right_eq box27686_1_gram590_checked box27686_1_gram591_checked

def box27686_1_gram585 : Tree 12 := .split 7 0x8471a941437587a175a154a1a471 3 7 (46291544848772) box27686_1_gram586 box27686_1_gram589
private theorem box27686_1_gram585_checked : box27686_1_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram584_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram585_run box27686_1_gram585_left_eq box27686_1_gram585_right_eq box27686_1_gram586_checked box27686_1_gram589_checked

private def box27686_1_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram584_right.bind (run row27686Orientation.signs 11 0x63727653637276536372537143a787a175a1a471a371))).map Grid.toRows)
private def box27686_1_gram592_run0 : Option (Grid 12) := box27686_1_gram592_run0Rows.map Grid.ofRows
private theorem box27686_1_gram592_run0_eq : (box27686_1_gram584_right.bind (run row27686Orientation.signs 11 0x63727653637276536372537143a787a175a1a471a371)) = box27686_1_gram592_run0 := by decide +kernel

private theorem box27686_1_gram592_run : box27686_1_gram584_right.bind (run row27686Orientation.signs 11 0x63727653637276536372537143a787a175a1a471a371) = box27686_1_gram592_run0 :=
  box27686_1_gram592_run0_eq

private def box27686_1_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram592_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram592_left : Option (Grid 12) := box27686_1_gram592_leftRows.map Grid.ofRows
private theorem box27686_1_gram592_left_eq : splitChild? row27686Orientation.signs box27686_1_gram592_run0 0 0 3 7 (46291544848772) false = box27686_1_gram592_left := by decide +kernel

private def box27686_1_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram592_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram592_right : Option (Grid 12) := box27686_1_gram592_rightRows.map Grid.ofRows
private theorem box27686_1_gram592_right_eq : splitChild? row27686Orientation.signs box27686_1_gram592_run0 0 0 3 7 (46291544848772) true = box27686_1_gram592_right := by decide +kernel

private def box27686_1_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram592_left.bind (run row27686Orientation.signs 26 0x61a5a6212130321061a5a2732173a6212130321061a5a62191402130321061a5a27340312130321043a787a321739143a3714371))).map Grid.toRows)
private def box27686_1_gram593_run0 : Option (Grid 12) := box27686_1_gram593_run0Rows.map Grid.ofRows
private theorem box27686_1_gram593_run0_eq : (box27686_1_gram592_left.bind (run row27686Orientation.signs 26 0x61a5a6212130321061a5a2732173a6212130321061a5a62191402130321061a5a27340312130321043a787a321739143a3714371)) = box27686_1_gram593_run0 := by decide +kernel

private theorem box27686_1_gram593_run : box27686_1_gram592_left.bind (run row27686Orientation.signs 26 0x61a5a6212130321061a5a2732173a6212130321061a5a62191402130321061a5a27340312130321043a787a321739143a3714371) = box27686_1_gram593_run0 :=
  box27686_1_gram593_run0_eq

private def box27686_1_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram593_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram593_left : Option (Grid 12) := box27686_1_gram593_leftRows.map Grid.ofRows
private theorem box27686_1_gram593_left_eq : splitChild? row27686Orientation.signs box27686_1_gram593_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram593_left := by decide +kernel

private def box27686_1_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram593_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram593_right : Option (Grid 12) := box27686_1_gram593_rightRows.map Grid.ofRows
private theorem box27686_1_gram593_right_eq : splitChild? row27686Orientation.signs box27686_1_gram593_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram593_right := by decide +kernel

private def box27686_1_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram593_left.bind (run row27686Orientation.signs 32 0x719661a597a3a693a9839143a382967163718261974197317621a94098409140321086b943a798b661a582732173a073807391439671867170519741a341973150314031a62176219840321084a743a7a97487a3a2732173807350739143a072a471a371537143717031))).map Grid.toRows)
private def box27686_1_gram594_run0 : Option (Grid 12) := box27686_1_gram594_run0Rows.map Grid.ofRows
private theorem box27686_1_gram594_run0_eq : (box27686_1_gram593_left.bind (run row27686Orientation.signs 32 0x719661a597a3a693a9839143a382967163718261974197317621a94098409140321086b943a798b661a582732173a073807391439671867170519741a341973150314031a62176219840321084a743a7a97487a3a2732173807350739143a072a471a371537143717031)) = box27686_1_gram594_run0 := by decide +kernel

private def box27686_1_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram594_run0.bind (run row27686Orientation.signs 21 0x719661a597a3a693a9839143a382967163718261974197317621a94098409140321086b943a798b661a5))).map Grid.toRows)
private def box27686_1_gram594_run32 : Option (Grid 12) := box27686_1_gram594_run32Rows.map Grid.ofRows
private theorem box27686_1_gram594_run32_eq : (box27686_1_gram594_run0.bind (run row27686Orientation.signs 21 0x719661a597a3a693a9839143a382967163718261974197317621a94098409140321086b943a798b661a5)) = box27686_1_gram594_run32 := by decide +kernel

private theorem box27686_1_gram594_run : box27686_1_gram593_left.bind (run row27686Orientation.signs 53 0x719661a597a3a693a9839143a382967163718261974197317621a94098409140321086b943a798b661a582732173a073807391439671867170519741a341973150314031a62176219840321084a743a7a97487a3a2732173807350739143a072a471a371537143717031) = box27686_1_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x719661a597a3a693a9839143a382967163718261974197317621a94098409140321086b943a798b661a582732173a073807391439671867170519741a341973150314031a62176219840321084a743a7a97487a3a2732173807350739143a072a471a371537143717031 box27686_1_gram594_run0_eq (box27686_1_gram594_run32_eq)

def box27686_1_gram594 : Tree 12 := .close 53 0x719661a597a3a693a9839143a382967163718261974197317621a94098409140321086b943a798b661a582732173a073807391439671867170519741a341973150314031a62176219840321084a743a7a97487a3a2732173807350739143a072a471a371537143717031
private theorem box27686_1_gram594_checked : box27686_1_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram594_run (by decide +kernel)

private def box27686_1_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram593_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38296718671547153719761826197317621213032106175957487a375a38573a27382732173914387a1967186715471a3715371437197317621))).map Grid.toRows)
private def box27686_1_gram595_run0 : Option (Grid 12) := box27686_1_gram595_run0Rows.map Grid.ofRows
private theorem box27686_1_gram595_run0_eq : (box27686_1_gram593_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38296718671547153719761826197317621213032106175957487a375a38573a27382732173914387a1967186715471a3715371437197317621)) = box27686_1_gram595_run0 := by decide +kernel

private def box27686_1_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram595_run0.bind (run row27686Orientation.signs 4 0x63b8b39898b66375))).map Grid.toRows)
private def box27686_1_gram595_run32 : Option (Grid 12) := box27686_1_gram595_run32Rows.map Grid.ofRows
private theorem box27686_1_gram595_run32_eq : (box27686_1_gram595_run0.bind (run row27686Orientation.signs 4 0x63b8b39898b66375)) = box27686_1_gram595_run32 := by decide +kernel

private theorem box27686_1_gram595_run : box27686_1_gram593_right.bind (run row27686Orientation.signs 36 0x63b8b39898b6637575a398539543a38296718671547153719761826197317621213032106175957487a375a38573a27382732173914387a1967186715471a3715371437197317621) = box27686_1_gram595_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b8b39898b6637575a398539543a38296718671547153719761826197317621213032106175957487a375a38573a27382732173914387a1967186715471a3715371437197317621 box27686_1_gram595_run0_eq (box27686_1_gram595_run32_eq)

def box27686_1_gram595 : Tree 12 := .close 36 0x63b8b39898b6637575a398539543a38296718671547153719761826197317621213032106175957487a375a38573a27382732173914387a1967186715471a3715371437197317621
private theorem box27686_1_gram595_checked : box27686_1_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram595_run (by decide +kernel)

def box27686_1_gram593 : Tree 12 := .split 26 0x61a5a6212130321061a5a2732173a6212130321061a5a62191402130321061a5a27340312130321043a787a321739143a3714371 1 7 (-49772361584959) box27686_1_gram594 box27686_1_gram595
private theorem box27686_1_gram593_checked : box27686_1_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram592_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram593_run box27686_1_gram593_left_eq box27686_1_gram593_right_eq box27686_1_gram594_checked box27686_1_gram595_checked

private def box27686_1_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram592_right.bind (run row27686Orientation.signs 21 0x61a576a2a6212130321061a5a6219140213061a5a273a65363524031321043a787a352732173a3714371))).map Grid.toRows)
private def box27686_1_gram596_run0 : Option (Grid 12) := box27686_1_gram596_run0Rows.map Grid.ofRows
private theorem box27686_1_gram596_run0_eq : (box27686_1_gram592_right.bind (run row27686Orientation.signs 21 0x61a576a2a6212130321061a5a6219140213061a5a273a65363524031321043a787a352732173a3714371)) = box27686_1_gram596_run0 := by decide +kernel

private theorem box27686_1_gram596_run : box27686_1_gram592_right.bind (run row27686Orientation.signs 21 0x61a576a2a6212130321061a5a6219140213061a5a273a65363524031321043a787a352732173a3714371) = box27686_1_gram596_run0 :=
  box27686_1_gram596_run0_eq

private def box27686_1_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram596_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram596_left : Option (Grid 12) := box27686_1_gram596_leftRows.map Grid.ofRows
private theorem box27686_1_gram596_left_eq : splitChild? row27686Orientation.signs box27686_1_gram596_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram596_left := by decide +kernel

private def box27686_1_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram596_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram596_right : Option (Grid 12) := box27686_1_gram596_rightRows.map Grid.ofRows
private theorem box27686_1_gram596_right_eq : splitChild? row27686Orientation.signs box27686_1_gram596_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram596_right := by decide +kernel

private def box27686_1_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram596_left.bind (run row27686Orientation.signs 32 0x769196719761763163b9b39898b661a597a3a693a983a382637182618621762132a0a94086b998b661a521739671a0519741973190315031a6218621762132a09840914061a58493a2738273217380739143904353714031a62132a0984084a743a787a3a2732173a07380735073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram597_run0 : Option (Grid 12) := box27686_1_gram597_run0Rows.map Grid.ofRows
private theorem box27686_1_gram597_run0_eq : (box27686_1_gram596_left.bind (run row27686Orientation.signs 32 0x769196719761763163b9b39898b661a597a3a693a983a382637182618621762132a0a94086b998b661a521739671a0519741973190315031a6218621762132a09840914061a58493a2738273217380739143904353714031a62132a0984084a743a787a3a2732173a07380735073a07275a1a471a37143717031)) = box27686_1_gram597_run0 := by decide +kernel

private def box27686_1_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram597_run0.bind (run row27686Orientation.signs 29 0x769196719761763163b9b39898b661a597a3a693a983a382637182618621762132a0a94086b998b661a521739671a0519741973190315031a621))).map Grid.toRows)
private def box27686_1_gram597_run32 : Option (Grid 12) := box27686_1_gram597_run32Rows.map Grid.ofRows
private theorem box27686_1_gram597_run32_eq : (box27686_1_gram597_run0.bind (run row27686Orientation.signs 29 0x769196719761763163b9b39898b661a597a3a693a983a382637182618621762132a0a94086b998b661a521739671a0519741973190315031a621)) = box27686_1_gram597_run32 := by decide +kernel

private theorem box27686_1_gram597_run : box27686_1_gram596_left.bind (run row27686Orientation.signs 61 0x769196719761763163b9b39898b661a597a3a693a983a382637182618621762132a0a94086b998b661a521739671a0519741973190315031a6218621762132a09840914061a58493a2738273217380739143904353714031a62132a0984084a743a787a3a2732173a07380735073a07275a1a471a37143717031) = box27686_1_gram597_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x769196719761763163b9b39898b661a597a3a693a983a382637182618621762132a0a94086b998b661a521739671a0519741973190315031a6218621762132a09840914061a58493a2738273217380739143904353714031a62132a0984084a743a787a3a2732173a07380735073a07275a1a471a37143717031 box27686_1_gram597_run0_eq (box27686_1_gram597_run32_eq)

def box27686_1_gram597 : Tree 12 := .close 61 0x769196719761763163b9b39898b661a597a3a693a983a382637182618621762132a0a94086b998b661a521739671a0519741973190315031a6218621762132a09840914061a58493a2738273217380739143904353714031a62132a0984084a743a787a3a2732173a07380735073a07275a1a471a37143717031
private theorem box27686_1_gram597_checked : box27686_1_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram596_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram597_run (by decide +kernel)

private def box27686_1_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram596_right.bind (run row27686Orientation.signs 32 0x76326371763132a063b9b39898b6617575a3a273a0739853a382a3729671867182617051504197315031762191402130321086b998b6617587a38573a273827398539543a372967186715471537197314031762132a0213032106175957487a38573a2732173a0739143a07287a175a15471a37153714371973170317621))).map Grid.toRows)
private def box27686_1_gram598_run0 : Option (Grid 12) := box27686_1_gram598_run0Rows.map Grid.ofRows
private theorem box27686_1_gram598_run0_eq : (box27686_1_gram596_right.bind (run row27686Orientation.signs 32 0x76326371763132a063b9b39898b6617575a3a273a0739853a382a3729671867182617051504197315031762191402130321086b998b6617587a38573a273827398539543a372967186715471537197314031762132a0213032106175957487a38573a2732173a0739143a07287a175a15471a37153714371973170317621)) = box27686_1_gram598_run0 := by decide +kernel

private def box27686_1_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram598_run0.bind (run row27686Orientation.signs 31 0x76326371763132a063b9b39898b6617575a3a273a0739853a382a3729671867182617051504197315031762191402130321086b998b6617587a38573a273))).map Grid.toRows)
private def box27686_1_gram598_run32 : Option (Grid 12) := box27686_1_gram598_run32Rows.map Grid.ofRows
private theorem box27686_1_gram598_run32_eq : (box27686_1_gram598_run0.bind (run row27686Orientation.signs 31 0x76326371763132a063b9b39898b6617575a3a273a0739853a382a3729671867182617051504197315031762191402130321086b998b6617587a38573a273)) = box27686_1_gram598_run32 := by decide +kernel

private theorem box27686_1_gram598_run : box27686_1_gram596_right.bind (run row27686Orientation.signs 63 0x76326371763132a063b9b39898b6617575a3a273a0739853a382a3729671867182617051504197315031762191402130321086b998b6617587a38573a273827398539543a372967186715471537197314031762132a0213032106175957487a38573a2732173a0739143a07287a175a15471a37153714371973170317621) = box27686_1_gram598_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x76326371763132a063b9b39898b6617575a3a273a0739853a382a3729671867182617051504197315031762191402130321086b998b6617587a38573a273827398539543a372967186715471537197314031762132a0213032106175957487a38573a2732173a0739143a07287a175a15471a37153714371973170317621 box27686_1_gram598_run0_eq (box27686_1_gram598_run32_eq)

def box27686_1_gram598 : Tree 12 := .close 63 0x76326371763132a063b9b39898b6617575a3a273a0739853a382a3729671867182617051504197315031762191402130321086b998b6617587a38573a273827398539543a372967186715471537197314031762132a0213032106175957487a38573a2732173a0739143a07287a175a15471a37153714371973170317621
private theorem box27686_1_gram598_checked : box27686_1_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram596_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram598_run (by decide +kernel)

def box27686_1_gram596 : Tree 12 := .split 21 0x61a576a2a6212130321061a5a6219140213061a5a273a65363524031321043a787a352732173a3714371 1 7 (-49772361584959) box27686_1_gram597 box27686_1_gram598
private theorem box27686_1_gram596_checked : box27686_1_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram592_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram596_run box27686_1_gram596_left_eq box27686_1_gram596_right_eq box27686_1_gram597_checked box27686_1_gram598_checked

def box27686_1_gram592 : Tree 12 := .split 11 0x63727653637276536372537143a787a175a1a471a371 3 7 (46291544848772) box27686_1_gram593 box27686_1_gram596
private theorem box27686_1_gram592_checked : box27686_1_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram592_run box27686_1_gram592_left_eq box27686_1_gram592_right_eq box27686_1_gram593_checked box27686_1_gram596_checked

def box27686_1_gram584 : Tree 12 := .split 6 0x213032102173321021303210 1 10 (132902723294452) box27686_1_gram585 box27686_1_gram592
private theorem box27686_1_gram584_checked : box27686_1_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram583_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram584_run box27686_1_gram584_left_eq box27686_1_gram584_right_eq box27686_1_gram585_checked box27686_1_gram592_checked

private def box27686_1_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram583_right.bind (run row27686Orientation.signs 32 0x75a3827386715371876161a5a672a37276212130321061a5a273a372a6212130321061a5a621213032106152a273527321306320321075a32173537121303210217375a1a37143717031))).map Grid.toRows)
private def box27686_1_gram599_run0 : Option (Grid 12) := box27686_1_gram599_run0Rows.map Grid.ofRows
private theorem box27686_1_gram599_run0_eq : (box27686_1_gram583_right.bind (run row27686Orientation.signs 32 0x75a3827386715371876161a5a672a37276212130321061a5a273a372a6212130321061a5a621213032106152a273527321306320321075a32173537121303210217375a1a37143717031)) = box27686_1_gram599_run0 := by decide +kernel

private def box27686_1_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram599_run0.bind (run row27686Orientation.signs 5 0x75a38273867153718761))).map Grid.toRows)
private def box27686_1_gram599_run32 : Option (Grid 12) := box27686_1_gram599_run32Rows.map Grid.ofRows
private theorem box27686_1_gram599_run32_eq : (box27686_1_gram599_run0.bind (run row27686Orientation.signs 5 0x75a38273867153718761)) = box27686_1_gram599_run32 := by decide +kernel

private theorem box27686_1_gram599_run : box27686_1_gram583_right.bind (run row27686Orientation.signs 37 0x75a3827386715371876161a5a672a37276212130321061a5a273a372a6212130321061a5a621213032106152a273527321306320321075a32173537121303210217375a1a37143717031) = box27686_1_gram599_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x75a3827386715371876161a5a672a37276212130321061a5a273a372a6212130321061a5a621213032106152a273527321306320321075a32173537121303210217375a1a37143717031 box27686_1_gram599_run0_eq (box27686_1_gram599_run32_eq)

private def box27686_1_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram599_run32 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram599_left : Option (Grid 12) := box27686_1_gram599_leftRows.map Grid.ofRows
private theorem box27686_1_gram599_left_eq : splitChild? row27686Orientation.signs box27686_1_gram599_run32 0 0 1 10 (132902723294452) false = box27686_1_gram599_left := by decide +kernel

private def box27686_1_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram599_run32 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram599_right : Option (Grid 12) := box27686_1_gram599_rightRows.map Grid.ofRows
private theorem box27686_1_gram599_right_eq : splitChild? row27686Orientation.signs box27686_1_gram599_run32 0 0 1 10 (132902723294452) true = box27686_1_gram599_right := by decide +kernel

private def box27686_1_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram599_left.bind (run row27686Orientation.signs 30 0x63b8b3a8ba8686a585a38573a382873287a182a1637153718261a621a321617587a375a3a273a38282a153718271826161a587a3a27375a1a671a371))).map Grid.toRows)
private def box27686_1_gram600_run0 : Option (Grid 12) := box27686_1_gram600_run0Rows.map Grid.ofRows
private theorem box27686_1_gram600_run0_eq : (box27686_1_gram599_left.bind (run row27686Orientation.signs 30 0x63b8b3a8ba8686a585a38573a382873287a182a1637153718261a621a321617587a375a3a273a38282a153718271826161a587a3a27375a1a671a371)) = box27686_1_gram600_run0 := by decide +kernel

private theorem box27686_1_gram600_run : box27686_1_gram599_left.bind (run row27686Orientation.signs 30 0x63b8b3a8ba8686a585a38573a382873287a182a1637153718261a621a321617587a375a3a273a38282a153718271826161a587a3a27375a1a671a371) = box27686_1_gram600_run0 :=
  box27686_1_gram600_run0_eq

def box27686_1_gram600 : Tree 12 := .close 30 0x63b8b3a8ba8686a585a38573a382873287a182a1637153718261a621a321617587a375a3a273a38282a153718271826161a587a3a27375a1a671a371
private theorem box27686_1_gram600_checked : box27686_1_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram599_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram600_run (by decide +kernel)

private def box27686_1_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram599_right.bind (run row27686Orientation.signs 32 0x1063607270627631603163b9b39898b66375617575a3a382a3728671537182718261964061a5647587a375a3a273a382a672a372647153718271826164514031602143a761a587a375a3a27354a1a471a3715371))).map Grid.toRows)
private def box27686_1_gram601_run0 : Option (Grid 12) := box27686_1_gram601_run0Rows.map Grid.ofRows
private theorem box27686_1_gram601_run0_eq : (box27686_1_gram599_right.bind (run row27686Orientation.signs 32 0x1063607270627631603163b9b39898b66375617575a3a382a3728671537182718261964061a5647587a375a3a273a382a672a372647153718271826164514031602143a761a587a375a3a27354a1a471a3715371)) = box27686_1_gram601_run0 := by decide +kernel

private def box27686_1_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram601_run0.bind (run row27686Orientation.signs 10 0x1063607270627631603163b9b39898b663756175))).map Grid.toRows)
private def box27686_1_gram601_run32 : Option (Grid 12) := box27686_1_gram601_run32Rows.map Grid.ofRows
private theorem box27686_1_gram601_run32_eq : (box27686_1_gram601_run0.bind (run row27686Orientation.signs 10 0x1063607270627631603163b9b39898b663756175)) = box27686_1_gram601_run32 := by decide +kernel

private theorem box27686_1_gram601_run : box27686_1_gram599_right.bind (run row27686Orientation.signs 42 0x1063607270627631603163b9b39898b66375617575a3a382a3728671537182718261964061a5647587a375a3a273a382a672a372647153718271826164514031602143a761a587a375a3a27354a1a471a3715371) = box27686_1_gram601_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x1063607270627631603163b9b39898b66375617575a3a382a3728671537182718261964061a5647587a375a3a273a382a672a372647153718271826164514031602143a761a587a375a3a27354a1a471a3715371 box27686_1_gram601_run0_eq (box27686_1_gram601_run32_eq)

def box27686_1_gram601 : Tree 12 := .close 42 0x1063607270627631603163b9b39898b66375617575a3a382a3728671537182718261964061a5647587a375a3a273a382a672a372647153718271826164514031602143a761a587a375a3a27354a1a471a3715371
private theorem box27686_1_gram601_checked : box27686_1_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram599_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram601_run (by decide +kernel)

def box27686_1_gram599 : Tree 12 := .split 37 0x75a3827386715371876161a5a672a37276212130321061a5a273a372a6212130321061a5a621213032106152a273527321306320321075a32173537121303210217375a1a37143717031 1 10 (132902723294452) box27686_1_gram600 box27686_1_gram601
private theorem box27686_1_gram599_checked : box27686_1_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram583_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram599_run box27686_1_gram599_left_eq box27686_1_gram599_right_eq box27686_1_gram600_checked box27686_1_gram601_checked

def box27686_1_gram583 : Tree 12 := .split 9 0x217332102173213032102173213032102173 1 7 (-37896595626460) box27686_1_gram584 box27686_1_gram599
theorem box27686_1_gram583_checked : box27686_1_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram575_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram583_run box27686_1_gram583_left_eq box27686_1_gram583_right_eq box27686_1_gram584_checked box27686_1_gram599_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
