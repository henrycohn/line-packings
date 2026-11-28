module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram499_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_9_gram507_run0 : Option (Grid 12) := box27686_9_gram507_run0Rows.map Grid.ofRows
private theorem box27686_9_gram507_run0_eq : (box27686_9_gram499_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_9_gram507_run0 := by decide +kernel

private theorem box27686_9_gram507_run : box27686_9_gram499_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_9_gram507_run0 :=
  box27686_9_gram507_run0_eq

private def box27686_9_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram507_run0 0 0 1 7 (-41842886894571) false).map Grid.toRows)
private def box27686_9_gram507_left : Option (Grid 12) := box27686_9_gram507_leftRows.map Grid.ofRows
private theorem box27686_9_gram507_left_eq : splitChild? row27686Orientation.signs box27686_9_gram507_run0 0 0 1 7 (-41842886894571) false = box27686_9_gram507_left := by decide +kernel

private def box27686_9_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram507_run0 0 0 1 7 (-41842886894571) true).map Grid.toRows)
private def box27686_9_gram507_right : Option (Grid 12) := box27686_9_gram507_rightRows.map Grid.ofRows
private theorem box27686_9_gram507_right_eq : splitChild? row27686Orientation.signs box27686_9_gram507_run0 0 0 1 7 (-41842886894571) true = box27686_9_gram507_right := by decide +kernel

private def box27686_9_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram507_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_9_gram508_run0 : Option (Grid 12) := box27686_9_gram508_run0Rows.map Grid.ofRows
private theorem box27686_9_gram508_run0_eq : (box27686_9_gram507_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_9_gram508_run0 := by decide +kernel

private theorem box27686_9_gram508_run : box27686_9_gram507_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_9_gram508_run0 :=
  box27686_9_gram508_run0_eq

private def box27686_9_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram508_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram508_left : Option (Grid 12) := box27686_9_gram508_leftRows.map Grid.ofRows
private theorem box27686_9_gram508_left_eq : splitChild? row27686Orientation.signs box27686_9_gram508_run0 0 0 1 10 (88640651402743) false = box27686_9_gram508_left := by decide +kernel

private def box27686_9_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram508_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram508_right : Option (Grid 12) := box27686_9_gram508_rightRows.map Grid.ofRows
private theorem box27686_9_gram508_right_eq : splitChild? row27686Orientation.signs box27686_9_gram508_run0 0 0 1 10 (88640651402743) true = box27686_9_gram508_right := by decide +kernel

private def box27686_9_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram508_left.bind (run row27686Orientation.signs 32 0x8174849387a1439143717184917481749783917387a18471874184909810917481939783807387a184a180919871973190314031819391734371981091749783807387a143919180981091749783817387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_9_gram509_run0 : Option (Grid 12) := box27686_9_gram509_run0Rows.map Grid.ofRows
private theorem box27686_9_gram509_run0_eq : (box27686_9_gram508_left.bind (run row27686Orientation.signs 32 0x8174849387a1439143717184917481749783917387a18471874184909810917481939783807387a184a180919871973190314031819391734371981091749783807387a143919180981091749783817387a1984084a78173807387a1a471)) = box27686_9_gram509_run0 := by decide +kernel

private def box27686_9_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram509_run0.bind (run row27686Orientation.signs 15 0x8174849387a1439143717184917481749783917387a18471874184909810))).map Grid.toRows)
private def box27686_9_gram509_run32 : Option (Grid 12) := box27686_9_gram509_run32Rows.map Grid.ofRows
private theorem box27686_9_gram509_run32_eq : (box27686_9_gram509_run0.bind (run row27686Orientation.signs 15 0x8174849387a1439143717184917481749783917387a18471874184909810)) = box27686_9_gram509_run32 := by decide +kernel

private theorem box27686_9_gram509_run : box27686_9_gram508_left.bind (run row27686Orientation.signs 47 0x8174849387a1439143717184917481749783917387a18471874184909810917481939783807387a184a180919871973190314031819391734371981091749783807387a143919180981091749783817387a1984084a78173807387a1a471) = box27686_9_gram509_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8174849387a1439143717184917481749783917387a18471874184909810917481939783807387a184a180919871973190314031819391734371981091749783807387a143919180981091749783817387a1984084a78173807387a1a471 box27686_9_gram509_run0_eq (box27686_9_gram509_run32_eq)

def box27686_9_gram509 : Tree 12 := .close 47 0x8174849387a1439143717184917481749783917387a18471874184909810917481939783807387a184a180919871973190314031819391734371981091749783807387a143919180981091749783817387a1984084a78173807387a1a471
private theorem box27686_9_gram509_checked : box27686_9_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram509_run (by decide +kernel)

private def box27686_9_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram508_right.bind (run row27686Orientation.signs 10 0x40319830807387a1437143a787a375a1a471a371))).map Grid.toRows)
private def box27686_9_gram510_run0 : Option (Grid 12) := box27686_9_gram510_run0Rows.map Grid.ofRows
private theorem box27686_9_gram510_run0_eq : (box27686_9_gram508_right.bind (run row27686Orientation.signs 10 0x40319830807387a1437143a787a375a1a471a371)) = box27686_9_gram510_run0 := by decide +kernel

private theorem box27686_9_gram510_run : box27686_9_gram508_right.bind (run row27686Orientation.signs 10 0x40319830807387a1437143a787a375a1a471a371) = box27686_9_gram510_run0 :=
  box27686_9_gram510_run0_eq

private def box27686_9_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram510_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram510_left : Option (Grid 12) := box27686_9_gram510_leftRows.map Grid.ofRows
private theorem box27686_9_gram510_left_eq : splitChild? row27686Orientation.signs box27686_9_gram510_run0 0 0 3 7 (49173824121917) false = box27686_9_gram510_left := by decide +kernel

private def box27686_9_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram510_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram510_right : Option (Grid 12) := box27686_9_gram510_rightRows.map Grid.ofRows
private theorem box27686_9_gram510_right_eq : splitChild? row27686Orientation.signs box27686_9_gram510_run0 0 0 3 7 (49173824121917) true = box27686_9_gram510_right := by decide +kernel

private def box27686_9_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram510_left.bind (run row27686Orientation.signs 32 0x84738173217387a191749783817387a1213098103210849381732173807387a12130981032109174978381732173807387a198402130321084938473817321738073437170313270))).map Grid.toRows)
private def box27686_9_gram511_run0 : Option (Grid 12) := box27686_9_gram511_run0Rows.map Grid.ofRows
private theorem box27686_9_gram511_run0_eq : (box27686_9_gram510_left.bind (run row27686Orientation.signs 32 0x84738173217387a191749783817387a1213098103210849381732173807387a12130981032109174978381732173807387a198402130321084938473817321738073437170313270)) = box27686_9_gram511_run0 := by decide +kernel

private def box27686_9_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram511_run0.bind (run row27686Orientation.signs 4 0x84738173217387a1))).map Grid.toRows)
private def box27686_9_gram511_run32 : Option (Grid 12) := box27686_9_gram511_run32Rows.map Grid.ofRows
private theorem box27686_9_gram511_run32_eq : (box27686_9_gram511_run0.bind (run row27686Orientation.signs 4 0x84738173217387a1)) = box27686_9_gram511_run32 := by decide +kernel

private theorem box27686_9_gram511_run : box27686_9_gram510_left.bind (run row27686Orientation.signs 36 0x84738173217387a191749783817387a1213098103210849381732173807387a12130981032109174978381732173807387a198402130321084938473817321738073437170313270) = box27686_9_gram511_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x84738173217387a191749783817387a1213098103210849381732173807387a12130981032109174978381732173807387a198402130321084938473817321738073437170313270 box27686_9_gram511_run0_eq (box27686_9_gram511_run32_eq)

private def box27686_9_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram511_run32 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram511_left : Option (Grid 12) := box27686_9_gram511_leftRows.map Grid.ofRows
private theorem box27686_9_gram511_left_eq : splitChild? row27686Orientation.signs box27686_9_gram511_run32 0 0 1 7 (-53542328021615) false = box27686_9_gram511_left := by decide +kernel

private def box27686_9_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram511_run32 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram511_right : Option (Grid 12) := box27686_9_gram511_rightRows.map Grid.ofRows
private theorem box27686_9_gram511_right_eq : splitChild? row27686Orientation.signs box27686_9_gram511_run32 0 0 1 7 (-53542328021615) true = box27686_9_gram511_right := by decide +kernel

private def box27686_9_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram511_left.bind (run row27686Orientation.signs 26 0x80a77094a0849783a083807387a18091a48184718741a3419031403191748493819397839173984387a1a4718471437187417031))).map Grid.toRows)
private def box27686_9_gram512_run0 : Option (Grid 12) := box27686_9_gram512_run0Rows.map Grid.ofRows
private theorem box27686_9_gram512_run0_eq : (box27686_9_gram511_left.bind (run row27686Orientation.signs 26 0x80a77094a0849783a083807387a18091a48184718741a3419031403191748493819397839173984387a1a4718471437187417031)) = box27686_9_gram512_run0 := by decide +kernel

private theorem box27686_9_gram512_run : box27686_9_gram511_left.bind (run row27686Orientation.signs 26 0x80a77094a0849783a083807387a18091a48184718741a3419031403191748493819397839173984387a1a4718471437187417031) = box27686_9_gram512_run0 :=
  box27686_9_gram512_run0_eq

def box27686_9_gram512 : Tree 12 := .close 26 0x80a77094a0849783a083807387a18091a48184718741a3419031403191748493819397839173984387a1a4718471437187417031
private theorem box27686_9_gram512_checked : box27686_9_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram511_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram512_run (by decide +kernel)

private def box27686_9_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram511_right.bind (run row27686Orientation.signs 32 0x6180816086b961a960a996b861a5a685a974917497838573807387a1809196718571874197319031a6218621984091402130321061a591749783a2738273817321738073a6537653635287a1847153718741903140312130632032108493a98384735273917381732173a073607287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_9_gram513_run0 : Option (Grid 12) := box27686_9_gram513_run0Rows.map Grid.ofRows
private theorem box27686_9_gram513_run0_eq : (box27686_9_gram511_right.bind (run row27686Orientation.signs 32 0x6180816086b961a960a996b861a5a685a974917497838573807387a1809196718571874197319031a6218621984091402130321061a591749783a2738273817321738073a6537653635287a1847153718741903140312130632032108493a98384735273917381732173a073607287a175a1a471a37153714371703121303210)) = box27686_9_gram513_run0 := by decide +kernel

private def box27686_9_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram513_run0.bind (run row27686Orientation.signs 32 0x6180816086b961a960a996b861a5a685a974917497838573807387a1809196718571874197319031a6218621984091402130321061a591749783a27382738173))).map Grid.toRows)
private def box27686_9_gram513_run32 : Option (Grid 12) := box27686_9_gram513_run32Rows.map Grid.ofRows
private theorem box27686_9_gram513_run32_eq : (box27686_9_gram513_run0.bind (run row27686Orientation.signs 32 0x6180816086b961a960a996b861a5a685a974917497838573807387a1809196718571874197319031a6218621984091402130321061a591749783a27382738173)) = box27686_9_gram513_run32 := by decide +kernel

private theorem box27686_9_gram513_run : box27686_9_gram511_right.bind (run row27686Orientation.signs 64 0x6180816086b961a960a996b861a5a685a974917497838573807387a1809196718571874197319031a6218621984091402130321061a591749783a2738273817321738073a6537653635287a1847153718741903140312130632032108493a98384735273917381732173a073607287a175a1a471a37153714371703121303210) = box27686_9_gram513_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x6180816086b961a960a996b861a5a685a974917497838573807387a1809196718571874197319031a6218621984091402130321061a591749783a2738273817321738073a6537653635287a1847153718741903140312130632032108493a98384735273917381732173a073607287a175a1a471a37153714371703121303210 box27686_9_gram513_run0_eq (box27686_9_gram513_run32_eq)

def box27686_9_gram513 : Tree 12 := .close 64 0x6180816086b961a960a996b861a5a685a974917497838573807387a1809196718571874197319031a6218621984091402130321061a591749783a2738273817321738073a6537653635287a1847153718741903140312130632032108493a98384735273917381732173a073607287a175a1a471a37153714371703121303210
private theorem box27686_9_gram513_checked : box27686_9_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram511_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram513_run (by decide +kernel)

def box27686_9_gram511 : Tree 12 := .split 36 0x84738173217387a191749783817387a1213098103210849381732173807387a12130981032109174978381732173807387a198402130321084938473817321738073437170313270 1 7 (-53542328021615) box27686_9_gram512 box27686_9_gram513
private theorem box27686_9_gram511_checked : box27686_9_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram510_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram511_run box27686_9_gram511_left_eq box27686_9_gram511_right_eq box27686_9_gram512_checked box27686_9_gram513_checked

private def box27686_9_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram510_right.bind (run row27686Orientation.signs 9 0x917391749783984084938473807343717031))).map Grid.toRows)
private def box27686_9_gram514_run0 : Option (Grid 12) := box27686_9_gram514_run0Rows.map Grid.ofRows
private theorem box27686_9_gram514_run0_eq : (box27686_9_gram510_right.bind (run row27686Orientation.signs 9 0x917391749783984084938473807343717031)) = box27686_9_gram514_run0 := by decide +kernel

private theorem box27686_9_gram514_run : box27686_9_gram510_right.bind (run row27686Orientation.signs 9 0x917391749783984084938473807343717031) = box27686_9_gram514_run0 :=
  box27686_9_gram514_run0_eq

private def box27686_9_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram514_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram514_left : Option (Grid 12) := box27686_9_gram514_leftRows.map Grid.ofRows
private theorem box27686_9_gram514_left_eq : splitChild? row27686Orientation.signs box27686_9_gram514_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram514_left := by decide +kernel

private def box27686_9_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram514_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram514_right : Option (Grid 12) := box27686_9_gram514_rightRows.map Grid.ofRows
private theorem box27686_9_gram514_right_eq : splitChild? row27686Orientation.signs box27686_9_gram514_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram514_right := by decide +kernel

private def box27686_9_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram514_left.bind (run row27686Orientation.signs 22 0x817487a184908193987391738073809187419731903140319174849397838473917387a19871437197317031))).map Grid.toRows)
private def box27686_9_gram515_run0 : Option (Grid 12) := box27686_9_gram515_run0Rows.map Grid.ofRows
private theorem box27686_9_gram515_run0_eq : (box27686_9_gram514_left.bind (run row27686Orientation.signs 22 0x817487a184908193987391738073809187419731903140319174849397838473917387a19871437197317031)) = box27686_9_gram515_run0 := by decide +kernel

private theorem box27686_9_gram515_run : box27686_9_gram514_left.bind (run row27686Orientation.signs 22 0x817487a184908193987391738073809187419731903140319174849397838473917387a19871437197317031) = box27686_9_gram515_run0 :=
  box27686_9_gram515_run0_eq

def box27686_9_gram515 : Tree 12 := .close 22 0x817487a184908193987391738073809187419731903140319174849397838473917387a19871437197317031
private theorem box27686_9_gram515_checked : box27686_9_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram514_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram515_run (by decide +kernel)

private def box27686_9_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram514_right.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a653635287a18471874190319140632032109174978352738173217387a153718741403184a032708493a9838173a0738073607287a175a19871a471a371437197317031))).map Grid.toRows)
private def box27686_9_gram516_run0 : Option (Grid 12) := box27686_9_gram516_run0Rows.map Grid.ofRows
private theorem box27686_9_gram516_run0_eq : (box27686_9_gram514_right.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a653635287a18471874190319140632032109174978352738173217387a153718741403184a032708493a9838173a0738073607287a175a19871a471a371437197317031)) = box27686_9_gram516_run0 := by decide +kernel

private def box27686_9_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram516_run0.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a6536352))).map Grid.toRows)
private def box27686_9_gram516_run32 : Option (Grid 12) := box27686_9_gram516_run32Rows.map Grid.ofRows
private theorem box27686_9_gram516_run32_eq : (box27686_9_gram516_run0.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a6536352)) = box27686_9_gram516_run32 := by decide +kernel

private def box27686_9_gram516_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram516_run32.bind (run row27686Orientation.signs 5 0x76327691967176519731))).map Grid.toRows)
private def box27686_9_gram516_run64 : Option (Grid 12) := box27686_9_gram516_run64Rows.map Grid.ofRows
private theorem box27686_9_gram516_run64_eq : (box27686_9_gram516_run32.bind (run row27686Orientation.signs 5 0x76327691967176519731)) = box27686_9_gram516_run64 := by decide +kernel

private theorem box27686_9_gram516_run : box27686_9_gram514_right.bind (run row27686Orientation.signs 69 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a653635287a18471874190319140632032109174978352738173217387a153718741403184a032708493a9838173a0738073607287a175a19871a471a371437197317031) = box27686_9_gram516_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a653635287a18471874190319140632032109174978352738173217387a153718741403184a032708493a9838173a0738073607287a175a19871a471a371437197317031 box27686_9_gram516_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a6536352 box27686_9_gram516_run32_eq (box27686_9_gram516_run64_eq))

def box27686_9_gram516 : Tree 12 := .close 69 0x763276919671765197317620321063b961a960a996b8b39861a5a685a974917497838573217387a18571874197319031a62186219840321061a5a27382739173817321738073a653635287a18471874190319140632032109174978352738173217387a153718741403184a032708493a9838173a0738073607287a175a19871a471a371437197317031
private theorem box27686_9_gram516_checked : box27686_9_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram514_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram516_run (by decide +kernel)

def box27686_9_gram514 : Tree 12 := .split 9 0x917391749783984084938473807343717031 1 7 (-53542328021615) box27686_9_gram515 box27686_9_gram516
private theorem box27686_9_gram514_checked : box27686_9_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram510_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram514_run box27686_9_gram514_left_eq box27686_9_gram514_right_eq box27686_9_gram515_checked box27686_9_gram516_checked

def box27686_9_gram510 : Tree 12 := .split 10 0x40319830807387a1437143a787a375a1a471a371 3 7 (49173824121917) box27686_9_gram511 box27686_9_gram514
private theorem box27686_9_gram510_checked : box27686_9_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram510_run box27686_9_gram510_left_eq box27686_9_gram510_right_eq box27686_9_gram511_checked box27686_9_gram514_checked

def box27686_9_gram508 : Tree 12 := .split 2 0x84717031 1 10 (88640651402743) box27686_9_gram509 box27686_9_gram510
private theorem box27686_9_gram508_checked : box27686_9_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram507_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram508_run box27686_9_gram508_left_eq box27686_9_gram508_right_eq box27686_9_gram509_checked box27686_9_gram510_checked

private def box27686_9_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram507_right.bind (run row27686Orientation.signs 16 0x321021303210213032102173213032102173537121303210217375a170312130))).map Grid.toRows)
private def box27686_9_gram517_run0 : Option (Grid 12) := box27686_9_gram517_run0Rows.map Grid.ofRows
private theorem box27686_9_gram517_run0_eq : (box27686_9_gram507_right.bind (run row27686Orientation.signs 16 0x321021303210213032102173213032102173537121303210217375a170312130)) = box27686_9_gram517_run0 := by decide +kernel

private theorem box27686_9_gram517_run : box27686_9_gram507_right.bind (run row27686Orientation.signs 16 0x321021303210213032102173213032102173537121303210217375a170312130) = box27686_9_gram517_run0 :=
  box27686_9_gram517_run0_eq

private def box27686_9_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram517_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram517_left : Option (Grid 12) := box27686_9_gram517_leftRows.map Grid.ofRows
private theorem box27686_9_gram517_left_eq : splitChild? row27686Orientation.signs box27686_9_gram517_run0 0 0 1 10 (88640651402743) false = box27686_9_gram517_left := by decide +kernel

private def box27686_9_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram517_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram517_right : Option (Grid 12) := box27686_9_gram517_rightRows.map Grid.ofRows
private theorem box27686_9_gram517_right_eq : splitChild? row27686Orientation.signs box27686_9_gram517_run0 0 0 1 10 (88640651402743) true = box27686_9_gram517_right := by decide +kernel

private def box27686_9_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram517_left.bind (run row27686Orientation.signs 9 0x87a15273817363725371765387a175a16320))).map Grid.toRows)
private def box27686_9_gram518_run0 : Option (Grid 12) := box27686_9_gram518_run0Rows.map Grid.ofRows
private theorem box27686_9_gram518_run0_eq : (box27686_9_gram517_left.bind (run row27686Orientation.signs 9 0x87a15273817363725371765387a175a16320)) = box27686_9_gram518_run0 := by decide +kernel

private theorem box27686_9_gram518_run : box27686_9_gram517_left.bind (run row27686Orientation.signs 9 0x87a15273817363725371765387a175a16320) = box27686_9_gram518_run0 :=
  box27686_9_gram518_run0_eq

private def box27686_9_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram518_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram518_left : Option (Grid 12) := box27686_9_gram518_leftRows.map Grid.ofRows
private theorem box27686_9_gram518_left_eq : splitChild? row27686Orientation.signs box27686_9_gram518_run0 0 0 3 7 (49173824121917) false = box27686_9_gram518_left := by decide +kernel

private def box27686_9_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram518_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram518_right : Option (Grid 12) := box27686_9_gram518_rightRows.map Grid.ofRows
private theorem box27686_9_gram518_right_eq : splitChild? row27686Orientation.signs box27686_9_gram518_run0 0 0 3 7 (49173824121917) true = box27686_9_gram518_right := by decide +kernel

private def box27686_9_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram518_left.bind (run row27686Orientation.signs 32 0x8562867182615261862176212130618761757632321063a8a685857382738173a6537653635287a186212130321061a58273527381732173a6536352a3715371))).map Grid.toRows)
private def box27686_9_gram519_run0 : Option (Grid 12) := box27686_9_gram519_run0Rows.map Grid.ofRows
private theorem box27686_9_gram519_run0_eq : (box27686_9_gram518_left.bind (run row27686Orientation.signs 32 0x8562867182615261862176212130618761757632321063a8a685857382738173a6537653635287a186212130321061a58273527381732173a6536352a3715371)) = box27686_9_gram519_run0 := by decide +kernel

private theorem box27686_9_gram519_run : box27686_9_gram518_left.bind (run row27686Orientation.signs 32 0x8562867182615261862176212130618761757632321063a8a685857382738173a6537653635287a186212130321061a58273527381732173a6536352a3715371) = box27686_9_gram519_run0 :=
  box27686_9_gram519_run0_eq

def box27686_9_gram519 : Tree 12 := .close 32 0x8562867182615261862176212130618761757632321063a8a685857382738173a6537653635287a186212130321061a58273527381732173a6536352a3715371
private theorem box27686_9_gram519_checked : box27686_9_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram518_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram519_run (by decide +kernel)

private def box27686_9_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram518_right.bind (run row27686Orientation.signs 32 0x856286718261526161876175817376326321321063a8a68561758573763287a18571a6218621213063a861a5a6858573a27382738173765387a18571a6218621321061a5a6212130321061a5a27382738173a653635287a121303210527381732173a371))).map Grid.toRows)
private def box27686_9_gram520_run0 : Option (Grid 12) := box27686_9_gram520_run0Rows.map Grid.ofRows
private theorem box27686_9_gram520_run0_eq : (box27686_9_gram518_right.bind (run row27686Orientation.signs 32 0x856286718261526161876175817376326321321063a8a68561758573763287a18571a6218621213063a861a5a6858573a27382738173765387a18571a6218621321061a5a6212130321061a5a27382738173a653635287a121303210527381732173a371)) = box27686_9_gram520_run0 := by decide +kernel

private def box27686_9_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram520_run0.bind (run row27686Orientation.signs 18 0x856286718261526161876175817376326321321063a8a68561758573763287a18571a621))).map Grid.toRows)
private def box27686_9_gram520_run32 : Option (Grid 12) := box27686_9_gram520_run32Rows.map Grid.ofRows
private theorem box27686_9_gram520_run32_eq : (box27686_9_gram520_run0.bind (run row27686Orientation.signs 18 0x856286718261526161876175817376326321321063a8a68561758573763287a18571a621)) = box27686_9_gram520_run32 := by decide +kernel

private theorem box27686_9_gram520_run : box27686_9_gram518_right.bind (run row27686Orientation.signs 50 0x856286718261526161876175817376326321321063a8a68561758573763287a18571a6218621213063a861a5a6858573a27382738173765387a18571a6218621321061a5a6212130321061a5a27382738173a653635287a121303210527381732173a371) = box27686_9_gram520_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x856286718261526161876175817376326321321063a8a68561758573763287a18571a6218621213063a861a5a6858573a27382738173765387a18571a6218621321061a5a6212130321061a5a27382738173a653635287a121303210527381732173a371 box27686_9_gram520_run0_eq (box27686_9_gram520_run32_eq)

def box27686_9_gram520 : Tree 12 := .close 50 0x856286718261526161876175817376326321321063a8a68561758573763287a18571a6218621213063a861a5a6858573a27382738173765387a18571a6218621321061a5a6212130321061a5a27382738173a653635287a121303210527381732173a371
private theorem box27686_9_gram520_checked : box27686_9_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram518_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram520_run (by decide +kernel)

def box27686_9_gram518 : Tree 12 := .split 9 0x87a15273817363725371765387a175a16320 3 7 (49173824121917) box27686_9_gram519 box27686_9_gram520
private theorem box27686_9_gram518_checked : box27686_9_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram517_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram518_run box27686_9_gram518_left_eq box27686_9_gram518_right_eq box27686_9_gram519_checked box27686_9_gram520_checked

private def box27686_9_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram517_right.bind (run row27686Orientation.signs 32 0x8273817387a1817387a186716175817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a58173765387a1a62161a58173a653635287a153716320a27352738173607287a175a1a371))).map Grid.toRows)
private def box27686_9_gram521_run0 : Option (Grid 12) := box27686_9_gram521_run0Rows.map Grid.ofRows
private theorem box27686_9_gram521_run0_eq : (box27686_9_gram517_right.bind (run row27686Orientation.signs 32 0x8273817387a1817387a186716175817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a58173765387a1a62161a58173a653635287a153716320a27352738173607287a175a1a371)) = box27686_9_gram521_run0 := by decide +kernel

private def box27686_9_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram521_run0.bind (run row27686Orientation.signs 9 0x8273817387a1817387a186716175817387a1))).map Grid.toRows)
private def box27686_9_gram521_run32 : Option (Grid 12) := box27686_9_gram521_run32Rows.map Grid.ofRows
private theorem box27686_9_gram521_run32_eq : (box27686_9_gram521_run0.bind (run row27686Orientation.signs 9 0x8273817387a1817387a186716175817387a1)) = box27686_9_gram521_run32 := by decide +kernel

private theorem box27686_9_gram521_run : box27686_9_gram517_right.bind (run row27686Orientation.signs 41 0x8273817387a1817387a186716175817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a58173765387a1a62161a58173a653635287a153716320a27352738173607287a175a1a371) = box27686_9_gram521_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8273817387a1817387a186716175817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a58173765387a1a62161a58173a653635287a153716320a27352738173607287a175a1a371 box27686_9_gram521_run0_eq (box27686_9_gram521_run32_eq)

private def box27686_9_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram521_run32 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram521_left : Option (Grid 12) := box27686_9_gram521_leftRows.map Grid.ofRows
private theorem box27686_9_gram521_left_eq : splitChild? row27686Orientation.signs box27686_9_gram521_run32 0 0 3 7 (49173824121917) false = box27686_9_gram521_left := by decide +kernel

private def box27686_9_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram521_run32 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram521_right : Option (Grid 12) := box27686_9_gram521_rightRows.map Grid.ofRows
private theorem box27686_9_gram521_right_eq : splitChild? row27686Orientation.signs box27686_9_gram521_run32 0 0 3 7 (49173824121917) true = box27686_9_gram521_right := by decide +kernel

private def box27686_9_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram521_left.bind (run row27686Orientation.signs 24 0x216552a3a273a3826182826161a5a273827352738173a382873287a186718261a62121303210a27381732173a3715371))).map Grid.toRows)
private def box27686_9_gram522_run0 : Option (Grid 12) := box27686_9_gram522_run0Rows.map Grid.ofRows
private theorem box27686_9_gram522_run0_eq : (box27686_9_gram521_left.bind (run row27686Orientation.signs 24 0x216552a3a273a3826182826161a5a273827352738173a382873287a186718261a62121303210a27381732173a3715371)) = box27686_9_gram522_run0 := by decide +kernel

private theorem box27686_9_gram522_run : box27686_9_gram521_left.bind (run row27686Orientation.signs 24 0x216552a3a273a3826182826161a5a273827352738173a382873287a186718261a62121303210a27381732173a3715371) = box27686_9_gram522_run0 :=
  box27686_9_gram522_run0_eq

def box27686_9_gram522 : Tree 12 := .close 24 0x216552a3a273a3826182826161a5a273827352738173a382873287a186718261a62121303210a27381732173a3715371
private theorem box27686_9_gram522_checked : box27686_9_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram522_run (by decide +kernel)

private def box27686_9_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram521_right.bind (run row27686Orientation.signs 32 0x21766175716575a37683a38261826372763287a17681826132106387618761a5a27382738173a38263728732763287a1768163718261a6212130321063a861a5a6858573a27382738173a382873287a186718261a62176212130321061a5a27382738173873287a18261a62121303210a273827381732173873287a1a3718261))).map Grid.toRows)
private def box27686_9_gram523_run0 : Option (Grid 12) := box27686_9_gram523_run0Rows.map Grid.ofRows
private theorem box27686_9_gram523_run0_eq : (box27686_9_gram521_right.bind (run row27686Orientation.signs 32 0x21766175716575a37683a38261826372763287a17681826132106387618761a5a27382738173a38263728732763287a1768163718261a6212130321063a861a5a6858573a27382738173a382873287a186718261a62176212130321061a5a27382738173873287a18261a62121303210a273827381732173873287a1a3718261)) = box27686_9_gram523_run0 := by decide +kernel

private def box27686_9_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram523_run0.bind (run row27686Orientation.signs 32 0x21766175716575a37683a38261826372763287a17681826132106387618761a5a27382738173a38263728732763287a1768163718261a6212130321063a861a5))).map Grid.toRows)
private def box27686_9_gram523_run32 : Option (Grid 12) := box27686_9_gram523_run32Rows.map Grid.ofRows
private theorem box27686_9_gram523_run32_eq : (box27686_9_gram523_run0.bind (run row27686Orientation.signs 32 0x21766175716575a37683a38261826372763287a17681826132106387618761a5a27382738173a38263728732763287a1768163718261a6212130321063a861a5)) = box27686_9_gram523_run32 := by decide +kernel

private theorem box27686_9_gram523_run : box27686_9_gram521_right.bind (run row27686Orientation.signs 64 0x21766175716575a37683a38261826372763287a17681826132106387618761a5a27382738173a38263728732763287a1768163718261a6212130321063a861a5a6858573a27382738173a382873287a186718261a62176212130321061a5a27382738173873287a18261a62121303210a273827381732173873287a1a3718261) = box27686_9_gram523_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x21766175716575a37683a38261826372763287a17681826132106387618761a5a27382738173a38263728732763287a1768163718261a6212130321063a861a5a6858573a27382738173a382873287a186718261a62176212130321061a5a27382738173873287a18261a62121303210a273827381732173873287a1a3718261 box27686_9_gram523_run0_eq (box27686_9_gram523_run32_eq)

def box27686_9_gram523 : Tree 12 := .close 64 0x21766175716575a37683a38261826372763287a17681826132106387618761a5a27382738173a38263728732763287a1768163718261a6212130321063a861a5a6858573a27382738173a382873287a186718261a62176212130321061a5a27382738173873287a18261a62121303210a273827381732173873287a1a3718261
private theorem box27686_9_gram523_checked : box27686_9_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram521_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram523_run (by decide +kernel)

def box27686_9_gram521 : Tree 12 := .split 41 0x8273817387a1817387a186716175817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a58173765387a1a62161a58173a653635287a153716320a27352738173607287a175a1a371 3 7 (49173824121917) box27686_9_gram522 box27686_9_gram523
private theorem box27686_9_gram521_checked : box27686_9_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram521_run box27686_9_gram521_left_eq box27686_9_gram521_right_eq box27686_9_gram522_checked box27686_9_gram523_checked

def box27686_9_gram517 : Tree 12 := .split 16 0x321021303210213032102173213032102173537121303210217375a170312130 1 10 (88640651402743) box27686_9_gram518 box27686_9_gram521
private theorem box27686_9_gram517_checked : box27686_9_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram507_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram517_run box27686_9_gram517_left_eq box27686_9_gram517_right_eq box27686_9_gram518_checked box27686_9_gram521_checked

def box27686_9_gram507 : Tree 12 := .split 2 0x32707031 1 7 (-41842886894571) box27686_9_gram508 box27686_9_gram517
theorem box27686_9_gram507_checked : box27686_9_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram507_run box27686_9_gram507_left_eq box27686_9_gram507_right_eq box27686_9_gram508_checked box27686_9_gram517_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
