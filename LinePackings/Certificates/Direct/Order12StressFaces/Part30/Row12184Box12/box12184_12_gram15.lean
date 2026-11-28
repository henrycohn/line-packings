module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_12_gram15_run : box12184_12_gram14_left.bind (run row12184Orientation.signs 0 0x0) = box12184_12_gram14_left :=
  run_from_zero row12184Orientation.signs 0 box12184_12_gram14_left

private def box12184_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram14_left 0 0 0 5 (163089952817594) false).map Grid.toRows)
private def box12184_12_gram15_left : Option (Grid 12) := box12184_12_gram15_leftRows.map Grid.ofRows
private theorem box12184_12_gram15_left_eq : splitChild? row12184Orientation.signs box12184_12_gram14_left 0 0 0 5 (163089952817594) false = box12184_12_gram15_left := by decide +kernel

private def box12184_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram14_left 0 0 0 5 (163089952817594) true).map Grid.toRows)
private def box12184_12_gram15_right : Option (Grid 12) := box12184_12_gram15_rightRows.map Grid.ofRows
private theorem box12184_12_gram15_right_eq : splitChild? row12184Orientation.signs box12184_12_gram14_left 0 0 0 5 (163089952817594) true = box12184_12_gram15_right := by decide +kernel

private theorem box12184_12_gram16_run : box12184_12_gram15_left.bind (run row12184Orientation.signs 0 0x0) = box12184_12_gram15_left :=
  run_from_zero row12184Orientation.signs 0 box12184_12_gram15_left

private def box12184_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram15_left 0 0 0 7 (75137100611486) false).map Grid.toRows)
private def box12184_12_gram16_left : Option (Grid 12) := box12184_12_gram16_leftRows.map Grid.ofRows
private theorem box12184_12_gram16_left_eq : splitChild? row12184Orientation.signs box12184_12_gram15_left 0 0 0 7 (75137100611486) false = box12184_12_gram16_left := by decide +kernel

private def box12184_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram15_left 0 0 0 7 (75137100611486) true).map Grid.toRows)
private def box12184_12_gram16_right : Option (Grid 12) := box12184_12_gram16_rightRows.map Grid.ofRows
private theorem box12184_12_gram16_right_eq : splitChild? row12184Orientation.signs box12184_12_gram15_left 0 0 0 7 (75137100611486) true = box12184_12_gram16_right := by decide +kernel

private def box12184_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram16_left.bind (run row12184Orientation.signs 7 0x8570875085b785a787a585708730))).map Grid.toRows)
private def box12184_12_gram17_run0 : Option (Grid 12) := box12184_12_gram17_run0Rows.map Grid.ofRows
private theorem box12184_12_gram17_run0_eq : (box12184_12_gram16_left.bind (run row12184Orientation.signs 7 0x8570875085b785a787a585708730)) = box12184_12_gram17_run0 := by decide +kernel

private theorem box12184_12_gram17_run : box12184_12_gram16_left.bind (run row12184Orientation.signs 7 0x8570875085b785a787a585708730) = box12184_12_gram17_run0 :=
  box12184_12_gram17_run0_eq

def box12184_12_gram17 : Tree 12 := .close 7 0x8570875085b785a787a585708730
private theorem box12184_12_gram17_checked : box12184_12_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram17_run (by decide +kernel)

private def box12184_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram16_right.bind (run row12184Orientation.signs 1 0x2170))).map Grid.toRows)
private def box12184_12_gram18_run0 : Option (Grid 12) := box12184_12_gram18_run0Rows.map Grid.ofRows
private theorem box12184_12_gram18_run0_eq : (box12184_12_gram16_right.bind (run row12184Orientation.signs 1 0x2170)) = box12184_12_gram18_run0 := by decide +kernel

private theorem box12184_12_gram18_run : box12184_12_gram16_right.bind (run row12184Orientation.signs 1 0x2170) = box12184_12_gram18_run0 :=
  box12184_12_gram18_run0_eq

private def box12184_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram18_run0 0 0 0 5 (140339654262071) false).map Grid.toRows)
private def box12184_12_gram18_left : Option (Grid 12) := box12184_12_gram18_leftRows.map Grid.ofRows
private theorem box12184_12_gram18_left_eq : splitChild? row12184Orientation.signs box12184_12_gram18_run0 0 0 0 5 (140339654262071) false = box12184_12_gram18_left := by decide +kernel

private def box12184_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram18_run0 0 0 0 5 (140339654262071) true).map Grid.toRows)
private def box12184_12_gram18_right : Option (Grid 12) := box12184_12_gram18_rightRows.map Grid.ofRows
private theorem box12184_12_gram18_right_eq : splitChild? row12184Orientation.signs box12184_12_gram18_run0 0 0 0 5 (140339654262071) true = box12184_12_gram18_right := by decide +kernel

private def box12184_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram18_left.bind (run row12184Orientation.signs 4 0x7530531051705120))).map Grid.toRows)
private def box12184_12_gram19_run0 : Option (Grid 12) := box12184_12_gram19_run0Rows.map Grid.ofRows
private theorem box12184_12_gram19_run0_eq : (box12184_12_gram18_left.bind (run row12184Orientation.signs 4 0x7530531051705120)) = box12184_12_gram19_run0 := by decide +kernel

private theorem box12184_12_gram19_run : box12184_12_gram18_left.bind (run row12184Orientation.signs 4 0x7530531051705120) = box12184_12_gram19_run0 :=
  box12184_12_gram19_run0_eq

def box12184_12_gram19 : Tree 12 := .close 4 0x7530531051705120
private theorem box12184_12_gram19_checked : box12184_12_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram19_run (by decide +kernel)

private def box12184_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram18_right.bind (run row12184Orientation.signs 18 0x8073875085b787b08730b0757083b073807387b0b387b075708387b0b075b0a5a075a052))).map Grid.toRows)
private def box12184_12_gram20_run0 : Option (Grid 12) := box12184_12_gram20_run0Rows.map Grid.ofRows
private theorem box12184_12_gram20_run0_eq : (box12184_12_gram18_right.bind (run row12184Orientation.signs 18 0x8073875085b787b08730b0757083b073807387b0b387b075708387b0b075b0a5a075a052)) = box12184_12_gram20_run0 := by decide +kernel

private theorem box12184_12_gram20_run : box12184_12_gram18_right.bind (run row12184Orientation.signs 18 0x8073875085b787b08730b0757083b073807387b0b387b075708387b0b075b0a5a075a052) = box12184_12_gram20_run0 :=
  box12184_12_gram20_run0_eq

def box12184_12_gram20 : Tree 12 := .close 18 0x8073875085b787b08730b0757083b073807387b0b387b075708387b0b075b0a5a075a052
private theorem box12184_12_gram20_checked : box12184_12_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram20_run (by decide +kernel)

def box12184_12_gram18 : Tree 12 := .split 1 0x2170 0 5 (140339654262071) box12184_12_gram19 box12184_12_gram20
private theorem box12184_12_gram18_checked : box12184_12_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram18_run box12184_12_gram18_left_eq box12184_12_gram18_right_eq box12184_12_gram19_checked box12184_12_gram20_checked

def box12184_12_gram16 : Tree 12 := .split 0 0x0 0 7 (75137100611486) box12184_12_gram17 box12184_12_gram18
private theorem box12184_12_gram16_checked : box12184_12_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram16_run box12184_12_gram16_left_eq box12184_12_gram16_right_eq box12184_12_gram17_checked box12184_12_gram18_checked

private def box12184_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram15_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
private def box12184_12_gram21_run0 : Option (Grid 12) := box12184_12_gram21_run0Rows.map Grid.ofRows
private theorem box12184_12_gram21_run0_eq : (box12184_12_gram15_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_12_gram21_run0 := by decide +kernel

private theorem box12184_12_gram21_run : box12184_12_gram15_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_12_gram21_run0 :=
  box12184_12_gram21_run0_eq

private def box12184_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram21_run0 0 0 0 7 (75137100611486) false).map Grid.toRows)
private def box12184_12_gram21_left : Option (Grid 12) := box12184_12_gram21_leftRows.map Grid.ofRows
private theorem box12184_12_gram21_left_eq : splitChild? row12184Orientation.signs box12184_12_gram21_run0 0 0 0 7 (75137100611486) false = box12184_12_gram21_left := by decide +kernel

private def box12184_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram21_run0 0 0 0 7 (75137100611486) true).map Grid.toRows)
private def box12184_12_gram21_right : Option (Grid 12) := box12184_12_gram21_rightRows.map Grid.ofRows
private theorem box12184_12_gram21_right_eq : splitChild? row12184Orientation.signs box12184_12_gram21_run0 0 0 0 7 (75137100611486) true = box12184_12_gram21_right := by decide +kernel

private def box12184_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram21_left.bind (run row12184Orientation.signs 32 0x20755072705272507230321050727052725072302130321050727052327072507230213032105072327072507230213032105072327072502130507232707250723032105072723021303210213032102130321032702170))).map Grid.toRows)
private def box12184_12_gram22_run0 : Option (Grid 12) := box12184_12_gram22_run0Rows.map Grid.ofRows
private theorem box12184_12_gram22_run0_eq : (box12184_12_gram21_left.bind (run row12184Orientation.signs 32 0x20755072705272507230321050727052725072302130321050727052327072507230213032105072327072507230213032105072327072502130507232707250723032105072723021303210213032102130321032702170)) = box12184_12_gram22_run0 := by decide +kernel

private def box12184_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram22_run0.bind (run row12184Orientation.signs 12 0x207550727052725072303210507270527250723021303210))).map Grid.toRows)
private def box12184_12_gram22_run32 : Option (Grid 12) := box12184_12_gram22_run32Rows.map Grid.ofRows
private theorem box12184_12_gram22_run32_eq : (box12184_12_gram22_run0.bind (run row12184Orientation.signs 12 0x207550727052725072303210507270527250723021303210)) = box12184_12_gram22_run32 := by decide +kernel

private theorem box12184_12_gram22_run : box12184_12_gram21_left.bind (run row12184Orientation.signs 44 0x20755072705272507230321050727052725072302130321050727052327072507230213032105072327072507230213032105072327072502130507232707250723032105072723021303210213032102130321032702170) = box12184_12_gram22_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0x20755072705272507230321050727052725072302130321050727052327072507230213032105072327072507230213032105072327072502130507232707250723032105072723021303210213032102130321032702170 box12184_12_gram22_run0_eq (box12184_12_gram22_run32_eq)

def box12184_12_gram22 : Tree 12 := .close 44 0x20755072705272507230321050727052725072302130321050727052327072507230213032105072327072507230213032105072327072502130507232707250723032105072723021303210213032102130321032702170
private theorem box12184_12_gram22_checked : box12184_12_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram22_run (by decide +kernel)

private def box12184_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram21_right.bind (run row12184Orientation.signs 2 0x32102170))).map Grid.toRows)
private def box12184_12_gram23_run0 : Option (Grid 12) := box12184_12_gram23_run0Rows.map Grid.ofRows
private theorem box12184_12_gram23_run0_eq : (box12184_12_gram21_right.bind (run row12184Orientation.signs 2 0x32102170)) = box12184_12_gram23_run0 := by decide +kernel

private theorem box12184_12_gram23_run : box12184_12_gram21_right.bind (run row12184Orientation.signs 2 0x32102170) = box12184_12_gram23_run0 :=
  box12184_12_gram23_run0_eq

private def box12184_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram23_run0 0 0 0 5 (185840251373117) false).map Grid.toRows)
private def box12184_12_gram23_left : Option (Grid 12) := box12184_12_gram23_leftRows.map Grid.ofRows
private theorem box12184_12_gram23_left_eq : splitChild? row12184Orientation.signs box12184_12_gram23_run0 0 0 0 5 (185840251373117) false = box12184_12_gram23_left := by decide +kernel

private def box12184_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram23_run0 0 0 0 5 (185840251373117) true).map Grid.toRows)
private def box12184_12_gram23_right : Option (Grid 12) := box12184_12_gram23_rightRows.map Grid.ofRows
private theorem box12184_12_gram23_right_eq : splitChild? row12184Orientation.signs box12184_12_gram23_run0 0 0 0 5 (185840251373117) true = box12184_12_gram23_right := by decide +kernel

private def box12184_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram23_left.bind (run row12184Orientation.signs 2 0xb0a5a075))).map Grid.toRows)
private def box12184_12_gram24_run0 : Option (Grid 12) := box12184_12_gram24_run0Rows.map Grid.ofRows
private theorem box12184_12_gram24_run0_eq : (box12184_12_gram23_left.bind (run row12184Orientation.signs 2 0xb0a5a075)) = box12184_12_gram24_run0 := by decide +kernel

private theorem box12184_12_gram24_run : box12184_12_gram23_left.bind (run row12184Orientation.signs 2 0xb0a5a075) = box12184_12_gram24_run0 :=
  box12184_12_gram24_run0_eq

private def box12184_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram24_run0 0 0 0 7 (97379342164345) false).map Grid.toRows)
private def box12184_12_gram24_left : Option (Grid 12) := box12184_12_gram24_leftRows.map Grid.ofRows
private theorem box12184_12_gram24_left_eq : splitChild? row12184Orientation.signs box12184_12_gram24_run0 0 0 0 7 (97379342164345) false = box12184_12_gram24_left := by decide +kernel

private def box12184_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram24_run0 0 0 0 7 (97379342164345) true).map Grid.toRows)
private def box12184_12_gram24_right : Option (Grid 12) := box12184_12_gram24_rightRows.map Grid.ofRows
private theorem box12184_12_gram24_right_eq : splitChild? row12184Orientation.signs box12184_12_gram24_run0 0 0 0 7 (97379342164345) true = box12184_12_gram24_right := by decide +kernel

private def box12184_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram24_left.bind (run row12184Orientation.signs 3 0x807387b0b075))).map Grid.toRows)
private def box12184_12_gram25_run0 : Option (Grid 12) := box12184_12_gram25_run0Rows.map Grid.ofRows
private theorem box12184_12_gram25_run0_eq : (box12184_12_gram24_left.bind (run row12184Orientation.signs 3 0x807387b0b075)) = box12184_12_gram25_run0 := by decide +kernel

private theorem box12184_12_gram25_run : box12184_12_gram24_left.bind (run row12184Orientation.signs 3 0x807387b0b075) = box12184_12_gram25_run0 :=
  box12184_12_gram25_run0_eq

def box12184_12_gram25 : Tree 12 := .close 3 0x807387b0b075
private theorem box12184_12_gram25_checked : box12184_12_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram25_run (by decide +kernel)

private def box12184_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram24_right.bind (run row12184Orientation.signs 22 0xb18340b140a1a1b7b375b183b073b37081b7b3a5b175b075537061205310b1a5b0a5a175a075817051707130))).map Grid.toRows)
private def box12184_12_gram26_run0 : Option (Grid 12) := box12184_12_gram26_run0Rows.map Grid.ofRows
private theorem box12184_12_gram26_run0_eq : (box12184_12_gram24_right.bind (run row12184Orientation.signs 22 0xb18340b140a1a1b7b375b183b073b37081b7b3a5b175b075537061205310b1a5b0a5a175a075817051707130)) = box12184_12_gram26_run0 := by decide +kernel

private theorem box12184_12_gram26_run : box12184_12_gram24_right.bind (run row12184Orientation.signs 22 0xb18340b140a1a1b7b375b183b073b37081b7b3a5b175b075537061205310b1a5b0a5a175a075817051707130) = box12184_12_gram26_run0 :=
  box12184_12_gram26_run0_eq

private def box12184_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram26_run0 0 0 0 5 (174465102095355) false).map Grid.toRows)
private def box12184_12_gram26_left : Option (Grid 12) := box12184_12_gram26_leftRows.map Grid.ofRows
private theorem box12184_12_gram26_left_eq : splitChild? row12184Orientation.signs box12184_12_gram26_run0 0 0 0 5 (174465102095355) false = box12184_12_gram26_left := by decide +kernel

private def box12184_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram26_run0 0 0 0 5 (174465102095355) true).map Grid.toRows)
private def box12184_12_gram26_right : Option (Grid 12) := box12184_12_gram26_rightRows.map Grid.ofRows
private theorem box12184_12_gram26_right_eq : splitChild? row12184Orientation.signs box12184_12_gram26_run0 0 0 0 5 (174465102095355) true = box12184_12_gram26_right := by decide +kernel

private def box12184_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram26_left.bind (run row12184Orientation.signs 32 0xb640649886a78496a675b073607240b1a6717251652187b084b064b086706170517021708730713086b9a1b751b740b6b986b07561b460b461a4b1837083807340b1a67187b086b064b0a675b375b175b0756172607272515370517021707250))).map Grid.toRows)
private def box12184_12_gram27_run0 : Option (Grid 12) := box12184_12_gram27_run0Rows.map Grid.ofRows
private theorem box12184_12_gram27_run0_eq : (box12184_12_gram26_left.bind (run row12184Orientation.signs 32 0xb640649886a78496a675b073607240b1a6717251652187b084b064b086706170517021708730713086b9a1b751b740b6b986b07561b460b461a4b1837083807340b1a67187b086b064b0a675b375b175b0756172607272515370517021707250)) = box12184_12_gram27_run0 := by decide +kernel

private def box12184_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram27_run0.bind (run row12184Orientation.signs 16 0xb640649886a78496a675b073607240b1a6717251652187b084b064b086706170))).map Grid.toRows)
private def box12184_12_gram27_run32 : Option (Grid 12) := box12184_12_gram27_run32Rows.map Grid.ofRows
private theorem box12184_12_gram27_run32_eq : (box12184_12_gram27_run0.bind (run row12184Orientation.signs 16 0xb640649886a78496a675b073607240b1a6717251652187b084b064b086706170)) = box12184_12_gram27_run32 := by decide +kernel

private theorem box12184_12_gram27_run : box12184_12_gram26_left.bind (run row12184Orientation.signs 48 0xb640649886a78496a675b073607240b1a6717251652187b084b064b086706170517021708730713086b9a1b751b740b6b986b07561b460b461a4b1837083807340b1a67187b086b064b0a675b375b175b0756172607272515370517021707250) = box12184_12_gram27_run32 :=
  run_from_eq row12184Orientation.signs 32 16 0xb640649886a78496a675b073607240b1a6717251652187b084b064b086706170517021708730713086b9a1b751b740b6b986b07561b460b461a4b1837083807340b1a67187b086b064b0a675b375b175b0756172607272515370517021707250 box12184_12_gram27_run0_eq (box12184_12_gram27_run32_eq)

def box12184_12_gram27 : Tree 12 := .close 48 0xb640649886a78496a675b073607240b1a6717251652187b084b064b086706170517021708730713086b9a1b751b740b6b986b07561b460b461a4b1837083807340b1a67187b086b064b0a675b375b175b0756172607272515370517021707250
private theorem box12184_12_gram27_checked : box12184_12_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram27_run (by decide +kernel)

private def box12184_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram26_right.bind (run row12184Orientation.signs 2 0xb0755120))).map Grid.toRows)
private def box12184_12_gram28_run0 : Option (Grid 12) := box12184_12_gram28_run0Rows.map Grid.ofRows
private theorem box12184_12_gram28_run0_eq : (box12184_12_gram26_right.bind (run row12184Orientation.signs 2 0xb0755120)) = box12184_12_gram28_run0 := by decide +kernel

private theorem box12184_12_gram28_run : box12184_12_gram26_right.bind (run row12184Orientation.signs 2 0xb0755120) = box12184_12_gram28_run0 :=
  box12184_12_gram28_run0_eq

private def box12184_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram28_run0 0 0 0 7 (108500462940774) false).map Grid.toRows)
private def box12184_12_gram28_left : Option (Grid 12) := box12184_12_gram28_leftRows.map Grid.ofRows
private theorem box12184_12_gram28_left_eq : splitChild? row12184Orientation.signs box12184_12_gram28_run0 0 0 0 7 (108500462940774) false = box12184_12_gram28_left := by decide +kernel

private def box12184_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram28_run0 0 0 0 7 (108500462940774) true).map Grid.toRows)
private def box12184_12_gram28_right : Option (Grid 12) := box12184_12_gram28_rightRows.map Grid.ofRows
private theorem box12184_12_gram28_right_eq : splitChild? row12184Orientation.signs box12184_12_gram28_run0 0 0 0 7 (108500462940774) true = box12184_12_gram28_right := by decide +kernel

private def box12184_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram28_left.bind (run row12184Orientation.signs 21 0x6498849664b084a086708730a8b740b6b075a07560b48073607240b1725187b051702170725087307130))).map Grid.toRows)
private def box12184_12_gram29_run0 : Option (Grid 12) := box12184_12_gram29_run0Rows.map Grid.ofRows
private theorem box12184_12_gram29_run0_eq : (box12184_12_gram28_left.bind (run row12184Orientation.signs 21 0x6498849664b084a086708730a8b740b6b075a07560b48073607240b1725187b051702170725087307130)) = box12184_12_gram29_run0 := by decide +kernel

private theorem box12184_12_gram29_run : box12184_12_gram28_left.bind (run row12184Orientation.signs 21 0x6498849664b084a086708730a8b740b6b075a07560b48073607240b1725187b051702170725087307130) = box12184_12_gram29_run0 :=
  box12184_12_gram29_run0_eq

def box12184_12_gram29 : Tree 12 := .close 21 0x6498849664b084a086708730a8b740b6b075a07560b48073607240b1725187b051702170725087307130
private theorem box12184_12_gram29_checked : box12184_12_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram29_run (by decide +kernel)

private def box12184_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram28_right.bind (run row12184Orientation.signs 32 0x217661a464b021706498b6a786a78496a6757261652184b064b0867061702170873086b9a1b740b6b98661b460b461a4b183807340a187b0a6b086b064b0a1b7a675b375b075a0756072725153705170217072507130))).map Grid.toRows)
private def box12184_12_gram30_run0 : Option (Grid 12) := box12184_12_gram30_run0Rows.map Grid.ofRows
private theorem box12184_12_gram30_run0_eq : (box12184_12_gram28_right.bind (run row12184Orientation.signs 32 0x217661a464b021706498b6a786a78496a6757261652184b064b0867061702170873086b9a1b740b6b98661b460b461a4b183807340a187b0a6b086b064b0a1b7a675b375b075a0756072725153705170217072507130)) = box12184_12_gram30_run0 := by decide +kernel

private def box12184_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram30_run0.bind (run row12184Orientation.signs 11 0x217661a464b021706498b6a786a78496a67572616521))).map Grid.toRows)
private def box12184_12_gram30_run32 : Option (Grid 12) := box12184_12_gram30_run32Rows.map Grid.ofRows
private theorem box12184_12_gram30_run32_eq : (box12184_12_gram30_run0.bind (run row12184Orientation.signs 11 0x217661a464b021706498b6a786a78496a67572616521)) = box12184_12_gram30_run32 := by decide +kernel

private theorem box12184_12_gram30_run : box12184_12_gram28_right.bind (run row12184Orientation.signs 43 0x217661a464b021706498b6a786a78496a6757261652184b064b0867061702170873086b9a1b740b6b98661b460b461a4b183807340a187b0a6b086b064b0a1b7a675b375b075a0756072725153705170217072507130) = box12184_12_gram30_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x217661a464b021706498b6a786a78496a6757261652184b064b0867061702170873086b9a1b740b6b98661b460b461a4b183807340a187b0a6b086b064b0a1b7a675b375b075a0756072725153705170217072507130 box12184_12_gram30_run0_eq (box12184_12_gram30_run32_eq)

def box12184_12_gram30 : Tree 12 := .close 43 0x217661a464b021706498b6a786a78496a6757261652184b064b0867061702170873086b9a1b740b6b98661b460b461a4b183807340a187b0a6b086b064b0a1b7a675b375b075a0756072725153705170217072507130
private theorem box12184_12_gram30_checked : box12184_12_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram30_run (by decide +kernel)

def box12184_12_gram28 : Tree 12 := .split 2 0xb0755120 0 7 (108500462940774) box12184_12_gram29 box12184_12_gram30
private theorem box12184_12_gram28_checked : box12184_12_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram28_run box12184_12_gram28_left_eq box12184_12_gram28_right_eq box12184_12_gram29_checked box12184_12_gram30_checked

def box12184_12_gram26 : Tree 12 := .split 22 0xb18340b140a1a1b7b375b183b073b37081b7b3a5b175b075537061205310b1a5b0a5a175a075817051707130 0 5 (174465102095355) box12184_12_gram27 box12184_12_gram28
private theorem box12184_12_gram26_checked : box12184_12_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram26_run box12184_12_gram26_left_eq box12184_12_gram26_right_eq box12184_12_gram27_checked box12184_12_gram28_checked

def box12184_12_gram24 : Tree 12 := .split 2 0xb0a5a075 0 7 (97379342164345) box12184_12_gram25 box12184_12_gram26
private theorem box12184_12_gram24_checked : box12184_12_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram24_run box12184_12_gram24_left_eq box12184_12_gram24_right_eq box12184_12_gram25_checked box12184_12_gram26_checked

private def box12184_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram23_right.bind (run row12184Orientation.signs 2 0x61205120))).map Grid.toRows)
private def box12184_12_gram31_run0 : Option (Grid 12) := box12184_12_gram31_run0Rows.map Grid.ofRows
private theorem box12184_12_gram31_run0_eq : (box12184_12_gram23_right.bind (run row12184Orientation.signs 2 0x61205120)) = box12184_12_gram31_run0 := by decide +kernel

private theorem box12184_12_gram31_run : box12184_12_gram23_right.bind (run row12184Orientation.signs 2 0x61205120) = box12184_12_gram31_run0 :=
  box12184_12_gram31_run0_eq

private def box12184_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram31_run0 0 0 0 7 (97379342164345) false).map Grid.toRows)
private def box12184_12_gram31_left : Option (Grid 12) := box12184_12_gram31_leftRows.map Grid.ofRows
private theorem box12184_12_gram31_left_eq : splitChild? row12184Orientation.signs box12184_12_gram31_run0 0 0 0 7 (97379342164345) false = box12184_12_gram31_left := by decide +kernel

private def box12184_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram31_run0 0 0 0 7 (97379342164345) true).map Grid.toRows)
private def box12184_12_gram31_right : Option (Grid 12) := box12184_12_gram31_rightRows.map Grid.ofRows
private theorem box12184_12_gram31_right_eq : splitChild? row12184Orientation.signs box12184_12_gram31_run0 0 0 0 7 (97379342164345) true = box12184_12_gram31_right := by decide +kernel

private def box12184_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram31_left.bind (run row12184Orientation.signs 32 0x72303210637254a14371217072303210a1b7b3a5b0a56375b175a075a052a2513270217072303210b1a5a1757251537051702170723053205120321032702170725072307130))).map Grid.toRows)
private def box12184_12_gram32_run0 : Option (Grid 12) := box12184_12_gram32_run0Rows.map Grid.ofRows
private theorem box12184_12_gram32_run0_eq : (box12184_12_gram31_left.bind (run row12184Orientation.signs 32 0x72303210637254a14371217072303210a1b7b3a5b0a56375b175a075a052a2513270217072303210b1a5a1757251537051702170723053205120321032702170725072307130)) = box12184_12_gram32_run0 := by decide +kernel

private def box12184_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram32_run0.bind (run row12184Orientation.signs 3 0x723032106372))).map Grid.toRows)
private def box12184_12_gram32_run32 : Option (Grid 12) := box12184_12_gram32_run32Rows.map Grid.ofRows
private theorem box12184_12_gram32_run32_eq : (box12184_12_gram32_run0.bind (run row12184Orientation.signs 3 0x723032106372)) = box12184_12_gram32_run32 := by decide +kernel

private theorem box12184_12_gram32_run : box12184_12_gram31_left.bind (run row12184Orientation.signs 35 0x72303210637254a14371217072303210a1b7b3a5b0a56375b175a075a052a2513270217072303210b1a5a1757251537051702170723053205120321032702170725072307130) = box12184_12_gram32_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0x72303210637254a14371217072303210a1b7b3a5b0a56375b175a075a052a2513270217072303210b1a5a1757251537051702170723053205120321032702170725072307130 box12184_12_gram32_run0_eq (box12184_12_gram32_run32_eq)

private def box12184_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram32_run32 0 0 0 5 (197215400650878) false).map Grid.toRows)
private def box12184_12_gram32_left : Option (Grid 12) := box12184_12_gram32_leftRows.map Grid.ofRows
private theorem box12184_12_gram32_left_eq : splitChild? row12184Orientation.signs box12184_12_gram32_run32 0 0 0 5 (197215400650878) false = box12184_12_gram32_left := by decide +kernel

private def box12184_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram32_run32 0 0 0 5 (197215400650878) true).map Grid.toRows)
private def box12184_12_gram32_right : Option (Grid 12) := box12184_12_gram32_rightRows.map Grid.ofRows
private theorem box12184_12_gram32_right_eq : splitChild? row12184Orientation.signs box12184_12_gram32_run32 0 0 0 5 (197215400650878) true = box12184_12_gram32_right := by decide +kernel

private def box12184_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram32_left.bind (run row12184Orientation.signs 6 0x807387b0b075708387b0b075))).map Grid.toRows)
private def box12184_12_gram33_run0 : Option (Grid 12) := box12184_12_gram33_run0Rows.map Grid.ofRows
private theorem box12184_12_gram33_run0_eq : (box12184_12_gram32_left.bind (run row12184Orientation.signs 6 0x807387b0b075708387b0b075)) = box12184_12_gram33_run0 := by decide +kernel

private theorem box12184_12_gram33_run : box12184_12_gram32_left.bind (run row12184Orientation.signs 6 0x807387b0b075708387b0b075) = box12184_12_gram33_run0 :=
  box12184_12_gram33_run0_eq

def box12184_12_gram33 : Tree 12 := .close 6 0x807387b0b075708387b0b075
private theorem box12184_12_gram33_checked : box12184_12_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram33_run (by decide +kernel)

private def box12184_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram32_right.bind (run row12184Orientation.signs 32 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a6714351403164b06170217072303210a3b7b375637554a36052653254a143514031327021705310a3b7b3756375a175b075a07554a3637265324351725153205120))).map Grid.toRows)
private def box12184_12_gram34_run0 : Option (Grid 12) := box12184_12_gram34_run0Rows.map Grid.ofRows
private theorem box12184_12_gram34_run0_eq : (box12184_12_gram32_right.bind (run row12184Orientation.signs 32 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a6714351403164b06170217072303210a3b7b375637554a36052653254a143514031327021705310a3b7b3756375a175b075a07554a3637265324351725153205120)) = box12184_12_gram34_run0 := by decide +kernel

private def box12184_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram34_run0.bind (run row12184Orientation.signs 32 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a671))).map Grid.toRows)
private def box12184_12_gram34_run32 : Option (Grid 12) := box12184_12_gram34_run32Rows.map Grid.ofRows
private theorem box12184_12_gram34_run32_eq : (box12184_12_gram34_run0.bind (run row12184Orientation.signs 32 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a671)) = box12184_12_gram34_run32 := by decide +kernel

private def box12184_12_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram34_run32.bind (run row12184Orientation.signs 32 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a25360727261))).map Grid.toRows)
private def box12184_12_gram34_run64 : Option (Grid 12) := box12184_12_gram34_run64Rows.map Grid.ofRows
private theorem box12184_12_gram34_run64_eq : (box12184_12_gram34_run32.bind (run row12184Orientation.signs 32 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a25360727261)) = box12184_12_gram34_run64 := by decide +kernel

private def box12184_12_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram34_run64.bind (run row12184Orientation.signs 14 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2))).map Grid.toRows)
private def box12184_12_gram34_run96 : Option (Grid 12) := box12184_12_gram34_run96Rows.map Grid.ofRows
private theorem box12184_12_gram34_run96_eq : (box12184_12_gram34_run64.bind (run row12184Orientation.signs 14 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2)) = box12184_12_gram34_run96 := by decide +kernel

private theorem box12184_12_gram34_run : box12184_12_gram32_right.bind (run row12184Orientation.signs 110 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a6714351403164b06170217072303210a3b7b375637554a36052653254a143514031327021705310a3b7b3756375a175b075a07554a3637265324351725153205120) = box12184_12_gram34_run96 :=
  run_from_eq row12184Orientation.signs 32 78 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a6714351403164b06170217072303210a3b7b375637554a36052653254a143514031327021705310a3b7b3756375a175b075a07554a3637265324351725153205120 box12184_12_gram34_run0_eq (run_from_eq row12184Orientation.signs 32 46 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a671 box12184_12_gram34_run32_eq (run_from_eq row12184Orientation.signs 32 14 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a25360727261 box12184_12_gram34_run64_eq (box12184_12_gram34_run96_eq)))

def box12184_12_gram34 : Tree 12 := .close 110 0xa2412170a1207120a21072ba42b62176a2b572b5b2a5b27561a4b4a2a14242a1726164b0217072bab6a742b640b64276a2b5b2a5a675b275a27561a465726072b271607172617451403164b02170b6a740b6a67561a4a2536072726143514031652164b06170217072303210b6a740b6a67560b461a454a3605265324351403164b0217072303210b6a740b6b675a675637560b454a360526532a6714351403164b06170217072303210a3b7b375637554a36052653254a143514031327021705310a3b7b3756375a175b075a07554a3637265324351725153205120
private theorem box12184_12_gram34_checked : box12184_12_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram34_run (by decide +kernel)

def box12184_12_gram32 : Tree 12 := .split 35 0x72303210637254a14371217072303210a1b7b3a5b0a56375b175a075a052a2513270217072303210b1a5a1757251537051702170723053205120321032702170725072307130 0 5 (197215400650878) box12184_12_gram33 box12184_12_gram34
private theorem box12184_12_gram32_checked : box12184_12_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram32_run box12184_12_gram32_left_eq box12184_12_gram32_right_eq box12184_12_gram33_checked box12184_12_gram34_checked

private def box12184_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram31_right.bind (run row12184Orientation.signs 9 0x605265716170605265714031617060757130))).map Grid.toRows)
private def box12184_12_gram35_run0 : Option (Grid 12) := box12184_12_gram35_run0Rows.map Grid.ofRows
private theorem box12184_12_gram35_run0_eq : (box12184_12_gram31_right.bind (run row12184Orientation.signs 9 0x605265716170605265714031617060757130)) = box12184_12_gram35_run0 := by decide +kernel

private theorem box12184_12_gram35_run : box12184_12_gram31_right.bind (run row12184Orientation.signs 9 0x605265716170605265714031617060757130) = box12184_12_gram35_run0 :=
  box12184_12_gram35_run0_eq

private def box12184_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram35_run0 0 0 0 5 (197215400650878) false).map Grid.toRows)
private def box12184_12_gram35_left : Option (Grid 12) := box12184_12_gram35_leftRows.map Grid.ofRows
private theorem box12184_12_gram35_left_eq : splitChild? row12184Orientation.signs box12184_12_gram35_run0 0 0 0 5 (197215400650878) false = box12184_12_gram35_left := by decide +kernel

private def box12184_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram35_run0 0 0 0 5 (197215400650878) true).map Grid.toRows)
private def box12184_12_gram35_right : Option (Grid 12) := box12184_12_gram35_rightRows.map Grid.ofRows
private theorem box12184_12_gram35_right_eq : splitChild? row12184Orientation.signs box12184_12_gram35_run0 0 0 0 5 (197215400650878) true = box12184_12_gram35_right := by decide +kernel

private def box12184_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram35_left.bind (run row12184Orientation.signs 13 0x437140a1637553103210b1a5b0a5a175a075a052517021707250))).map Grid.toRows)
private def box12184_12_gram36_run0 : Option (Grid 12) := box12184_12_gram36_run0Rows.map Grid.ofRows
private theorem box12184_12_gram36_run0_eq : (box12184_12_gram35_left.bind (run row12184Orientation.signs 13 0x437140a1637553103210b1a5b0a5a175a075a052517021707250)) = box12184_12_gram36_run0 := by decide +kernel

private theorem box12184_12_gram36_run : box12184_12_gram35_left.bind (run row12184Orientation.signs 13 0x437140a1637553103210b1a5b0a5a175a075a052517021707250) = box12184_12_gram36_run0 :=
  box12184_12_gram36_run0_eq

private def box12184_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram36_run0 0 0 0 7 (108500462940774) false).map Grid.toRows)
private def box12184_12_gram36_left : Option (Grid 12) := box12184_12_gram36_leftRows.map Grid.ofRows
private theorem box12184_12_gram36_left_eq : splitChild? row12184Orientation.signs box12184_12_gram36_run0 0 0 0 7 (108500462940774) false = box12184_12_gram36_left := by decide +kernel

private def box12184_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram36_run0 0 0 0 7 (108500462940774) true).map Grid.toRows)
private def box12184_12_gram36_right : Option (Grid 12) := box12184_12_gram36_rightRows.map Grid.ofRows
private theorem box12184_12_gram36_right_eq : splitChild? row12184Orientation.signs box12184_12_gram36_run0 0 0 0 7 (108500462940774) true = box12184_12_gram36_right := by decide +kernel

private def box12184_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram36_left.bind (run row12184Orientation.signs 32 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a480736072653242a140a1a671725187b064b042a06370327061702170a2503210a1b7a6756375b275b175b075a0756072653272516370537032705170217072507130))).map Grid.toRows)
private def box12184_12_gram37_run0 : Option (Grid 12) := box12184_12_gram37_run0Rows.map Grid.ofRows
private theorem box12184_12_gram37_run0_eq : (box12184_12_gram36_left.bind (run row12184Orientation.signs 32 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a480736072653242a140a1a671725187b064b042a06370327061702170a2503210a1b7a6756375b275b175b075a0756072653272516370537032705170217072507130)) = box12184_12_gram37_run0 := by decide +kernel

private def box12184_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram37_run0.bind (run row12184Orientation.signs 32 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a48073))).map Grid.toRows)
private def box12184_12_gram37_run32 : Option (Grid 12) := box12184_12_gram37_run32Rows.map Grid.ofRows
private theorem box12184_12_gram37_run32_eq : (box12184_12_gram37_run0.bind (run row12184Orientation.signs 32 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a48073)) = box12184_12_gram37_run32 := by decide +kernel

private def box12184_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram37_run32.bind (run row12184Orientation.signs 1 0x5164))).map Grid.toRows)
private def box12184_12_gram37_run64 : Option (Grid 12) := box12184_12_gram37_run64Rows.map Grid.ofRows
private theorem box12184_12_gram37_run64_eq : (box12184_12_gram37_run32.bind (run row12184Orientation.signs 1 0x5164)) = box12184_12_gram37_run64 := by decide +kernel

private theorem box12184_12_gram37_run : box12184_12_gram36_left.bind (run row12184Orientation.signs 65 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a480736072653242a140a1a671725187b064b042a06370327061702170a2503210a1b7a6756375b275b175b075a0756072653272516370537032705170217072507130) = box12184_12_gram37_run64 :=
  run_from_eq row12184Orientation.signs 32 33 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a480736072653242a140a1a671725187b064b042a06370327061702170a2503210a1b7a6756375b275b175b075a0756072653272516370537032705170217072507130 box12184_12_gram37_run0_eq (run_from_eq row12184Orientation.signs 32 1 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a48073 box12184_12_gram37_run32_eq (box12184_12_gram37_run64_eq))

def box12184_12_gram37 : Tree 12 := .close 65 0x516454a36572617251725162657154617261652143212170649886a742b684964276a67561a47261652184b074b064b086708730b6a740b6a67561b460b461a480736072653242a140a1a671725187b064b042a06370327061702170a2503210a1b7a6756375b275b175b075a0756072653272516370537032705170217072507130
private theorem box12184_12_gram37_checked : box12184_12_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram37_run (by decide +kernel)

private def box12184_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram36_right.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b06170b6a7a67561b461a46052653264b140a1a6b064b063706170a2503210a1b7a6756375b1756175b075a0756075605265326370537032705170217072507130))).map Grid.toRows)
private def box12184_12_gram38_run0 : Option (Grid 12) := box12184_12_gram38_run0Rows.map Grid.ofRows
private theorem box12184_12_gram38_run0_eq : (box12184_12_gram36_right.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b06170b6a7a67561b461a46052653264b140a1a6b064b063706170a2503210a1b7a6756375b1756175b075a0756075605265326370537032705170217072507130)) = box12184_12_gram38_run0 := by decide +kernel

private def box12184_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram38_run0.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b0))).map Grid.toRows)
private def box12184_12_gram38_run32 : Option (Grid 12) := box12184_12_gram38_run32Rows.map Grid.ofRows
private theorem box12184_12_gram38_run32_eq : (box12184_12_gram38_run0.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b0)) = box12184_12_gram38_run32 := by decide +kernel

private def box12184_12_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram38_run32.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6))).map Grid.toRows)
private def box12184_12_gram38_run64 : Option (Grid 12) := box12184_12_gram38_run64Rows.map Grid.ofRows
private theorem box12184_12_gram38_run64_eq : (box12184_12_gram38_run32.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6)) = box12184_12_gram38_run64 := by decide +kernel

private def box12184_12_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram38_run64.bind (run row12184Orientation.signs 3 0x7210217672b5))).map Grid.toRows)
private def box12184_12_gram38_run96 : Option (Grid 12) := box12184_12_gram38_run96Rows.map Grid.ofRows
private theorem box12184_12_gram38_run96_eq : (box12184_12_gram38_run64.bind (run row12184Orientation.signs 3 0x7210217672b5)) = box12184_12_gram38_run96 := by decide +kernel

private theorem box12184_12_gram38_run : box12184_12_gram36_right.bind (run row12184Orientation.signs 99 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b06170b6a7a67561b461a46052653264b140a1a6b064b063706170a2503210a1b7a6756375b1756175b075a0756075605265326370537032705170217072507130) = box12184_12_gram38_run96 :=
  run_from_eq row12184Orientation.signs 32 67 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b06170b6a7a67561b461a46052653264b140a1a6b064b063706170a2503210a1b7a6756375b1756175b075a0756075605265326370537032705170217072507130 box12184_12_gram38_run0_eq (run_from_eq row12184Orientation.signs 32 35 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b0 box12184_12_gram38_run32_eq (run_from_eq row12184Orientation.signs 32 3 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6 box12184_12_gram38_run64_eq (box12184_12_gram38_run96_eq)))

def box12184_12_gram38 : Tree 12 := .close 99 0x7210217672b5b2a5b27561a4645354a26572537242a17261432142a032702170a1b742b64296a2b572b5b2a5a6756375b275a275b17561a465725172726164b02170b6a792b6a67561a46052b2717261652164b061702170b6a7a67561a460527261652164b061702170b6a7a67561a460527261652164b06170b6a7a67561a46052652164b06170b6a7a67561b461a46052653264b140a1a6b064b063706170a2503210a1b7a6756375b1756175b075a0756075605265326370537032705170217072507130
private theorem box12184_12_gram38_checked : box12184_12_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram38_run (by decide +kernel)

def box12184_12_gram36 : Tree 12 := .split 13 0x437140a1637553103210b1a5b0a5a175a075a052517021707250 0 7 (108500462940774) box12184_12_gram37 box12184_12_gram38
private theorem box12184_12_gram36_checked : box12184_12_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram36_run box12184_12_gram36_left_eq box12184_12_gram36_right_eq box12184_12_gram37_checked box12184_12_gram38_checked

private def box12184_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram35_right.bind (run row12184Orientation.signs 25 0x51a0a1b7a052605264b0b170a2506520b1a2a0526052a250a183b180817087b0b075b0a56175a0756075a052217072505120))).map Grid.toRows)
private def box12184_12_gram39_run0 : Option (Grid 12) := box12184_12_gram39_run0Rows.map Grid.ofRows
private theorem box12184_12_gram39_run0_eq : (box12184_12_gram35_right.bind (run row12184Orientation.signs 25 0x51a0a1b7a052605264b0b170a2506520b1a2a0526052a250a183b180817087b0b075b0a56175a0756075a052217072505120)) = box12184_12_gram39_run0 := by decide +kernel

private theorem box12184_12_gram39_run : box12184_12_gram35_right.bind (run row12184Orientation.signs 25 0x51a0a1b7a052605264b0b170a2506520b1a2a0526052a250a183b180817087b0b075b0a56175a0756075a052217072505120) = box12184_12_gram39_run0 :=
  box12184_12_gram39_run0_eq

private def box12184_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram39_run0 0 0 0 7 (108500462940774) false).map Grid.toRows)
private def box12184_12_gram39_left : Option (Grid 12) := box12184_12_gram39_leftRows.map Grid.ofRows
private theorem box12184_12_gram39_left_eq : splitChild? row12184Orientation.signs box12184_12_gram39_run0 0 0 0 7 (108500462940774) false = box12184_12_gram39_left := by decide +kernel

private def box12184_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram39_run0 0 0 0 7 (108500462940774) true).map Grid.toRows)
private def box12184_12_gram39_right : Option (Grid 12) := box12184_12_gram39_rightRows.map Grid.ofRows
private theorem box12184_12_gram39_right_eq : splitChild? row12184Orientation.signs box12184_12_gram39_run0 0 0 0 7 (108500462940774) true = box12184_12_gram39_right := by decide +kernel

private def box12184_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram39_left.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b275a27561a4b27172612170a67561a46532726164b06370b6a7a67561b46052653264b140a1a6713210a1b76375b175b075a07563705370327051702170725071305310))).map Grid.toRows)
private def box12184_12_gram40_run0 : Option (Grid 12) := box12184_12_gram40_run0Rows.map Grid.ofRows
private theorem box12184_12_gram40_run0_eq : (box12184_12_gram39_left.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b275a27561a4b27172612170a67561a46532726164b06370b6a7a67561b46052653264b140a1a6713210a1b76375b175b075a07563705370327051702170725071305310)) = box12184_12_gram40_run0 := by decide +kernel

private def box12184_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram40_run0.bind (run row12184Orientation.signs 6 0x7210217672b5b2a5b275a275))).map Grid.toRows)
private def box12184_12_gram40_run32 : Option (Grid 12) := box12184_12_gram40_run32Rows.map Grid.ofRows
private theorem box12184_12_gram40_run32_eq : (box12184_12_gram40_run0.bind (run row12184Orientation.signs 6 0x7210217672b5b2a5b275a275)) = box12184_12_gram40_run32 := by decide +kernel

private theorem box12184_12_gram40_run : box12184_12_gram39_left.bind (run row12184Orientation.signs 38 0x7210217672b5b2a5b275a27561a4b27172612170a67561a46532726164b06370b6a7a67561b46052653264b140a1a6713210a1b76375b175b075a07563705370327051702170725071305310) = box12184_12_gram40_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0x7210217672b5b2a5b275a27561a4b27172612170a67561a46532726164b06370b6a7a67561b46052653264b140a1a6713210a1b76375b175b075a07563705370327051702170725071305310 box12184_12_gram40_run0_eq (box12184_12_gram40_run32_eq)

def box12184_12_gram40 : Tree 12 := .close 38 0x7210217672b5b2a5b275a27561a4b27172612170a67561a46532726164b06370b6a7a67561b46052653264b140a1a6713210a1b76375b175b075a07563705370327051702170725071305310
private theorem box12184_12_gram40_checked : box12184_12_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram40_run (by decide +kernel)

private def box12184_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram39_right.bind (run row12184Orientation.signs 32 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a792b640b6a2b5b2a5b675a67561a4a052605264b140a1a6b0b2a0b1706170a2506520a1b7a675b175b075a075607561b4605264b16570b1706170517072507130))).map Grid.toRows)
private def box12184_12_gram41_run0 : Option (Grid 12) := box12184_12_gram41_run0Rows.map Grid.ofRows
private theorem box12184_12_gram41_run0_eq : (box12184_12_gram39_right.bind (run row12184Orientation.signs 32 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a792b640b6a2b5b2a5b675a67561a4a052605264b140a1a6b0b2a0b1706170a2506520a1b7a675b175b075a075607561b4605264b16570b1706170517072507130)) = box12184_12_gram41_run0 := by decide +kernel

private def box12184_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram41_run0.bind (run row12184Orientation.signs 32 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a7))).map Grid.toRows)
private def box12184_12_gram41_run32 : Option (Grid 12) := box12184_12_gram41_run32Rows.map Grid.ofRows
private theorem box12184_12_gram41_run32_eq : (box12184_12_gram41_run0.bind (run row12184Orientation.signs 32 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a7)) = box12184_12_gram41_run32 := by decide +kernel

private def box12184_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram41_run32.bind (run row12184Orientation.signs 2 0xa1422170))).map Grid.toRows)
private def box12184_12_gram41_run64 : Option (Grid 12) := box12184_12_gram41_run64Rows.map Grid.ofRows
private theorem box12184_12_gram41_run64_eq : (box12184_12_gram41_run32.bind (run row12184Orientation.signs 2 0xa1422170)) = box12184_12_gram41_run64 := by decide +kernel

private theorem box12184_12_gram41_run : box12184_12_gram39_right.bind (run row12184Orientation.signs 66 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a792b640b6a2b5b2a5b675a67561a4a052605264b140a1a6b0b2a0b1706170a2506520a1b7a675b175b075a075607561b4605264b16570b1706170517072507130) = box12184_12_gram41_run64 :=
  run_from_eq row12184Orientation.signs 32 34 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a792b640b6a2b5b2a5b675a67561a4a052605264b140a1a6b0b2a0b1706170a2506520a1b7a675b175b075a075607561b4605264b16570b1706170517072507130 box12184_12_gram41_run0_eq (run_from_eq row12184Orientation.signs 32 2 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a7 box12184_12_gram41_run32_eq (box12184_12_gram41_run64_eq))

def box12184_12_gram41 : Tree 12 := .close 66 0xa1422170a120721042b62176a2b572b5b2a5b275a27561a4726164b0217072bab6a740b64296a2b5b2a5a67561a4a052605240a1726164b0b2a02170652072baa1b7b6a792b640b6a2b5b2a5b675a67561a4a052605264b140a1a6b0b2a0b1706170a2506520a1b7a675b175b075a075607561b4605264b16570b1706170517072507130
private theorem box12184_12_gram41_checked : box12184_12_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram41_run (by decide +kernel)

def box12184_12_gram39 : Tree 12 := .split 25 0x51a0a1b7a052605264b0b170a2506520b1a2a0526052a250a183b180817087b0b075b0a56175a0756075a052217072505120 0 7 (108500462940774) box12184_12_gram40 box12184_12_gram41
private theorem box12184_12_gram39_checked : box12184_12_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram39_run box12184_12_gram39_left_eq box12184_12_gram39_right_eq box12184_12_gram40_checked box12184_12_gram41_checked

def box12184_12_gram35 : Tree 12 := .split 9 0x605265716170605265714031617060757130 0 5 (197215400650878) box12184_12_gram36 box12184_12_gram39
private theorem box12184_12_gram35_checked : box12184_12_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram35_run box12184_12_gram35_left_eq box12184_12_gram35_right_eq box12184_12_gram36_checked box12184_12_gram39_checked

def box12184_12_gram31 : Tree 12 := .split 2 0x61205120 0 7 (97379342164345) box12184_12_gram32 box12184_12_gram35
private theorem box12184_12_gram31_checked : box12184_12_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram31_run box12184_12_gram31_left_eq box12184_12_gram31_right_eq box12184_12_gram32_checked box12184_12_gram35_checked

def box12184_12_gram23 : Tree 12 := .split 2 0x32102170 0 5 (185840251373117) box12184_12_gram24 box12184_12_gram31
private theorem box12184_12_gram23_checked : box12184_12_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram23_run box12184_12_gram23_left_eq box12184_12_gram23_right_eq box12184_12_gram24_checked box12184_12_gram31_checked

def box12184_12_gram21 : Tree 12 := .split 3 0xa05260525120 0 7 (75137100611486) box12184_12_gram22 box12184_12_gram23
private theorem box12184_12_gram21_checked : box12184_12_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram21_run box12184_12_gram21_left_eq box12184_12_gram21_right_eq box12184_12_gram22_checked box12184_12_gram23_checked

def box12184_12_gram15 : Tree 12 := .split 0 0x0 0 5 (163089952817594) box12184_12_gram16 box12184_12_gram21
theorem box12184_12_gram15_checked : box12184_12_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram15_run box12184_12_gram15_left_eq box12184_12_gram15_right_eq box12184_12_gram16_checked box12184_12_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
