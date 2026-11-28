module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram775_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27686_4_gram776_run0 : Option (Grid 12) := box27686_4_gram776_run0Rows.map Grid.ofRows
private theorem box27686_4_gram776_run0_eq : (box27686_4_gram775_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_4_gram776_run0 := by decide +kernel

private theorem box27686_4_gram776_run : box27686_4_gram775_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_4_gram776_run0 :=
  box27686_4_gram776_run0_eq

private def box27686_4_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram776_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram776_left : Option (Grid 12) := box27686_4_gram776_leftRows.map Grid.ofRows
private theorem box27686_4_gram776_left_eq : splitChild? row27686Orientation.signs box27686_4_gram776_run0 0 0 1 10 (133852244287610) false = box27686_4_gram776_left := by decide +kernel

private def box27686_4_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram776_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram776_right : Option (Grid 12) := box27686_4_gram776_rightRows.map Grid.ofRows
private theorem box27686_4_gram776_right_eq : splitChild? row27686Orientation.signs box27686_4_gram776_run0 0 0 1 10 (133852244287610) true = box27686_4_gram776_right := by decide +kernel

private def box27686_4_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram776_left.bind (run row27686Orientation.signs 4 0x43a7a471a371a941))).map Grid.toRows)
private def box27686_4_gram777_run0 : Option (Grid 12) := box27686_4_gram777_run0Rows.map Grid.ofRows
private theorem box27686_4_gram777_run0_eq : (box27686_4_gram776_left.bind (run row27686Orientation.signs 4 0x43a7a471a371a941)) = box27686_4_gram777_run0 := by decide +kernel

private theorem box27686_4_gram777_run : box27686_4_gram776_left.bind (run row27686Orientation.signs 4 0x43a7a471a371a941) = box27686_4_gram777_run0 :=
  box27686_4_gram777_run0_eq

private def box27686_4_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram777_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram777_left : Option (Grid 12) := box27686_4_gram777_leftRows.map Grid.ofRows
private theorem box27686_4_gram777_left_eq : splitChild? row27686Orientation.signs box27686_4_gram777_run0 0 0 3 7 (71572960896630) false = box27686_4_gram777_left := by decide +kernel

private def box27686_4_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram777_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram777_right : Option (Grid 12) := box27686_4_gram777_rightRows.map Grid.ofRows
private theorem box27686_4_gram777_right_eq : splitChild? row27686Orientation.signs box27686_4_gram777_run0 0 0 3 7 (71572960896630) true = box27686_4_gram777_right := by decide +kernel

private theorem box27686_4_gram778_run : box27686_4_gram777_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram777_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram777_left

private def box27686_4_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram777_left 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram778_left : Option (Grid 12) := box27686_4_gram778_leftRows.map Grid.ofRows
private theorem box27686_4_gram778_left_eq : splitChild? row27686Orientation.signs box27686_4_gram777_left 0 0 1 7 (-51183144233004) false = box27686_4_gram778_left := by decide +kernel

private def box27686_4_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram777_left 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram778_right : Option (Grid 12) := box27686_4_gram778_rightRows.map Grid.ofRows
private theorem box27686_4_gram778_right_eq : splitChild? row27686Orientation.signs box27686_4_gram777_left 0 0 1 7 (-51183144233004) true = box27686_4_gram778_right := by decide +kernel

private def box27686_4_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram778_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b781b398b198984084a7b794b1849174b1939783807387a18741b39884a791748193978387a1874198408193847198a084a0a94091408493a98352738073987197314031327087a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram779_run0 : Option (Grid 12) := box27686_4_gram779_run0Rows.map Grid.ofRows
private theorem box27686_4_gram779_run0_eq : (box27686_4_gram778_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b781b398b198984084a7b794b1849174b1939783807387a18741b39884a791748193978387a1874198408193847198a084a0a94091408493a98352738073987197314031327087a3a0739143a07275a1a471a37143717031)) = box27686_4_gram779_run0 := by decide +kernel

private def box27686_4_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram779_run0.bind (run row27686Orientation.signs 15 0x52b6b573b273b781b398b198984084a7b794b1849174b1939783807387a1))).map Grid.toRows)
private def box27686_4_gram779_run32 : Option (Grid 12) := box27686_4_gram779_run32Rows.map Grid.ofRows
private theorem box27686_4_gram779_run32_eq : (box27686_4_gram779_run0.bind (run row27686Orientation.signs 15 0x52b6b573b273b781b398b198984084a7b794b1849174b1939783807387a1)) = box27686_4_gram779_run32 := by decide +kernel

private theorem box27686_4_gram779_run : box27686_4_gram778_left.bind (run row27686Orientation.signs 47 0x52b6b573b273b781b398b198984084a7b794b1849174b1939783807387a18741b39884a791748193978387a1874198408193847198a084a0a94091408493a98352738073987197314031327087a3a0739143a07275a1a471a37143717031) = box27686_4_gram779_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b6b573b273b781b398b198984084a7b794b1849174b1939783807387a18741b39884a791748193978387a1874198408193847198a084a0a94091408493a98352738073987197314031327087a3a0739143a07275a1a471a37143717031 box27686_4_gram779_run0_eq (box27686_4_gram779_run32_eq)

def box27686_4_gram779 : Tree 12 := .close 47 0x52b6b573b273b781b398b198984084a7b794b1849174b1939783807387a18741b39884a791748193978387a1874198408193847198a084a0a94091408493a98352738073987197314031327087a3a0739143a07275a1a471a37143717031
private theorem box27686_4_gram779_checked : box27686_4_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram779_run (by decide +kernel)

private def box27686_4_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram778_right.bind (run row27686Orientation.signs 32 0x98636382637276819671867163718261762186b996b861a581939671a6218621984061a597838273807376a287a184718741a62161a58193a621984061a58493a653635298a084a0a94091406320a273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram780_run0 : Option (Grid 12) := box27686_4_gram780_run0Rows.map Grid.ofRows
private theorem box27686_4_gram780_run0_eq : (box27686_4_gram778_right.bind (run row27686Orientation.signs 32 0x98636382637276819671867163718261762186b996b861a581939671a6218621984061a597838273807376a287a184718741a62161a58193a621984061a58493a653635298a084a0a94091406320a273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031)) = box27686_4_gram780_run0 := by decide +kernel

private def box27686_4_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram780_run0.bind (run row27686Orientation.signs 27 0x98636382637276819671867163718261762186b996b861a581939671a6218621984061a597838273807376a287a184718741a62161a5))).map Grid.toRows)
private def box27686_4_gram780_run32 : Option (Grid 12) := box27686_4_gram780_run32Rows.map Grid.ofRows
private theorem box27686_4_gram780_run32_eq : (box27686_4_gram780_run0.bind (run row27686Orientation.signs 27 0x98636382637276819671867163718261762186b996b861a581939671a6218621984061a597838273807376a287a184718741a62161a5)) = box27686_4_gram780_run32 := by decide +kernel

private theorem box27686_4_gram780_run : box27686_4_gram778_right.bind (run row27686Orientation.signs 59 0x98636382637276819671867163718261762186b996b861a581939671a6218621984061a597838273807376a287a184718741a62161a58193a621984061a58493a653635298a084a0a94091406320a273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031) = box27686_4_gram780_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98636382637276819671867163718261762186b996b861a581939671a6218621984061a597838273807376a287a184718741a62161a58193a621984061a58493a653635298a084a0a94091406320a273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031 box27686_4_gram780_run0_eq (box27686_4_gram780_run32_eq)

def box27686_4_gram780 : Tree 12 := .close 59 0x98636382637276819671867163718261762186b996b861a581939671a6218621984061a597838273807376a287a184718741a62161a58193a621984061a58493a653635298a084a0a94091406320a273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031
private theorem box27686_4_gram780_checked : box27686_4_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram778_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram780_run (by decide +kernel)

def box27686_4_gram778 : Tree 12 := .split 0 0x0 1 7 (-51183144233004) box27686_4_gram779 box27686_4_gram780
private theorem box27686_4_gram778_checked : box27686_4_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram777_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram778_run box27686_4_gram778_left_eq box27686_4_gram778_right_eq box27686_4_gram779_checked box27686_4_gram780_checked

private def box27686_4_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram777_right.bind (run row27686Orientation.signs 2 0x40319230))).map Grid.toRows)
private def box27686_4_gram781_run0 : Option (Grid 12) := box27686_4_gram781_run0Rows.map Grid.ofRows
private theorem box27686_4_gram781_run0_eq : (box27686_4_gram777_right.bind (run row27686Orientation.signs 2 0x40319230)) = box27686_4_gram781_run0 := by decide +kernel

private theorem box27686_4_gram781_run : box27686_4_gram777_right.bind (run row27686Orientation.signs 2 0x40319230) = box27686_4_gram781_run0 :=
  box27686_4_gram781_run0_eq

private def box27686_4_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram781_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram781_left : Option (Grid 12) := box27686_4_gram781_leftRows.map Grid.ofRows
private theorem box27686_4_gram781_left_eq : splitChild? row27686Orientation.signs box27686_4_gram781_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram781_left := by decide +kernel

private def box27686_4_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram781_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram781_right : Option (Grid 12) := box27686_4_gram781_rightRows.map Grid.ofRows
private theorem box27686_4_gram781_right_eq : splitChild? row27686Orientation.signs box27686_4_gram781_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram781_right := by decide +kernel

private def box27686_4_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram781_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781874184909840b398b1989174b793b19381939783917384718741903191809840b39884a7b18491749783807387a187419840819398a084a0a94091408493a983527380735371403198a03270a940981087a380a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram782_run0 : Option (Grid 12) := box27686_4_gram782_run0Rows.map Grid.ofRows
private theorem box27686_4_gram782_run0_eq : (box27686_4_gram781_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781874184909840b398b1989174b793b19381939783917384718741903191809840b39884a7b18491749783807387a187419840819398a084a0a94091408493a983527380735371403198a03270a940981087a380a3a0739143a07275a1a471a37143717031)) = box27686_4_gram782_run0 := by decide +kernel

private def box27686_4_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram782_run0.bind (run row27686Orientation.signs 23 0x52b6b573b273b753b781874184909840b398b1989174b793b19381939783917384718741903191809840b39884a7))).map Grid.toRows)
private def box27686_4_gram782_run32 : Option (Grid 12) := box27686_4_gram782_run32Rows.map Grid.ofRows
private theorem box27686_4_gram782_run32_eq : (box27686_4_gram782_run0.bind (run row27686Orientation.signs 23 0x52b6b573b273b753b781874184909840b398b1989174b793b19381939783917384718741903191809840b39884a7)) = box27686_4_gram782_run32 := by decide +kernel

private theorem box27686_4_gram782_run : box27686_4_gram781_left.bind (run row27686Orientation.signs 55 0x52b6b573b273b753b781874184909840b398b1989174b793b19381939783917384718741903191809840b39884a7b18491749783807387a187419840819398a084a0a94091408493a983527380735371403198a03270a940981087a380a3a0739143a07275a1a471a37143717031) = box27686_4_gram782_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b573b273b753b781874184909840b398b1989174b793b19381939783917384718741903191809840b39884a7b18491749783807387a187419840819398a084a0a94091408493a983527380735371403198a03270a940981087a380a3a0739143a07275a1a471a37143717031 box27686_4_gram782_run0_eq (box27686_4_gram782_run32_eq)

def box27686_4_gram782 : Tree 12 := .close 55 0x52b6b573b273b753b781874184909840b398b1989174b793b19381939783917384718741903191809840b39884a7b18491749783807387a187419840819398a084a0a94091408493a983527380735371403198a03270a940981087a380a3a0739143a07275a1a471a37143717031
private theorem box27686_4_gram782_checked : box27686_4_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram782_run (by decide +kernel)

private def box27686_4_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram781_right.bind (run row27686Orientation.signs 21 0x81939840849384a098406320807353714031327084a787a3a0739143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram783_run0 : Option (Grid 12) := box27686_4_gram783_run0Rows.map Grid.ofRows
private theorem box27686_4_gram783_run0_eq : (box27686_4_gram781_right.bind (run row27686Orientation.signs 21 0x81939840849384a098406320807353714031327084a787a3a0739143a072607275a1a471a37143717031)) = box27686_4_gram783_run0 := by decide +kernel

private theorem box27686_4_gram783_run : box27686_4_gram781_right.bind (run row27686Orientation.signs 21 0x81939840849384a098406320807353714031327084a787a3a0739143a072607275a1a471a37143717031) = box27686_4_gram783_run0 :=
  box27686_4_gram783_run0_eq

private def box27686_4_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram783_run0 0 0 1 10 (122042372851237) false).map Grid.toRows)
private def box27686_4_gram783_left : Option (Grid 12) := box27686_4_gram783_leftRows.map Grid.ofRows
private theorem box27686_4_gram783_left_eq : splitChild? row27686Orientation.signs box27686_4_gram783_run0 0 0 1 10 (122042372851237) false = box27686_4_gram783_left := by decide +kernel

private def box27686_4_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram783_run0 0 0 1 10 (122042372851237) true).map Grid.toRows)
private def box27686_4_gram783_right : Option (Grid 12) := box27686_4_gram783_rightRows.map Grid.ofRows
private theorem box27686_4_gram783_right_eq : splitChild? row27686Orientation.signs box27686_4_gram783_run0 0 0 1 10 (122042372851237) true = box27686_4_gram783_right := by decide +kernel

private def box27686_4_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram783_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b886a561a5a6859174978386738073a653865376929672635287a185a1857192a0984086b963b8b3988193527391739672537187419731903192a084909180a94098409174a9839783a273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_4_gram784_run0 : Option (Grid 12) := box27686_4_gram784_run0Rows.map Grid.ofRows
private theorem box27686_4_gram784_run0_eq : (box27686_4_gram783_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b886a561a5a6859174978386738073a653865376929672635287a185a1857192a0984086b963b8b3988193527391739672537187419731903192a084909180a94098409174a9839783a273807387a175a184a1a471a371)) = box27686_4_gram784_run0 := by decide +kernel

private def box27686_4_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram784_run0.bind (run row27686Orientation.signs 16 0x861086b961a960a996b886a561a5a6859174978386738073a653865376929672))).map Grid.toRows)
private def box27686_4_gram784_run32 : Option (Grid 12) := box27686_4_gram784_run32Rows.map Grid.ofRows
private theorem box27686_4_gram784_run32_eq : (box27686_4_gram784_run0.bind (run row27686Orientation.signs 16 0x861086b961a960a996b886a561a5a6859174978386738073a653865376929672)) = box27686_4_gram784_run32 := by decide +kernel

private theorem box27686_4_gram784_run : box27686_4_gram783_left.bind (run row27686Orientation.signs 48 0x861086b961a960a996b886a561a5a6859174978386738073a653865376929672635287a185a1857192a0984086b963b8b3988193527391739672537187419731903192a084909180a94098409174a9839783a273807387a175a184a1a471a371) = box27686_4_gram784_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x861086b961a960a996b886a561a5a6859174978386738073a653865376929672635287a185a1857192a0984086b963b8b3988193527391739672537187419731903192a084909180a94098409174a9839783a273807387a175a184a1a471a371 box27686_4_gram784_run0_eq (box27686_4_gram784_run32_eq)

def box27686_4_gram784 : Tree 12 := .close 48 0x861086b961a960a996b886a561a5a6859174978386738073a653865376929672635287a185a1857192a0984086b963b8b3988193527391739672537187419731903192a084909180a94098409174a9839783a273807387a175a184a1a471a371
private theorem box27686_4_gram784_checked : box27686_4_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram783_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram784_run (by decide +kernel)

private def box27686_4_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram783_right.bind (run row27686Orientation.signs 32 0x826186b996b821a761a582732173967287a19731a621862192a032a0a940984061a584938193a27382732173a65391439043635284715371403132a043a7a983a2735273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram785_run0 : Option (Grid 12) := box27686_4_gram785_run0Rows.map Grid.ofRows
private theorem box27686_4_gram785_run0_eq : (box27686_4_gram783_right.bind (run row27686Orientation.signs 32 0x826186b996b821a761a582732173967287a19731a621862192a032a0a940984061a584938193a27382732173a65391439043635284715371403132a043a7a983a2735273a073807387a175a1a471a371)) = box27686_4_gram785_run0 := by decide +kernel

private def box27686_4_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram785_run0.bind (run row27686Orientation.signs 8 0x826186b996b821a761a5827321739672))).map Grid.toRows)
private def box27686_4_gram785_run32 : Option (Grid 12) := box27686_4_gram785_run32Rows.map Grid.ofRows
private theorem box27686_4_gram785_run32_eq : (box27686_4_gram785_run0.bind (run row27686Orientation.signs 8 0x826186b996b821a761a5827321739672)) = box27686_4_gram785_run32 := by decide +kernel

private theorem box27686_4_gram785_run : box27686_4_gram783_right.bind (run row27686Orientation.signs 40 0x826186b996b821a761a582732173967287a19731a621862192a032a0a940984061a584938193a27382732173a65391439043635284715371403132a043a7a983a2735273a073807387a175a1a471a371) = box27686_4_gram785_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b821a761a582732173967287a19731a621862192a032a0a940984061a584938193a27382732173a65391439043635284715371403132a043a7a983a2735273a073807387a175a1a471a371 box27686_4_gram785_run0_eq (box27686_4_gram785_run32_eq)

def box27686_4_gram785 : Tree 12 := .close 40 0x826186b996b821a761a582732173967287a19731a621862192a032a0a940984061a584938193a27382732173a65391439043635284715371403132a043a7a983a2735273a073807387a175a1a471a371
private theorem box27686_4_gram785_checked : box27686_4_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram783_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram785_run (by decide +kernel)

def box27686_4_gram783 : Tree 12 := .split 21 0x81939840849384a098406320807353714031327084a787a3a0739143a072607275a1a471a37143717031 1 10 (122042372851237) box27686_4_gram784 box27686_4_gram785
private theorem box27686_4_gram783_checked : box27686_4_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram781_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram783_run box27686_4_gram783_left_eq box27686_4_gram783_right_eq box27686_4_gram784_checked box27686_4_gram785_checked

def box27686_4_gram781 : Tree 12 := .split 2 0x40319230 1 7 (-51183144233004) box27686_4_gram782 box27686_4_gram783
private theorem box27686_4_gram781_checked : box27686_4_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram781_run box27686_4_gram781_left_eq box27686_4_gram781_right_eq box27686_4_gram782_checked box27686_4_gram783_checked

def box27686_4_gram777 : Tree 12 := .split 4 0x43a7a471a371a941 3 7 (71572960896630) box27686_4_gram778 box27686_4_gram781
private theorem box27686_4_gram777_checked : box27686_4_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram777_run box27686_4_gram777_left_eq box27686_4_gram777_right_eq box27686_4_gram778_checked box27686_4_gram781_checked

private def box27686_4_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram776_right.bind (run row27686Orientation.signs 4 0x923061a575a1a471))).map Grid.toRows)
private def box27686_4_gram786_run0 : Option (Grid 12) := box27686_4_gram786_run0Rows.map Grid.ofRows
private theorem box27686_4_gram786_run0_eq : (box27686_4_gram776_right.bind (run row27686Orientation.signs 4 0x923061a575a1a471)) = box27686_4_gram786_run0 := by decide +kernel

private theorem box27686_4_gram786_run : box27686_4_gram776_right.bind (run row27686Orientation.signs 4 0x923061a575a1a471) = box27686_4_gram786_run0 :=
  box27686_4_gram786_run0_eq

private def box27686_4_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram786_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram786_left : Option (Grid 12) := box27686_4_gram786_leftRows.map Grid.ofRows
private theorem box27686_4_gram786_left_eq : splitChild? row27686Orientation.signs box27686_4_gram786_run0 0 0 3 7 (71572960896630) false = box27686_4_gram786_left := by decide +kernel

private def box27686_4_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram786_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram786_right : Option (Grid 12) := box27686_4_gram786_rightRows.map Grid.ofRows
private theorem box27686_4_gram786_right_eq : splitChild? row27686Orientation.signs box27686_4_gram786_run0 0 0 3 7 (71572960896630) true = box27686_4_gram786_right := by decide +kernel

private def box27686_4_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram786_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_4_gram787_run0 : Option (Grid 12) := box27686_4_gram787_run0Rows.map Grid.ofRows
private theorem box27686_4_gram787_run0_eq : (box27686_4_gram786_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_4_gram787_run0 := by decide +kernel

private theorem box27686_4_gram787_run : box27686_4_gram786_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_4_gram787_run0 :=
  box27686_4_gram787_run0_eq

private def box27686_4_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram787_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram787_left : Option (Grid 12) := box27686_4_gram787_leftRows.map Grid.ofRows
private theorem box27686_4_gram787_left_eq : splitChild? row27686Orientation.signs box27686_4_gram787_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram787_left := by decide +kernel

private def box27686_4_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram787_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram787_right : Option (Grid 12) := box27686_4_gram787_rightRows.map Grid.ofRows
private theorem box27686_4_gram787_right_eq : splitChild? row27686Orientation.signs box27686_4_gram787_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram787_right := by decide +kernel

private def box27686_4_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram787_left.bind (run row27686Orientation.signs 24 0x637232a08493a2732173a051974150319840914053714031327084a743a787a380735073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram788_run0 : Option (Grid 12) := box27686_4_gram788_run0Rows.map Grid.ofRows
private theorem box27686_4_gram788_run0_eq : (box27686_4_gram787_left.bind (run row27686Orientation.signs 24 0x637232a08493a2732173a051974150319840914053714031327084a743a787a380735073a07275a1a471a37143717031)) = box27686_4_gram788_run0 := by decide +kernel

private theorem box27686_4_gram788_run : box27686_4_gram787_left.bind (run row27686Orientation.signs 24 0x637232a08493a2732173a051974150319840914053714031327084a743a787a380735073a07275a1a471a37143717031) = box27686_4_gram788_run0 :=
  box27686_4_gram788_run0_eq

private def box27686_4_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram788_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram788_left : Option (Grid 12) := box27686_4_gram788_leftRows.map Grid.ofRows
private theorem box27686_4_gram788_left_eq : splitChild? row27686Orientation.signs box27686_4_gram788_run0 0 0 1 10 (145662115723982) false = box27686_4_gram788_left := by decide +kernel

private def box27686_4_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram788_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram788_right : Option (Grid 12) := box27686_4_gram788_rightRows.map Grid.ofRows
private theorem box27686_4_gram788_right_eq : splitChild? row27686Orientation.signs box27686_4_gram788_run0 0 0 1 10 (145662115723982) true = box27686_4_gram788_right := by decide +kernel

private def box27686_4_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram788_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a596719571a6218621a94098409740914061a584938193a983a273827321738073a6537653984391439043635284715371403132a0984084a743a7a67587a380a3a273527387a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram789_run0 : Option (Grid 12) := box27686_4_gram789_run0Rows.map Grid.ofRows
private theorem box27686_4_gram789_run0_eq : (box27686_4_gram788_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a596719571a6218621a94098409740914061a584938193a983a273827321738073a6537653984391439043635284715371403132a0984084a743a7a67587a380a3a273527387a175a1a471a371)) = box27686_4_gram789_run0 := by decide +kernel

private def box27686_4_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram789_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696a596719571a6218621a9409840))).map Grid.toRows)
private def box27686_4_gram789_run32 : Option (Grid 12) := box27686_4_gram789_run32Rows.map Grid.ofRows
private theorem box27686_4_gram789_run32_eq : (box27686_4_gram789_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696a596719571a6218621a9409840)) = box27686_4_gram789_run32 := by decide +kernel

private theorem box27686_4_gram789_run : box27686_4_gram788_left.bind (run row27686Orientation.signs 42 0x86b996b898b696a596719571a6218621a94098409740914061a584938193a983a273827321738073a6537653984391439043635284715371403132a0984084a743a7a67587a380a3a273527387a175a1a471a371) = box27686_4_gram789_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696a596719571a6218621a94098409740914061a584938193a983a273827321738073a6537653984391439043635284715371403132a0984084a743a7a67587a380a3a273527387a175a1a471a371 box27686_4_gram789_run0_eq (box27686_4_gram789_run32_eq)

def box27686_4_gram789 : Tree 12 := .close 42 0x86b996b898b696a596719571a6218621a94098409740914061a584938193a983a273827321738073a6537653984391439043635284715371403132a0984084a743a7a67587a380a3a273527387a175a1a471a371
private theorem box27686_4_gram789_checked : box27686_4_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram789_run (by decide +kernel)

private def box27686_4_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram788_right.bind (run row27686Orientation.signs 32 0x862186b996b898b686a561a596758573827396719571a62176219840974084a721a761a587a380a3a2732173807376539143a3726352a62132a021a761a5a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_4_gram790_run0 : Option (Grid 12) := box27686_4_gram790_run0Rows.map Grid.ofRows
private theorem box27686_4_gram790_run0_eq : (box27686_4_gram788_right.bind (run row27686Orientation.signs 32 0x862186b996b898b686a561a596758573827396719571a62176219840974084a721a761a587a380a3a2732173807376539143a3726352a62132a021a761a5a273527387a175a1a471a371a051)) = box27686_4_gram790_run0 := by decide +kernel

private def box27686_4_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram790_run0.bind (run row27686Orientation.signs 6 0x862186b996b898b686a561a5))).map Grid.toRows)
private def box27686_4_gram790_run32 : Option (Grid 12) := box27686_4_gram790_run32Rows.map Grid.ofRows
private theorem box27686_4_gram790_run32_eq : (box27686_4_gram790_run0.bind (run row27686Orientation.signs 6 0x862186b996b898b686a561a5)) = box27686_4_gram790_run32 := by decide +kernel

private theorem box27686_4_gram790_run : box27686_4_gram788_right.bind (run row27686Orientation.signs 38 0x862186b996b898b686a561a596758573827396719571a62176219840974084a721a761a587a380a3a2732173807376539143a3726352a62132a021a761a5a273527387a175a1a471a371a051) = box27686_4_gram790_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x862186b996b898b686a561a596758573827396719571a62176219840974084a721a761a587a380a3a2732173807376539143a3726352a62132a021a761a5a273527387a175a1a471a371a051 box27686_4_gram790_run0_eq (box27686_4_gram790_run32_eq)

def box27686_4_gram790 : Tree 12 := .close 38 0x862186b996b898b686a561a596758573827396719571a62176219840974084a721a761a587a380a3a2732173807376539143a3726352a62132a021a761a5a273527387a175a1a471a371a051
private theorem box27686_4_gram790_checked : box27686_4_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram788_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram790_run (by decide +kernel)

def box27686_4_gram788 : Tree 12 := .split 24 0x637232a08493a2732173a051974150319840914053714031327084a743a787a380735073a07275a1a471a37143717031 1 10 (145662115723982) box27686_4_gram789 box27686_4_gram790
private theorem box27686_4_gram788_checked : box27686_4_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram787_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram788_run box27686_4_gram788_left_eq box27686_4_gram788_right_eq box27686_4_gram789_checked box27686_4_gram790_checked

private def box27686_4_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram787_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a382732173a37296718671762198a032a0a94061a587a380a3a2732173a073807376a2a372705197315031a62132a021a761a5a27321735073a653a37263525371403132a063203210a27352732173a0739143a072607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram791_run0 : Option (Grid 12) := box27686_4_gram791_run0Rows.map Grid.ofRows
private theorem box27686_4_gram791_run0_eq : (box27686_4_gram787_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a382732173a37296718671762198a032a0a94061a587a380a3a2732173a073807376a2a372705197315031a62132a021a761a5a27321735073a653a37263525371403132a063203210a27352732173a0739143a072607287a175a1a471a371537143717031)) = box27686_4_gram791_run0 := by decide +kernel

private def box27686_4_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram791_run0.bind (run row27686Orientation.signs 24 0x862186b996b898b6617582a382732173a37296718671762198a032a0a94061a587a380a3a2732173a073807376a2a372))).map Grid.toRows)
private def box27686_4_gram791_run32 : Option (Grid 12) := box27686_4_gram791_run32Rows.map Grid.ofRows
private theorem box27686_4_gram791_run32_eq : (box27686_4_gram791_run0.bind (run row27686Orientation.signs 24 0x862186b996b898b6617582a382732173a37296718671762198a032a0a94061a587a380a3a2732173a073807376a2a372)) = box27686_4_gram791_run32 := by decide +kernel

private theorem box27686_4_gram791_run : box27686_4_gram787_right.bind (run row27686Orientation.signs 56 0x862186b996b898b6617582a382732173a37296718671762198a032a0a94061a587a380a3a2732173a073807376a2a372705197315031a62132a021a761a5a27321735073a653a37263525371403132a063203210a27352732173a0739143a072607287a175a1a471a371537143717031) = box27686_4_gram791_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x862186b996b898b6617582a382732173a37296718671762198a032a0a94061a587a380a3a2732173a073807376a2a372705197315031a62132a021a761a5a27321735073a653a37263525371403132a063203210a27352732173a0739143a072607287a175a1a471a371537143717031 box27686_4_gram791_run0_eq (box27686_4_gram791_run32_eq)

def box27686_4_gram791 : Tree 12 := .close 56 0x862186b996b898b6617582a382732173a37296718671762198a032a0a94061a587a380a3a2732173a073807376a2a372705197315031a62132a021a761a5a27321735073a653a37263525371403132a063203210a27352732173a0739143a072607287a175a1a471a371537143717031
private theorem box27686_4_gram791_checked : box27686_4_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram787_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram791_run (by decide +kernel)

def box27686_4_gram787 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-51183144233004) box27686_4_gram788 box27686_4_gram791
private theorem box27686_4_gram787_checked : box27686_4_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram786_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram787_run box27686_4_gram787_left_eq box27686_4_gram787_right_eq box27686_4_gram788_checked box27686_4_gram791_checked

private def box27686_4_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram786_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_4_gram792_run0 : Option (Grid 12) := box27686_4_gram792_run0Rows.map Grid.ofRows
private theorem box27686_4_gram792_run0_eq : (box27686_4_gram786_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_4_gram792_run0 := by decide +kernel

private theorem box27686_4_gram792_run : box27686_4_gram786_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_4_gram792_run0 :=
  box27686_4_gram792_run0_eq

private def box27686_4_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram792_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram792_left : Option (Grid 12) := box27686_4_gram792_leftRows.map Grid.ofRows
private theorem box27686_4_gram792_left_eq : splitChild? row27686Orientation.signs box27686_4_gram792_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram792_left := by decide +kernel

private def box27686_4_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram792_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram792_right : Option (Grid 12) := box27686_4_gram792_rightRows.map Grid.ofRows
private theorem box27686_4_gram792_right_eq : splitChild? row27686Orientation.signs box27686_4_gram792_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram792_right := by decide +kernel

private def box27686_4_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram792_left.bind (run row27686Orientation.signs 8 0x50315371403132705073a07275a17031))).map Grid.toRows)
private def box27686_4_gram793_run0 : Option (Grid 12) := box27686_4_gram793_run0Rows.map Grid.ofRows
private theorem box27686_4_gram793_run0_eq : (box27686_4_gram792_left.bind (run row27686Orientation.signs 8 0x50315371403132705073a07275a17031)) = box27686_4_gram793_run0 := by decide +kernel

private theorem box27686_4_gram793_run : box27686_4_gram792_left.bind (run row27686Orientation.signs 8 0x50315371403132705073a07275a17031) = box27686_4_gram793_run0 :=
  box27686_4_gram793_run0_eq

private def box27686_4_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram793_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram793_left : Option (Grid 12) := box27686_4_gram793_leftRows.map Grid.ofRows
private theorem box27686_4_gram793_left_eq : splitChild? row27686Orientation.signs box27686_4_gram793_run0 0 0 1 10 (145662115723982) false = box27686_4_gram793_left := by decide +kernel

private def box27686_4_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram793_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram793_right : Option (Grid 12) := box27686_4_gram793_rightRows.map Grid.ofRows
private theorem box27686_4_gram793_right_eq : splitChild? row27686Orientation.signs box27686_4_gram793_run0 0 0 1 10 (145662115723982) true = box27686_4_gram793_right := by decide +kernel

private def box27686_4_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram793_left.bind (run row27686Orientation.signs 32 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1a0518741503184a092a09840974084938193a9839783807398439143904384715371403198a084a0a94084a743a721a7a67587a380a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_4_gram794_run0 : Option (Grid 12) := box27686_4_gram794_run0Rows.map Grid.ofRows
private theorem box27686_4_gram794_run0_eq : (box27686_4_gram793_left.bind (run row27686Orientation.signs 32 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1a0518741503184a092a09840974084938193a9839783807398439143904384715371403198a084a0a94084a743a721a7a67587a380a3a27375a1a471a371a051)) = box27686_4_gram794_run0 := by decide +kernel

private def box27686_4_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram794_run0.bind (run row27686Orientation.signs 32 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1))).map Grid.toRows)
private def box27686_4_gram794_run32 : Option (Grid 12) := box27686_4_gram794_run32Rows.map Grid.ofRows
private theorem box27686_4_gram794_run32_eq : (box27686_4_gram794_run0.bind (run row27686Orientation.signs 32 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1)) = box27686_4_gram794_run32 := by decide +kernel

private def box27686_4_gram794_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram794_run32.bind (run row27686Orientation.signs 6 0x862186b996b882a7617596a3))).map Grid.toRows)
private def box27686_4_gram794_run64 : Option (Grid 12) := box27686_4_gram794_run64Rows.map Grid.ofRows
private theorem box27686_4_gram794_run64_eq : (box27686_4_gram794_run32.bind (run row27686Orientation.signs 6 0x862186b996b882a7617596a3)) = box27686_4_gram794_run64 := by decide +kernel

private theorem box27686_4_gram794_run : box27686_4_gram793_left.bind (run row27686Orientation.signs 70 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1a0518741503184a092a09840974084938193a9839783807398439143904384715371403198a084a0a94084a743a721a7a67587a380a3a27375a1a471a371a051) = box27686_4_gram794_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1a0518741503184a092a09840974084938193a9839783807398439143904384715371403198a084a0a94084a743a721a7a67587a380a3a27375a1a471a371a051 box27686_4_gram794_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1 box27686_4_gram794_run32_eq (box27686_4_gram794_run64_eq))

def box27686_4_gram794 : Tree 12 := .close 70 0x862186b996b882a7617596a3769263528741a6218621984086b963b996b8b39861a597838273527380739672637287a1a621862184a092a021a0a940984082a78193827380737692967287a1a0518741503184a092a09840974084938193a9839783807398439143904384715371403198a084a0a94084a743a721a7a67587a380a3a27375a1a471a371a051
private theorem box27686_4_gram794_checked : box27686_4_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram793_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram794_run (by decide +kernel)

private def box27686_4_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram793_right.bind (run row27686Orientation.signs 25 0x218686a561a585a382a38573a2738273a372a621a3212130321021a761a587a3a273a372a62132a0213032a7a273a371a051))).map Grid.toRows)
private def box27686_4_gram795_run0 : Option (Grid 12) := box27686_4_gram795_run0Rows.map Grid.ofRows
private theorem box27686_4_gram795_run0_eq : (box27686_4_gram793_right.bind (run row27686Orientation.signs 25 0x218686a561a585a382a38573a2738273a372a621a3212130321021a761a587a3a273a372a62132a0213032a7a273a371a051)) = box27686_4_gram795_run0 := by decide +kernel

private theorem box27686_4_gram795_run : box27686_4_gram793_right.bind (run row27686Orientation.signs 25 0x218686a561a585a382a38573a2738273a372a621a3212130321021a761a587a3a273a372a62132a0213032a7a273a371a051) = box27686_4_gram795_run0 :=
  box27686_4_gram795_run0_eq

def box27686_4_gram795 : Tree 12 := .close 25 0x218686a561a585a382a38573a2738273a372a621a3212130321021a761a587a3a273a372a62132a0213032a7a273a371a051
private theorem box27686_4_gram795_checked : box27686_4_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram793_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram795_run (by decide +kernel)

def box27686_4_gram793 : Tree 12 := .split 8 0x50315371403132705073a07275a17031 1 10 (145662115723982) box27686_4_gram794 box27686_4_gram795
private theorem box27686_4_gram793_checked : box27686_4_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram792_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram793_run box27686_4_gram793_left_eq box27686_4_gram793_right_eq box27686_4_gram794_checked box27686_4_gram795_checked

private def box27686_4_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram792_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783954396718621762198402130321043a721a761a587a382a380a38493a2738273a372a62184a032a098402130632084a721a787a380a3a273a073a372957154719731403132a082a732a7a273a0739143a07287a175a1a371537143717031))).map Grid.toRows)
private def box27686_4_gram796_run0 : Option (Grid 12) := box27686_4_gram796_run0Rows.map Grid.ofRows
private theorem box27686_4_gram796_run0_eq : (box27686_4_gram792_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783954396718621762198402130321043a721a761a587a382a380a38493a2738273a372a62184a032a098402130632084a721a787a380a3a273a073a372957154719731403132a082a732a7a273a0739143a07287a175a1a371537143717031)) = box27686_4_gram796_run0 := by decide +kernel

private def box27686_4_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram796_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6967563759783954396718621762198402130321043a721a761a587a382a380a38493a273))).map Grid.toRows)
private def box27686_4_gram796_run32 : Option (Grid 12) := box27686_4_gram796_run32Rows.map Grid.ofRows
private theorem box27686_4_gram796_run32_eq : (box27686_4_gram796_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6967563759783954396718621762198402130321043a721a761a587a382a380a38493a273)) = box27686_4_gram796_run32 := by decide +kernel

private theorem box27686_4_gram796_run : box27686_4_gram792_right.bind (run row27686Orientation.signs 54 0x63b996b8b39898b6967563759783954396718621762198402130321043a721a761a587a382a380a38493a2738273a372a62184a032a098402130632084a721a787a380a3a273a073a372957154719731403132a082a732a7a273a0739143a07287a175a1a371537143717031) = box27686_4_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b996b8b39898b6967563759783954396718621762198402130321043a721a761a587a382a380a38493a2738273a372a62184a032a098402130632084a721a787a380a3a273a073a372957154719731403132a082a732a7a273a0739143a07287a175a1a371537143717031 box27686_4_gram796_run0_eq (box27686_4_gram796_run32_eq)

def box27686_4_gram796 : Tree 12 := .close 54 0x63b996b8b39898b6967563759783954396718621762198402130321043a721a761a587a382a380a38493a2738273a372a62184a032a098402130632084a721a787a380a3a273a073a372957154719731403132a082a732a7a273a0739143a07287a175a1a371537143717031
private theorem box27686_4_gram796_checked : box27686_4_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram796_run (by decide +kernel)

def box27686_4_gram792 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-51183144233004) box27686_4_gram793 box27686_4_gram796
private theorem box27686_4_gram792_checked : box27686_4_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram786_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram792_run box27686_4_gram792_left_eq box27686_4_gram792_right_eq box27686_4_gram793_checked box27686_4_gram796_checked

def box27686_4_gram786 : Tree 12 := .split 4 0x923061a575a1a471 3 7 (71572960896630) box27686_4_gram787 box27686_4_gram792
private theorem box27686_4_gram786_checked : box27686_4_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram786_run box27686_4_gram786_left_eq box27686_4_gram786_right_eq box27686_4_gram787_checked box27686_4_gram792_checked

def box27686_4_gram776 : Tree 12 := .split 2 0x95415471 1 10 (133852244287610) box27686_4_gram777 box27686_4_gram786
theorem box27686_4_gram776_checked : box27686_4_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram776_run box27686_4_gram776_left_eq box27686_4_gram776_right_eq box27686_4_gram777_checked box27686_4_gram786_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
