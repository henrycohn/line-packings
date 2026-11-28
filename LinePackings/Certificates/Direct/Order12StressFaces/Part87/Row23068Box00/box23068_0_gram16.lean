module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00.Bounds

/-! # Gram checks for row 23068 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram0_right.bind (run row23068Orientation.signs 17 0x85b1502121303210b185215385b121303210b1852153213032102153ba8121303210))).map Grid.toRows)
private def box23068_0_gram16_run0 : Option (Grid 12) := box23068_0_gram16_run0Rows.map Grid.ofRows
private theorem box23068_0_gram16_run0_eq : (box23068_0_gram0_right.bind (run row23068Orientation.signs 17 0x85b1502121303210b185215385b121303210b1852153213032102153ba8121303210)) = box23068_0_gram16_run0 := by decide +kernel

private theorem box23068_0_gram16_run : box23068_0_gram0_right.bind (run row23068Orientation.signs 17 0x85b1502121303210b185215385b121303210b1852153213032102153ba8121303210) = box23068_0_gram16_run0 :=
  box23068_0_gram16_run0_eq

private def box23068_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram16_run0 0 0 0 5 (160921300645635) false).map Grid.toRows)
private def box23068_0_gram16_left : Option (Grid 12) := box23068_0_gram16_leftRows.map Grid.ofRows
private theorem box23068_0_gram16_left_eq : splitChild? row23068Orientation.signs box23068_0_gram16_run0 0 0 0 5 (160921300645635) false = box23068_0_gram16_left := by decide +kernel

private def box23068_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram16_run0 0 0 0 5 (160921300645635) true).map Grid.toRows)
private def box23068_0_gram16_right : Option (Grid 12) := box23068_0_gram16_rightRows.map Grid.ofRows
private theorem box23068_0_gram16_right_eq : splitChild? row23068Orientation.signs box23068_0_gram16_run0 0 0 0 5 (160921300645635) true = box23068_0_gram16_right := by decide +kernel

private def box23068_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram16_left.bind (run row23068Orientation.signs 31 0xb281b25182312150321081b5b185825385b185315021215021305320321082b581b5b185b251853150212150213053103210502121502130321050212150))).map Grid.toRows)
private def box23068_0_gram17_run0 : Option (Grid 12) := box23068_0_gram17_run0Rows.map Grid.ofRows
private theorem box23068_0_gram17_run0_eq : (box23068_0_gram16_left.bind (run row23068Orientation.signs 31 0xb281b25182312150321081b5b185825385b185315021215021305320321082b581b5b185b251853150212150213053103210502121502130321050212150)) = box23068_0_gram17_run0 := by decide +kernel

private theorem box23068_0_gram17_run : box23068_0_gram16_left.bind (run row23068Orientation.signs 31 0xb281b25182312150321081b5b185825385b185315021215021305320321082b581b5b185b251853150212150213053103210502121502130321050212150) = box23068_0_gram17_run0 :=
  box23068_0_gram17_run0_eq

def box23068_0_gram17 : Tree 12 := .close 31 0xb281b25182312150321081b5b185825385b185315021215021305320321082b581b5b185b251853150212150213053103210502121502130321050212150
private theorem box23068_0_gram17_checked : box23068_0_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram17_run (by decide +kernel)

private def box23068_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram16_right.bind (run row23068Orientation.signs 1 0x7032))).map Grid.toRows)
private def box23068_0_gram18_run0 : Option (Grid 12) := box23068_0_gram18_run0Rows.map Grid.ofRows
private theorem box23068_0_gram18_run0_eq : (box23068_0_gram16_right.bind (run row23068Orientation.signs 1 0x7032)) = box23068_0_gram18_run0 := by decide +kernel

private theorem box23068_0_gram18_run : box23068_0_gram16_right.bind (run row23068Orientation.signs 1 0x7032) = box23068_0_gram18_run0 :=
  box23068_0_gram18_run0_eq

private def box23068_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram18_run0 0 0 1 11 (108728541120882) false).map Grid.toRows)
private def box23068_0_gram18_left : Option (Grid 12) := box23068_0_gram18_leftRows.map Grid.ofRows
private theorem box23068_0_gram18_left_eq : splitChild? row23068Orientation.signs box23068_0_gram18_run0 0 0 1 11 (108728541120882) false = box23068_0_gram18_left := by decide +kernel

private def box23068_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram18_run0 0 0 1 11 (108728541120882) true).map Grid.toRows)
private def box23068_0_gram18_right : Option (Grid 12) := box23068_0_gram18_rightRows.map Grid.ofRows
private theorem box23068_0_gram18_right_eq : splitChild? row23068Orientation.signs box23068_0_gram18_run0 0 0 1 11 (108728541120882) true = box23068_0_gram18_right := by decide +kernel

private def box23068_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram18_left.bind (run row23068Orientation.signs 2 0x421085b1))).map Grid.toRows)
private def box23068_0_gram19_run0 : Option (Grid 12) := box23068_0_gram19_run0Rows.map Grid.ofRows
private theorem box23068_0_gram19_run0_eq : (box23068_0_gram18_left.bind (run row23068Orientation.signs 2 0x421085b1)) = box23068_0_gram19_run0 := by decide +kernel

private theorem box23068_0_gram19_run : box23068_0_gram18_left.bind (run row23068Orientation.signs 2 0x421085b1) = box23068_0_gram19_run0 :=
  box23068_0_gram19_run0_eq

private def box23068_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram19_run0 0 0 0 5 (182539309845540) false).map Grid.toRows)
private def box23068_0_gram19_left : Option (Grid 12) := box23068_0_gram19_leftRows.map Grid.ofRows
private theorem box23068_0_gram19_left_eq : splitChild? row23068Orientation.signs box23068_0_gram19_run0 0 0 0 5 (182539309845540) false = box23068_0_gram19_left := by decide +kernel

private def box23068_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram19_run0 0 0 0 5 (182539309845540) true).map Grid.toRows)
private def box23068_0_gram19_right : Option (Grid 12) := box23068_0_gram19_rightRows.map Grid.ofRows
private theorem box23068_0_gram19_right_eq : splitChild? row23068Orientation.signs box23068_0_gram19_run0 0 0 0 5 (182539309845540) true = box23068_0_gram19_right := by decide +kernel

private def box23068_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram19_left.bind (run row23068Orientation.signs 32 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b571948753215360527532713240616490746091607640213076206510321061b52153b7526052753221306510321061b591736052713265b061b0b251b05121505310))).map Grid.toRows)
private def box23068_0_gram20_run0 : Option (Grid 12) := box23068_0_gram20_run0Rows.map Grid.ofRows
private theorem box23068_0_gram20_run0_eq : (box23068_0_gram19_left.bind (run row23068Orientation.signs 32 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b571948753215360527532713240616490746091607640213076206510321061b52153b7526052753221306510321061b591736052713265b061b0b251b05121505310)) = box23068_0_gram20_run0 := by decide +kernel

private def box23068_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram20_run0.bind (run row23068Orientation.signs 32 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b57194))).map Grid.toRows)
private def box23068_0_gram20_run32 : Option (Grid 12) := box23068_0_gram20_run32Rows.map Grid.ofRows
private theorem box23068_0_gram20_run32_eq : (box23068_0_gram20_run0.bind (run row23068Orientation.signs 32 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b57194)) = box23068_0_gram20_run32 := by decide +kernel

private def box23068_0_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram20_run32.bind (run row23068Orientation.signs 17 0xb7a87194a18487537532713274b1b75121303210b7a884a771948753215375327132))).map Grid.toRows)
private def box23068_0_gram20_run64 : Option (Grid 12) := box23068_0_gram20_run64Rows.map Grid.ofRows
private theorem box23068_0_gram20_run64_eq : (box23068_0_gram20_run32.bind (run row23068Orientation.signs 17 0xb7a87194a18487537532713274b1b75121303210b7a884a771948753215375327132)) = box23068_0_gram20_run64 := by decide +kernel

private theorem box23068_0_gram20_run : box23068_0_gram19_left.bind (run row23068Orientation.signs 81 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b571948753215360527532713240616490746091607640213076206510321061b52153b7526052753221306510321061b591736052713265b061b0b251b05121505310) = box23068_0_gram20_run64 :=
  run_from_eq row23068Orientation.signs 32 49 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b571948753215360527532713240616490746091607640213076206510321061b52153b7526052753221306510321061b591736052713265b061b0b251b05121505310 box23068_0_gram20_run0_eq (run_from_eq row23068Orientation.signs 32 17 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b57194 box23068_0_gram20_run32_eq (box23068_0_gram20_run64_eq))

private def box23068_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram20_run64 0 0 1 11 (93414577500311) false).map Grid.toRows)
private def box23068_0_gram20_left : Option (Grid 12) := box23068_0_gram20_leftRows.map Grid.ofRows
private theorem box23068_0_gram20_left_eq : splitChild? row23068Orientation.signs box23068_0_gram20_run64 0 0 1 11 (93414577500311) false = box23068_0_gram20_left := by decide +kernel

private def box23068_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram20_run64 0 0 1 11 (93414577500311) true).map Grid.toRows)
private def box23068_0_gram20_right : Option (Grid 12) := box23068_0_gram20_rightRows.map Grid.ofRows
private theorem box23068_0_gram20_right_eq : splitChild? row23068Orientation.signs box23068_0_gram20_run64 0 0 1 11 (93414577500311) true = box23068_0_gram20_right := by decide +kernel

private def box23068_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram20_left.bind (run row23068Orientation.signs 14 0xb18585a4a573a5818461a3b861b5a1b486b185b154b1ba71b351b321))).map Grid.toRows)
private def box23068_0_gram21_run0 : Option (Grid 12) := box23068_0_gram21_run0Rows.map Grid.ofRows
private theorem box23068_0_gram21_run0_eq : (box23068_0_gram20_left.bind (run row23068Orientation.signs 14 0xb18585a4a573a5818461a3b861b5a1b486b185b154b1ba71b351b321)) = box23068_0_gram21_run0 := by decide +kernel

private theorem box23068_0_gram21_run : box23068_0_gram20_left.bind (run row23068Orientation.signs 14 0xb18585a4a573a5818461a3b861b5a1b486b185b154b1ba71b351b321) = box23068_0_gram21_run0 :=
  box23068_0_gram21_run0_eq

def box23068_0_gram21 : Tree 12 := .close 14 0xb18585a4a573a5818461a3b861b5a1b486b185b154b1ba71b351b321
private theorem box23068_0_gram21_checked : box23068_0_gram21.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram21_run (by decide +kernel)

private def box23068_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram20_right.bind (run row23068Orientation.signs 16 0xb18585a4a57354b1a58184616490b460a3b886b185b1ba714061b751b35161b0))).map Grid.toRows)
private def box23068_0_gram22_run0 : Option (Grid 12) := box23068_0_gram22_run0Rows.map Grid.ofRows
private theorem box23068_0_gram22_run0_eq : (box23068_0_gram20_right.bind (run row23068Orientation.signs 16 0xb18585a4a57354b1a58184616490b460a3b886b185b1ba714061b751b35161b0)) = box23068_0_gram22_run0 := by decide +kernel

private theorem box23068_0_gram22_run : box23068_0_gram20_right.bind (run row23068Orientation.signs 16 0xb18585a4a57354b1a58184616490b460a3b886b185b1ba714061b751b35161b0) = box23068_0_gram22_run0 :=
  box23068_0_gram22_run0_eq

def box23068_0_gram22 : Tree 12 := .close 16 0xb18585a4a57354b1a58184616490b460a3b886b185b1ba714061b751b35161b0
private theorem box23068_0_gram22_checked : box23068_0_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box23068_0_gram22_run (by decide +kernel)

def box23068_0_gram20 : Tree 12 := .split 81 0xb7a87194a18487537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210719421537532713274b14061b75161b06490b460916021303210b7a861b571948753215360527532713240616490746091607640213076206510321061b52153b7526052753221306510321061b591736052713265b061b0b251b05121505310 1 11 (93414577500311) box23068_0_gram21 box23068_0_gram22
private theorem box23068_0_gram20_checked : box23068_0_gram20.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box23068_0_gram20_run box23068_0_gram20_left_eq box23068_0_gram20_right_eq box23068_0_gram21_checked box23068_0_gram22_checked

private def box23068_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram19_right.bind (run row23068Orientation.signs 27 0xb75171947431b7a871948753753271327431321071942153713232102153b79691b0b960b4603210827387532153b051423121505310))).map Grid.toRows)
private def box23068_0_gram23_run0 : Option (Grid 12) := box23068_0_gram23_run0Rows.map Grid.ofRows
private theorem box23068_0_gram23_run0_eq : (box23068_0_gram19_right.bind (run row23068Orientation.signs 27 0xb75171947431b7a871948753753271327431321071942153713232102153b79691b0b960b4603210827387532153b051423121505310)) = box23068_0_gram23_run0 := by decide +kernel

private theorem box23068_0_gram23_run : box23068_0_gram19_right.bind (run row23068Orientation.signs 27 0xb75171947431b7a871948753753271327431321071942153713232102153b79691b0b960b4603210827387532153b051423121505310) = box23068_0_gram23_run0 :=
  box23068_0_gram23_run0_eq

private def box23068_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram23_run0 0 0 1 11 (93414577500311) false).map Grid.toRows)
private def box23068_0_gram23_left : Option (Grid 12) := box23068_0_gram23_leftRows.map Grid.ofRows
private theorem box23068_0_gram23_left_eq : splitChild? row23068Orientation.signs box23068_0_gram23_run0 0 0 1 11 (93414577500311) false = box23068_0_gram23_left := by decide +kernel

private def box23068_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram23_run0 0 0 1 11 (93414577500311) true).map Grid.toRows)
private def box23068_0_gram23_right : Option (Grid 12) := box23068_0_gram23_rightRows.map Grid.ofRows
private theorem box23068_0_gram23_right_eq : splitChild? row23068Orientation.signs box23068_0_gram23_run0 0 0 1 11 (93414577500311) true = box23068_0_gram23_right := by decide +kernel

private def box23068_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram23_left.bind (run row23068Orientation.signs 32 0xa432428143718271327173214321a3b874a842a884a7817571a4a19487a3a273a17387b174b1ba71b751a9b8a3b8b7a8719498b384b174b1b781ba71b75143b091b0b490b960b460b7a87194a1848753825385b184b174b1b351b051))).map Grid.toRows)
private def box23068_0_gram24_run0 : Option (Grid 12) := box23068_0_gram24_run0Rows.map Grid.ofRows
private theorem box23068_0_gram24_run0_eq : (box23068_0_gram23_left.bind (run row23068Orientation.signs 32 0xa432428143718271327173214321a3b874a842a884a7817571a4a19487a3a273a17387b174b1ba71b751a9b8a3b8b7a8719498b384b174b1b781ba71b75143b091b0b490b960b460b7a87194a1848753825385b184b174b1b351b051)) = box23068_0_gram24_run0 := by decide +kernel

private def box23068_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram24_run0.bind (run row23068Orientation.signs 14 0xa432428143718271327173214321a3b874a842a884a7817571a4a194))).map Grid.toRows)
private def box23068_0_gram24_run32 : Option (Grid 12) := box23068_0_gram24_run32Rows.map Grid.ofRows
private theorem box23068_0_gram24_run32_eq : (box23068_0_gram24_run0.bind (run row23068Orientation.signs 14 0xa432428143718271327173214321a3b874a842a884a7817571a4a194)) = box23068_0_gram24_run32 := by decide +kernel

private theorem box23068_0_gram24_run : box23068_0_gram23_left.bind (run row23068Orientation.signs 46 0xa432428143718271327173214321a3b874a842a884a7817571a4a19487a3a273a17387b174b1ba71b751a9b8a3b8b7a8719498b384b174b1b781ba71b75143b091b0b490b960b460b7a87194a1848753825385b184b174b1b351b051) = box23068_0_gram24_run32 :=
  run_from_eq row23068Orientation.signs 32 14 0xa432428143718271327173214321a3b874a842a884a7817571a4a19487a3a273a17387b174b1ba71b751a9b8a3b8b7a8719498b384b174b1b781ba71b75143b091b0b490b960b460b7a87194a1848753825385b184b174b1b351b051 box23068_0_gram24_run0_eq (box23068_0_gram24_run32_eq)

def box23068_0_gram24 : Tree 12 := .close 46 0xa432428143718271327173214321a3b874a842a884a7817571a4a19487a3a273a17387b174b1ba71b751a9b8a3b8b7a8719498b384b174b1b781ba71b75143b091b0b490b960b460b7a87194a1848753825385b184b174b1b351b051
private theorem box23068_0_gram24_checked : box23068_0_gram24.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram24_run (by decide +kernel)

private def box23068_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram23_right.bind (run row23068Orientation.signs 30 0x81b585a4a57384b154b1a581b471b7517321a3b8b7a87194a184217384b174b1ba71b751b460b7a884a77194a184875385b174b1ba81b751b351b051))).map Grid.toRows)
private def box23068_0_gram25_run0 : Option (Grid 12) := box23068_0_gram25_run0Rows.map Grid.ofRows
private theorem box23068_0_gram25_run0_eq : (box23068_0_gram23_right.bind (run row23068Orientation.signs 30 0x81b585a4a57384b154b1a581b471b7517321a3b8b7a87194a184217384b174b1ba71b751b460b7a884a77194a184875385b174b1ba81b751b351b051)) = box23068_0_gram25_run0 := by decide +kernel

private theorem box23068_0_gram25_run : box23068_0_gram23_right.bind (run row23068Orientation.signs 30 0x81b585a4a57384b154b1a581b471b7517321a3b8b7a87194a184217384b174b1ba71b751b460b7a884a77194a184875385b174b1ba81b751b351b051) = box23068_0_gram25_run0 :=
  box23068_0_gram25_run0_eq

def box23068_0_gram25 : Tree 12 := .close 30 0x81b585a4a57384b154b1a581b471b7517321a3b8b7a87194a184217384b174b1ba71b751b460b7a884a77194a184875385b174b1ba81b751b351b051
private theorem box23068_0_gram25_checked : box23068_0_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box23068_0_gram25_run (by decide +kernel)

def box23068_0_gram23 : Tree 12 := .split 27 0xb75171947431b7a871948753753271327431321071942153713232102153b79691b0b960b4603210827387532153b051423121505310 1 11 (93414577500311) box23068_0_gram24 box23068_0_gram25
private theorem box23068_0_gram23_checked : box23068_0_gram23.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box23068_0_gram23_run box23068_0_gram23_left_eq box23068_0_gram23_right_eq box23068_0_gram24_checked box23068_0_gram25_checked

def box23068_0_gram19 : Tree 12 := .split 2 0x421085b1 0 5 (182539309845540) box23068_0_gram20 box23068_0_gram23
private theorem box23068_0_gram19_checked : box23068_0_gram19.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box23068_0_gram19_run box23068_0_gram19_left_eq box23068_0_gram19_right_eq box23068_0_gram20_checked box23068_0_gram23_checked

private def box23068_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram18_right.bind (run row23068Orientation.signs 32 0x719474609160764061b585b1406161b0651061b5b18585b1b05161b0b185763285b1b781b0516510631061b5b185875385b161b081b5b185917365b2713285b1ba81b251b05121303210))).map Grid.toRows)
private def box23068_0_gram26_run0 : Option (Grid 12) := box23068_0_gram26_run0Rows.map Grid.ofRows
private theorem box23068_0_gram26_run0_eq : (box23068_0_gram18_right.bind (run row23068Orientation.signs 32 0x719474609160764061b585b1406161b0651061b5b18585b1b05161b0b185763285b1b781b0516510631061b5b185875385b161b081b5b185917365b2713285b1ba81b251b05121303210)) = box23068_0_gram26_run0 := by decide +kernel

private def box23068_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram26_run0.bind (run row23068Orientation.signs 5 0x719474609160764061b5))).map Grid.toRows)
private def box23068_0_gram26_run32 : Option (Grid 12) := box23068_0_gram26_run32Rows.map Grid.ofRows
private theorem box23068_0_gram26_run32_eq : (box23068_0_gram26_run0.bind (run row23068Orientation.signs 5 0x719474609160764061b5)) = box23068_0_gram26_run32 := by decide +kernel

private theorem box23068_0_gram26_run : box23068_0_gram18_right.bind (run row23068Orientation.signs 37 0x719474609160764061b585b1406161b0651061b5b18585b1b05161b0b185763285b1b781b0516510631061b5b185875385b161b081b5b185917365b2713285b1ba81b251b05121303210) = box23068_0_gram26_run32 :=
  run_from_eq row23068Orientation.signs 32 5 0x719474609160764061b585b1406161b0651061b5b18585b1b05161b0b185763285b1b781b0516510631061b5b185875385b161b081b5b185917365b2713285b1ba81b251b05121303210 box23068_0_gram26_run0_eq (box23068_0_gram26_run32_eq)

private def box23068_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram26_run32 0 0 0 5 (182539309845540) false).map Grid.toRows)
private def box23068_0_gram26_left : Option (Grid 12) := box23068_0_gram26_leftRows.map Grid.ofRows
private theorem box23068_0_gram26_left_eq : splitChild? row23068Orientation.signs box23068_0_gram26_run32 0 0 0 5 (182539309845540) false = box23068_0_gram26_left := by decide +kernel

private def box23068_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram26_run32 0 0 0 5 (182539309845540) true).map Grid.toRows)
private def box23068_0_gram26_right : Option (Grid 12) := box23068_0_gram26_rightRows.map Grid.ofRows
private theorem box23068_0_gram26_right_eq : splitChild? row23068Orientation.signs box23068_0_gram26_run32 0 0 0 5 (182539309845540) true = box23068_0_gram26_right := by decide +kernel

private def box23068_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram26_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_0_gram27_run0 : Option (Grid 12) := box23068_0_gram27_run0Rows.map Grid.ofRows
private theorem box23068_0_gram27_run0_eq : (box23068_0_gram26_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_0_gram27_run0 := by decide +kernel

private theorem box23068_0_gram27_run : box23068_0_gram26_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_0_gram27_run0 :=
  box23068_0_gram27_run0_eq

def box23068_0_gram27 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_0_gram27_checked : box23068_0_gram27.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram27_run (by decide +kernel)

private def box23068_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram26_right.bind (run row23068Orientation.signs 32 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751b4906490b46091603210b7a884a77194a184875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310))).map Grid.toRows)
private def box23068_0_gram28_run0 : Option (Grid 12) := box23068_0_gram28_run0Rows.map Grid.ofRows
private theorem box23068_0_gram28_run0_eq : (box23068_0_gram26_right.bind (run row23068Orientation.signs 32 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751b4906490b46091603210b7a884a77194a184875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310)) = box23068_0_gram28_run0 := by decide +kernel

private def box23068_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram28_run0.bind (run row23068Orientation.signs 32 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751))).map Grid.toRows)
private def box23068_0_gram28_run32 : Option (Grid 12) := box23068_0_gram28_run32Rows.map Grid.ofRows
private theorem box23068_0_gram28_run32_eq : (box23068_0_gram28_run0.bind (run row23068Orientation.signs 32 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751)) = box23068_0_gram28_run32 := by decide +kernel

private def box23068_0_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram28_run32.bind (run row23068Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box23068_0_gram28_run64 : Option (Grid 12) := box23068_0_gram28_run64Rows.map Grid.ofRows
private theorem box23068_0_gram28_run64_eq : (box23068_0_gram28_run32.bind (run row23068Orientation.signs 1 0x71a4)) = box23068_0_gram28_run64 := by decide +kernel

private theorem box23068_0_gram28_run : box23068_0_gram26_right.bind (run row23068Orientation.signs 65 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751b4906490b46091603210b7a884a77194a184875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310) = box23068_0_gram28_run64 :=
  run_from_eq row23068Orientation.signs 32 33 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751b4906490b46091603210b7a884a77194a184875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310 box23068_0_gram28_run0_eq (run_from_eq row23068Orientation.signs 32 1 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751 box23068_0_gram28_run32_eq (box23068_0_gram28_run64_eq))

def box23068_0_gram28 : Tree 12 := .close 65 0x71a4a174a17374b1b471b7517490a3b8b7a871b5b375b1757194709487a3753287b174b1ba71b7513210a3b8b7a87194a184875321537532713274b1ba718461b751b4906490b46091603210b7a884a77194a184875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310
private theorem box23068_0_gram28_checked : box23068_0_gram28.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box23068_0_gram28_run (by decide +kernel)

def box23068_0_gram26 : Tree 12 := .split 37 0x719474609160764061b585b1406161b0651061b5b18585b1b05161b0b185763285b1b781b0516510631061b5b185875385b161b081b5b185917365b2713285b1ba81b251b05121303210 0 5 (182539309845540) box23068_0_gram27 box23068_0_gram28
private theorem box23068_0_gram26_checked : box23068_0_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box23068_0_gram26_run box23068_0_gram26_left_eq box23068_0_gram26_right_eq box23068_0_gram27_checked box23068_0_gram28_checked

def box23068_0_gram18 : Tree 12 := .split 1 0x7032 1 11 (108728541120882) box23068_0_gram19 box23068_0_gram26
private theorem box23068_0_gram18_checked : box23068_0_gram18.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box23068_0_gram18_run box23068_0_gram18_left_eq box23068_0_gram18_right_eq box23068_0_gram19_checked box23068_0_gram26_checked

def box23068_0_gram16 : Tree 12 := .split 17 0x85b1502121303210b185215385b121303210b1852153213032102153ba8121303210 0 5 (160921300645635) box23068_0_gram17 box23068_0_gram18
theorem box23068_0_gram16_checked : box23068_0_gram16.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_0_gram16_run box23068_0_gram16_left_eq box23068_0_gram16_right_eq box23068_0_gram17_checked box23068_0_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
