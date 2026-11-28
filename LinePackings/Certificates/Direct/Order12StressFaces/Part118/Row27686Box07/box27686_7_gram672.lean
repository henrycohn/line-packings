module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram671_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram672_run0 : Option (Grid 12) := box27686_7_gram672_run0Rows.map Grid.ofRows
private theorem box27686_7_gram672_run0_eq : (box27686_7_gram671_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram672_run0 := by decide +kernel

private theorem box27686_7_gram672_run : box27686_7_gram671_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram672_run0 :=
  box27686_7_gram672_run0_eq

private def box27686_7_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram672_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram672_left : Option (Grid 12) := box27686_7_gram672_leftRows.map Grid.ofRows
private theorem box27686_7_gram672_left_eq : splitChild? row27686Orientation.signs box27686_7_gram672_run0 0 0 3 7 (24322323144044) false = box27686_7_gram672_left := by decide +kernel

private def box27686_7_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram672_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram672_right : Option (Grid 12) := box27686_7_gram672_rightRows.map Grid.ofRows
private theorem box27686_7_gram672_right_eq : splitChild? row27686Orientation.signs box27686_7_gram672_run0 0 0 3 7 (24322323144044) true = box27686_7_gram672_right := by decide +kernel

private def box27686_7_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram672_left.bind (run row27686Orientation.signs 7 0x9140213021734031327043717031))).map Grid.toRows)
private def box27686_7_gram673_run0 : Option (Grid 12) := box27686_7_gram673_run0Rows.map Grid.ofRows
private theorem box27686_7_gram673_run0_eq : (box27686_7_gram672_left.bind (run row27686Orientation.signs 7 0x9140213021734031327043717031)) = box27686_7_gram673_run0 := by decide +kernel

private theorem box27686_7_gram673_run : box27686_7_gram672_left.bind (run row27686Orientation.signs 7 0x9140213021734031327043717031) = box27686_7_gram673_run0 :=
  box27686_7_gram673_run0_eq

private def box27686_7_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram673_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram673_left : Option (Grid 12) := box27686_7_gram673_leftRows.map Grid.ofRows
private theorem box27686_7_gram673_left_eq : splitChild? row27686Orientation.signs box27686_7_gram673_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram673_left := by decide +kernel

private def box27686_7_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram673_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram673_right : Option (Grid 12) := box27686_7_gram673_rightRows.map Grid.ofRows
private theorem box27686_7_gram673_right_eq : splitChild? row27686Orientation.signs box27686_7_gram673_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram673_right := by decide +kernel

private def box27686_7_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram673_left.bind (run row27686Orientation.signs 32 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a34184a0a490a94097409140917487a3b7938493a9839783527381732173a073807376536372809198715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram674_run0 : Option (Grid 12) := box27686_7_gram674_run0Rows.map Grid.ofRows
private theorem box27686_7_gram674_run0_eq : (box27686_7_gram673_left.bind (run row27686Orientation.signs 32 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a34184a0a490a94097409140917487a3b7938493a9839783527381732173a073807376536372809198715371a34197314031327087a3914375a1a471a37143717031)) = box27686_7_gram674_run0 := by decide +kernel

private def box27686_7_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram674_run0.bind (run row27686Orientation.signs 32 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a341))).map Grid.toRows)
private def box27686_7_gram674_run32 : Option (Grid 12) := box27686_7_gram674_run32Rows.map Grid.ofRows
private theorem box27686_7_gram674_run32_eq : (box27686_7_gram674_run0.bind (run row27686Orientation.signs 32 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a341)) = box27686_7_gram674_run32 := by decide +kernel

private def box27686_7_gram674_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram674_run32.bind (run row27686Orientation.signs 32 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b573))).map Grid.toRows)
private def box27686_7_gram674_run64 : Option (Grid 12) := box27686_7_gram674_run64Rows.map Grid.ofRows
private theorem box27686_7_gram674_run64_eq : (box27686_7_gram674_run32.bind (run row27686Orientation.signs 32 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b573)) = box27686_7_gram674_run64 := by decide +kernel

private def box27686_7_gram674_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram674_run64.bind (run row27686Orientation.signs 4 0x917696a561a5a685))).map Grid.toRows)
private def box27686_7_gram674_run96 : Option (Grid 12) := box27686_7_gram674_run96Rows.map Grid.ofRows
private theorem box27686_7_gram674_run96_eq : (box27686_7_gram674_run64.bind (run row27686Orientation.signs 4 0x917696a561a5a685)) = box27686_7_gram674_run96 := by decide +kernel

private theorem box27686_7_gram674_run : box27686_7_gram673_left.bind (run row27686Orientation.signs 100 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a34184a0a490a94097409140917487a3b7938493a9839783527381732173a073807376536372809198715371a34197314031327087a3914375a1a471a37143717031) = box27686_7_gram674_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a34184a0a490a94097409140917487a3b7938493a9839783527381732173a073807376536372809198715371a34197314031327087a3914375a1a471a37143717031 box27686_7_gram674_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a341 box27686_7_gram674_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b573 box27686_7_gram674_run64_eq (box27686_7_gram674_run96_eq)))

def box27686_7_gram674 : Tree 12 := .close 100 0x917696a561a5a685a974917476b3b7a396a3a693a98397836352ba32763287a1b781957185718741973186b963b996b8b398b198a38752b6b265b7949174b2a39783b1839873b57395738573a2738173967287a18741a34197318621a490a940b398917498a392a38493a983b783978390839873a27382738173a0736152a091809184718741a34184a0a490a94097409140917487a3b7938493a9839783527381732173a073807376536372809198715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_7_gram674_checked : box27686_7_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram674_run (by decide +kernel)

private def box27686_7_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram673_right.bind (run row27686Orientation.signs 32 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a65363528471874163209810321084a587a384938573527381732173a0738073987185715471a341973140312130321087a321739143607287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_7_gram675_run0 : Option (Grid 12) := box27686_7_gram675_run0Rows.map Grid.ofRows
private theorem box27686_7_gram675_run0_eq : (box27686_7_gram673_right.bind (run row27686Orientation.signs 32 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a65363528471874163209810321084a587a384938573527381732173a0738073987185715471a341973140312130321087a321739143607287a175a1a471a37153714371703121303210)) = box27686_7_gram675_run0 := by decide +kernel

private def box27686_7_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram675_run0.bind (run row27686Orientation.signs 32 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a6536352847187416320))).map Grid.toRows)
private def box27686_7_gram675_run32 : Option (Grid 12) := box27686_7_gram675_run32Rows.map Grid.ofRows
private theorem box27686_7_gram675_run32_eq : (box27686_7_gram675_run0.bind (run row27686Orientation.signs 32 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a6536352847187416320)) = box27686_7_gram675_run32 := by decide +kernel

private def box27686_7_gram675_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram675_run32.bind (run row27686Orientation.signs 5 0x96436492967264726372))).map Grid.toRows)
private def box27686_7_gram675_run64 : Option (Grid 12) := box27686_7_gram675_run64Rows.map Grid.ofRows
private theorem box27686_7_gram675_run64_eq : (box27686_7_gram675_run32.bind (run row27686Orientation.signs 5 0x96436492967264726372)) = box27686_7_gram675_run64 := by decide +kernel

private theorem box27686_7_gram675_run : box27686_7_gram673_right.bind (run row27686Orientation.signs 69 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a65363528471874163209810321084a587a384938573527381732173a0738073987185715471a341973140312130321087a321739143607287a175a1a471a37153714371703121303210) = box27686_7_gram675_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a65363528471874163209810321084a587a384938573527381732173a0738073987185715471a341973140312130321087a321739143607287a175a1a471a37153714371703121303210 box27686_7_gram675_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a6536352847187416320 box27686_7_gram675_run32_eq (box27686_7_gram675_run64_eq))

def box27686_7_gram675 : Tree 12 := .close 69 0x9643649296726472637276919671974163b996b8b39861a592a3a27376a24231a6218621a94098409140321061a591748493a9839783a2738273817321738073a65363528471874163209810321084a587a384938573527381732173a0738073987185715471a341973140312130321087a321739143607287a175a1a471a37153714371703121303210
private theorem box27686_7_gram675_checked : box27686_7_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram673_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram675_run (by decide +kernel)

def box27686_7_gram673 : Tree 12 := .split 7 0x9140213021734031327043717031 1 7 (-76084880933175) box27686_7_gram674 box27686_7_gram675
private theorem box27686_7_gram673_checked : box27686_7_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram673_run box27686_7_gram673_left_eq box27686_7_gram673_right_eq box27686_7_gram674_checked box27686_7_gram675_checked

private def box27686_7_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram672_right.bind (run row27686Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27686_7_gram676_run0 : Option (Grid 12) := box27686_7_gram676_run0Rows.map Grid.ofRows
private theorem box27686_7_gram676_run0_eq : (box27686_7_gram672_right.bind (run row27686Orientation.signs 3 0x914040314371)) = box27686_7_gram676_run0 := by decide +kernel

private theorem box27686_7_gram676_run : box27686_7_gram672_right.bind (run row27686Orientation.signs 3 0x914040314371) = box27686_7_gram676_run0 :=
  box27686_7_gram676_run0_eq

private def box27686_7_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram676_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram676_left : Option (Grid 12) := box27686_7_gram676_leftRows.map Grid.ofRows
private theorem box27686_7_gram676_left_eq : splitChild? row27686Orientation.signs box27686_7_gram676_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram676_left := by decide +kernel

private def box27686_7_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram676_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram676_right : Option (Grid 12) := box27686_7_gram676_rightRows.map Grid.ofRows
private theorem box27686_7_gram676_right_eq : splitChild? row27686Orientation.signs box27686_7_gram676_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram676_right := by decide +kernel

private def box27686_7_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram676_left.bind (run row27686Orientation.signs 30 0x40a940a8a094a084a983a08398738073809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_7_gram677_run0 : Option (Grid 12) := box27686_7_gram677_run0Rows.map Grid.ofRows
private theorem box27686_7_gram677_run0_eq : (box27686_7_gram676_left.bind (run row27686Orientation.signs 30 0x40a940a8a094a084a983a08398738073809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031)) = box27686_7_gram677_run0 := by decide +kernel

private theorem box27686_7_gram677_run : box27686_7_gram676_left.bind (run row27686Orientation.signs 30 0x40a940a8a094a084a983a08398738073809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031) = box27686_7_gram677_run0 :=
  box27686_7_gram677_run0_eq

def box27686_7_gram677 : Tree 12 := .close 30 0x40a940a8a094a084a983a08398738073809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031
private theorem box27686_7_gram677_checked : box27686_7_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram676_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram677_run (by decide +kernel)

private def box27686_7_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram676_right.bind (run row27686Orientation.signs 32 0x9863967263727691967163b996b8b39861a5a62186219840321061a5917492a384939783a2738273817321738073a6537653635284719741874184a0a94091409810321087a38493a983527381732173a073807363729871a34197314031327087a3914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_7_gram678_run0 : Option (Grid 12) := box27686_7_gram678_run0Rows.map Grid.ofRows
private theorem box27686_7_gram678_run0_eq : (box27686_7_gram676_right.bind (run row27686Orientation.signs 32 0x9863967263727691967163b996b8b39861a5a62186219840321061a5917492a384939783a2738273817321738073a6537653635284719741874184a0a94091409810321087a38493a983527381732173a073807363729871a34197314031327087a3914387a175a1a471a371537143717031)) = box27686_7_gram678_run0 := by decide +kernel

private def box27686_7_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram678_run0.bind (run row27686Orientation.signs 25 0x9863967263727691967163b996b8b39861a5a62186219840321061a5917492a384939783a2738273817321738073a6537653))).map Grid.toRows)
private def box27686_7_gram678_run32 : Option (Grid 12) := box27686_7_gram678_run32Rows.map Grid.ofRows
private theorem box27686_7_gram678_run32_eq : (box27686_7_gram678_run0.bind (run row27686Orientation.signs 25 0x9863967263727691967163b996b8b39861a5a62186219840321061a5917492a384939783a2738273817321738073a6537653)) = box27686_7_gram678_run32 := by decide +kernel

private theorem box27686_7_gram678_run : box27686_7_gram676_right.bind (run row27686Orientation.signs 57 0x9863967263727691967163b996b8b39861a5a62186219840321061a5917492a384939783a2738273817321738073a6537653635284719741874184a0a94091409810321087a38493a983527381732173a073807363729871a34197314031327087a3914387a175a1a471a371537143717031) = box27686_7_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x9863967263727691967163b996b8b39861a5a62186219840321061a5917492a384939783a2738273817321738073a6537653635284719741874184a0a94091409810321087a38493a983527381732173a073807363729871a34197314031327087a3914387a175a1a471a371537143717031 box27686_7_gram678_run0_eq (box27686_7_gram678_run32_eq)

def box27686_7_gram678 : Tree 12 := .close 57 0x9863967263727691967163b996b8b39861a5a62186219840321061a5917492a384939783a2738273817321738073a6537653635284719741874184a0a94091409810321087a38493a983527381732173a073807363729871a34197314031327087a3914387a175a1a471a371537143717031
private theorem box27686_7_gram678_checked : box27686_7_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram676_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram678_run (by decide +kernel)

def box27686_7_gram676 : Tree 12 := .split 3 0x914040314371 1 7 (-76084880933175) box27686_7_gram677 box27686_7_gram678
private theorem box27686_7_gram676_checked : box27686_7_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram676_run box27686_7_gram676_left_eq box27686_7_gram676_right_eq box27686_7_gram677_checked box27686_7_gram678_checked

def box27686_7_gram672 : Tree 12 := .split 1 0x75a1 3 7 (24322323144044) box27686_7_gram673 box27686_7_gram676
theorem box27686_7_gram672_checked : box27686_7_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram672_run box27686_7_gram672_left_eq box27686_7_gram672_right_eq box27686_7_gram673_checked box27686_7_gram676_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
