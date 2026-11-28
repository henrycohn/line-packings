module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram96_right.bind (run row23068Orientation.signs 4 0x81b561b585b1b781))).map Grid.toRows)
private def box23068_13_gram110_run0 : Option (Grid 12) := box23068_13_gram110_run0Rows.map Grid.ofRows
private theorem box23068_13_gram110_run0_eq : (box23068_13_gram96_right.bind (run row23068Orientation.signs 4 0x81b561b585b1b781)) = box23068_13_gram110_run0 := by decide +kernel

private theorem box23068_13_gram110_run : box23068_13_gram96_right.bind (run row23068Orientation.signs 4 0x81b561b585b1b781) = box23068_13_gram110_run0 :=
  box23068_13_gram110_run0_eq

private def box23068_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram110_run0 0 0 0 5 (176737634545718) false).map Grid.toRows)
private def box23068_13_gram110_left : Option (Grid 12) := box23068_13_gram110_leftRows.map Grid.ofRows
private theorem box23068_13_gram110_left_eq : splitChild? row23068Orientation.signs box23068_13_gram110_run0 0 0 0 5 (176737634545718) false = box23068_13_gram110_left := by decide +kernel

private def box23068_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram110_run0 0 0 0 5 (176737634545718) true).map Grid.toRows)
private def box23068_13_gram110_right : Option (Grid 12) := box23068_13_gram110_rightRows.map Grid.ofRows
private theorem box23068_13_gram110_right_eq : splitChild? row23068Orientation.signs box23068_13_gram110_run0 0 0 0 5 (176737634545718) true = box23068_13_gram110_right := by decide +kernel

private def box23068_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram110_left.bind (run row23068Orientation.signs 32 0x7532713291b061b0b960b4609260916076402130321042977194709460527032547092607450213032107094875365b2b73275327032b2614061b2519231b321649091607450213032107532703254b14061b25191b061b0b960b46021303210705360527532b051325021505310))).map Grid.toRows)
private def box23068_13_gram111_run0 : Option (Grid 12) := box23068_13_gram111_run0Rows.map Grid.ofRows
private theorem box23068_13_gram111_run0_eq : (box23068_13_gram110_left.bind (run row23068Orientation.signs 32 0x7532713291b061b0b960b4609260916076402130321042977194709460527032547092607450213032107094875365b2b73275327032b2614061b2519231b321649091607450213032107532703254b14061b25191b061b0b960b46021303210705360527532b051325021505310)) = box23068_13_gram111_run0 := by decide +kernel

private def box23068_13_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram111_run0.bind (run row23068Orientation.signs 23 0x7532713291b061b0b960b46092609160764021303210429771947094605270325470926074502130321070948753))).map Grid.toRows)
private def box23068_13_gram111_run32 : Option (Grid 12) := box23068_13_gram111_run32Rows.map Grid.ofRows
private theorem box23068_13_gram111_run32_eq : (box23068_13_gram111_run0.bind (run row23068Orientation.signs 23 0x7532713291b061b0b960b46092609160764021303210429771947094605270325470926074502130321070948753)) = box23068_13_gram111_run32 := by decide +kernel

private theorem box23068_13_gram111_run : box23068_13_gram110_left.bind (run row23068Orientation.signs 55 0x7532713291b061b0b960b4609260916076402130321042977194709460527032547092607450213032107094875365b2b73275327032b2614061b2519231b321649091607450213032107532703254b14061b25191b061b0b960b46021303210705360527532b051325021505310) = box23068_13_gram111_run32 :=
  run_from_eq row23068Orientation.signs 32 23 0x7532713291b061b0b960b4609260916076402130321042977194709460527032547092607450213032107094875365b2b73275327032b2614061b2519231b321649091607450213032107532703254b14061b25191b061b0b960b46021303210705360527532b051325021505310 box23068_13_gram111_run0_eq (box23068_13_gram111_run32_eq)

private def box23068_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram111_run32 0 0 1 11 (104302679118578) false).map Grid.toRows)
private def box23068_13_gram111_left : Option (Grid 12) := box23068_13_gram111_leftRows.map Grid.ofRows
private theorem box23068_13_gram111_left_eq : splitChild? row23068Orientation.signs box23068_13_gram111_run32 0 0 1 11 (104302679118578) false = box23068_13_gram111_left := by decide +kernel

private def box23068_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram111_run32 0 0 1 11 (104302679118578) true).map Grid.toRows)
private def box23068_13_gram111_right : Option (Grid 12) := box23068_13_gram111_rightRows.map Grid.ofRows
private theorem box23068_13_gram111_right_eq : splitChild? row23068Orientation.signs box23068_13_gram111_run32 0 0 1 11 (104302679118578) true = box23068_13_gram111_right := by decide +kernel

private def box23068_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram111_left.bind (run row23068Orientation.signs 32 0xa37273427432a2b1ba81437142317321a3b843757194a1749174547342737532713274b154b1ba71b7514351b7417321432191b0b960b4604297a1b47194605265b174b154b1b471b751b7419231b32191b061b0b960b46092609160b74061b57194605265b174b142b1b781b751b251b051))).map Grid.toRows)
private def box23068_13_gram112_run0 : Option (Grid 12) := box23068_13_gram112_run0Rows.map Grid.ofRows
private theorem box23068_13_gram112_run0_eq : (box23068_13_gram111_left.bind (run row23068Orientation.signs 32 0xa37273427432a2b1ba81437142317321a3b843757194a1749174547342737532713274b154b1ba71b7514351b7417321432191b0b960b4604297a1b47194605265b174b154b1b471b751b7419231b32191b061b0b960b46092609160b74061b57194605265b174b142b1b781b751b251b051)) = box23068_13_gram112_run0 := by decide +kernel

private def box23068_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram112_run0.bind (run row23068Orientation.signs 25 0xa37273427432a2b1ba81437142317321a3b843757194a1749174547342737532713274b154b1ba71b7514351b74173214321))).map Grid.toRows)
private def box23068_13_gram112_run32 : Option (Grid 12) := box23068_13_gram112_run32Rows.map Grid.ofRows
private theorem box23068_13_gram112_run32_eq : (box23068_13_gram112_run0.bind (run row23068Orientation.signs 25 0xa37273427432a2b1ba81437142317321a3b843757194a1749174547342737532713274b154b1ba71b7514351b74173214321)) = box23068_13_gram112_run32 := by decide +kernel

private theorem box23068_13_gram112_run : box23068_13_gram111_left.bind (run row23068Orientation.signs 57 0xa37273427432a2b1ba81437142317321a3b843757194a1749174547342737532713274b154b1ba71b7514351b7417321432191b0b960b4604297a1b47194605265b174b154b1b471b751b7419231b32191b061b0b960b46092609160b74061b57194605265b174b142b1b781b751b251b051) = box23068_13_gram112_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0xa37273427432a2b1ba81437142317321a3b843757194a1749174547342737532713274b154b1ba71b7514351b7417321432191b0b960b4604297a1b47194605265b174b154b1b471b751b7419231b32191b061b0b960b46092609160b74061b57194605265b174b142b1b781b751b251b051 box23068_13_gram112_run0_eq (box23068_13_gram112_run32_eq)

def box23068_13_gram112 : Tree 12 := .close 57 0xa37273427432a2b1ba81437142317321a3b843757194a1749174547342737532713274b154b1ba71b7514351b7417321432191b0b960b4604297a1b47194605265b174b154b1b471b751b7419231b32191b061b0b960b46092609160b74061b57194605265b174b142b1b781b751b251b051
private theorem box23068_13_gram112_checked : box23068_13_gram112.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram112_run (by decide +kernel)

private def box23068_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram111_right.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b1b751b74174314231b42173214321b46042974375719492b374626052b73276b165b154b142b1b261b751b351b251b051b32191b061b0b210))).map Grid.toRows)
private def box23068_13_gram113_run0 : Option (Grid 12) := box23068_13_gram113_run0Rows.map Grid.ofRows
private theorem box23068_13_gram113_run0_eq : (box23068_13_gram111_right.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b1b751b74174314231b42173214321b46042974375719492b374626052b73276b165b154b142b1b261b751b351b251b051b32191b061b0b210)) = box23068_13_gram113_run0 := by decide +kernel

private def box23068_13_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram113_run0.bind (run row23068Orientation.signs 5 0x32747354547342737453))).map Grid.toRows)
private def box23068_13_gram113_run32 : Option (Grid 12) := box23068_13_gram113_run32Rows.map Grid.ofRows
private theorem box23068_13_gram113_run32_eq : (box23068_13_gram113_run0.bind (run row23068Orientation.signs 5 0x32747354547342737453)) = box23068_13_gram113_run32 := by decide +kernel

private theorem box23068_13_gram113_run : box23068_13_gram111_right.bind (run row23068Orientation.signs 37 0x327473545473427374534372753274b154b1b751b74174314231b42173214321b46042974375719492b374626052b73276b165b154b142b1b261b751b351b251b051b32191b061b0b210) = box23068_13_gram113_run32 :=
  run_from_eq row23068Orientation.signs 32 5 0x327473545473427374534372753274b154b1b751b74174314231b42173214321b46042974375719492b374626052b73276b165b154b142b1b261b751b351b251b051b32191b061b0b210 box23068_13_gram113_run0_eq (box23068_13_gram113_run32_eq)

def box23068_13_gram113 : Tree 12 := .close 37 0x327473545473427374534372753274b154b1b751b74174314231b42173214321b46042974375719492b374626052b73276b165b154b142b1b261b751b351b251b051b32191b061b0b210
private theorem box23068_13_gram113_checked : box23068_13_gram113.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram113_run (by decide +kernel)

def box23068_13_gram111 : Tree 12 := .split 55 0x7532713291b061b0b960b4609260916076402130321042977194709460527032547092607450213032107094875365b2b73275327032b2614061b2519231b321649091607450213032107532703254b14061b25191b061b0b960b46021303210705360527532b051325021505310 1 11 (104302679118578) box23068_13_gram112 box23068_13_gram113
private theorem box23068_13_gram111_checked : box23068_13_gram111.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram111_run box23068_13_gram111_left_eq box23068_13_gram111_right_eq box23068_13_gram112_checked box23068_13_gram113_checked

private def box23068_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram110_right.bind (run row23068Orientation.signs 8 0x753271327032b4602130321021505310))).map Grid.toRows)
private def box23068_13_gram114_run0 : Option (Grid 12) := box23068_13_gram114_run0Rows.map Grid.ofRows
private theorem box23068_13_gram114_run0_eq : (box23068_13_gram110_right.bind (run row23068Orientation.signs 8 0x753271327032b4602130321021505310)) = box23068_13_gram114_run0 := by decide +kernel

private theorem box23068_13_gram114_run : box23068_13_gram110_right.bind (run row23068Orientation.signs 8 0x753271327032b4602130321021505310) = box23068_13_gram114_run0 :=
  box23068_13_gram114_run0_eq

private def box23068_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram114_run0 0 0 1 11 (104302679118578) false).map Grid.toRows)
private def box23068_13_gram114_left : Option (Grid 12) := box23068_13_gram114_leftRows.map Grid.ofRows
private theorem box23068_13_gram114_left_eq : splitChild? row23068Orientation.signs box23068_13_gram114_run0 0 0 1 11 (104302679118578) false = box23068_13_gram114_left := by decide +kernel

private def box23068_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram114_run0 0 0 1 11 (104302679118578) true).map Grid.toRows)
private def box23068_13_gram114_right : Option (Grid 12) := box23068_13_gram114_rightRows.map Grid.ofRows
private theorem box23068_13_gram114_right_eq : splitChild? row23068Orientation.signs box23068_13_gram114_run0 0 0 1 11 (104302679118578) true = box23068_13_gram114_right := by decide +kernel

private def box23068_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram114_left.bind (run row23068Orientation.signs 20 0x709465b154b1406191b061b0b960b46074507094605265b154b1406161b0b460745061b554b1b051))).map Grid.toRows)
private def box23068_13_gram115_run0 : Option (Grid 12) := box23068_13_gram115_run0Rows.map Grid.ofRows
private theorem box23068_13_gram115_run0_eq : (box23068_13_gram114_left.bind (run row23068Orientation.signs 20 0x709465b154b1406191b061b0b960b46074507094605265b154b1406161b0b460745061b554b1b051)) = box23068_13_gram115_run0 := by decide +kernel

private theorem box23068_13_gram115_run : box23068_13_gram114_left.bind (run row23068Orientation.signs 20 0x709465b154b1406191b061b0b960b46074507094605265b154b1406161b0b460745061b554b1b051) = box23068_13_gram115_run0 :=
  box23068_13_gram115_run0_eq

private def box23068_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram115_run0 0 0 0 5 (182108026427360) false).map Grid.toRows)
private def box23068_13_gram115_left : Option (Grid 12) := box23068_13_gram115_leftRows.map Grid.ofRows
private theorem box23068_13_gram115_left_eq : splitChild? row23068Orientation.signs box23068_13_gram115_run0 0 0 0 5 (182108026427360) false = box23068_13_gram115_left := by decide +kernel

private def box23068_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram115_run0 0 0 0 5 (182108026427360) true).map Grid.toRows)
private def box23068_13_gram115_right : Option (Grid 12) := box23068_13_gram115_rightRows.map Grid.ofRows
private theorem box23068_13_gram115_right_eq : splitChild? row23068Orientation.signs box23068_13_gram115_run0 0 0 0 5 (182108026427360) true = box23068_13_gram115_right := by decide +kernel

private def box23068_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram115_left.bind (run row23068Orientation.signs 32 0xb18585a4a57354737532a5b185b184b1ba71b4714371b751b74173214321a3b842977194a1748153713274b154b1ba71b751b7417321b7a87194a18487537532713285b1ba7192b091b0b490b960b46074508430321071947094a1846052b732a532753271327032b3514351b251b0517450325021505310))).map Grid.toRows)
private def box23068_13_gram116_run0 : Option (Grid 12) := box23068_13_gram116_run0Rows.map Grid.ofRows
private theorem box23068_13_gram116_run0_eq : (box23068_13_gram115_left.bind (run row23068Orientation.signs 32 0xb18585a4a57354737532a5b185b184b1ba71b4714371b751b74173214321a3b842977194a1748153713274b154b1ba71b751b7417321b7a87194a18487537532713285b1ba7192b091b0b490b960b46074508430321071947094a1846052b732a532753271327032b3514351b251b0517450325021505310)) = box23068_13_gram116_run0 := by decide +kernel

private def box23068_13_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram116_run0.bind (run row23068Orientation.signs 28 0xb18585a4a57354737532a5b185b184b1ba71b4714371b751b74173214321a3b842977194a1748153713274b154b1ba71b751b7417321b7a8))).map Grid.toRows)
private def box23068_13_gram116_run32 : Option (Grid 12) := box23068_13_gram116_run32Rows.map Grid.ofRows
private theorem box23068_13_gram116_run32_eq : (box23068_13_gram116_run0.bind (run row23068Orientation.signs 28 0xb18585a4a57354737532a5b185b184b1ba71b4714371b751b74173214321a3b842977194a1748153713274b154b1ba71b751b7417321b7a8)) = box23068_13_gram116_run32 := by decide +kernel

private theorem box23068_13_gram116_run : box23068_13_gram115_left.bind (run row23068Orientation.signs 60 0xb18585a4a57354737532a5b185b184b1ba71b4714371b751b74173214321a3b842977194a1748153713274b154b1ba71b751b7417321b7a87194a18487537532713285b1ba7192b091b0b490b960b46074508430321071947094a1846052b732a532753271327032b3514351b251b0517450325021505310) = box23068_13_gram116_run32 :=
  run_from_eq row23068Orientation.signs 32 28 0xb18585a4a57354737532a5b185b184b1ba71b4714371b751b74173214321a3b842977194a1748153713274b154b1ba71b751b7417321b7a87194a18487537532713285b1ba7192b091b0b490b960b46074508430321071947094a1846052b732a532753271327032b3514351b251b0517450325021505310 box23068_13_gram116_run0_eq (box23068_13_gram116_run32_eq)

def box23068_13_gram116 : Tree 12 := .close 60 0xb18585a4a57354737532a5b185b184b1ba71b4714371b751b74173214321a3b842977194a1748153713274b154b1ba71b751b7417321b7a87194a18487537532713285b1ba7192b091b0b490b960b46074508430321071947094a1846052b732a532753271327032b3514351b251b0517450325021505310
private theorem box23068_13_gram116_checked : box23068_13_gram116.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram116_run (by decide +kernel)

private def box23068_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram115_right.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b46042977194547360527532713274b154b142b1b751b7419231432191b0b490b960b460321042977194b75365b26052b73275327132b3514351b251b05192317450325021505310))).map Grid.toRows)
private def box23068_13_gram117_run0 : Option (Grid 12) := box23068_13_gram117_run0Rows.map Grid.ofRows
private theorem box23068_13_gram117_run0_eq : (box23068_13_gram115_right.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b46042977194547360527532713274b154b142b1b751b7419231432191b0b490b960b460321042977194b75365b26052b73275327132b3514351b251b05192317450325021505310)) = box23068_13_gram117_run0 := by decide +kernel

private def box23068_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram117_run0.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b460429771945473))).map Grid.toRows)
private def box23068_13_gram117_run32 : Option (Grid 12) := box23068_13_gram117_run32Rows.map Grid.ofRows
private theorem box23068_13_gram117_run32_eq : (box23068_13_gram117_run0.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b460429771945473)) = box23068_13_gram117_run32 := by decide +kernel

private def box23068_13_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram117_run32.bind (run row23068Orientation.signs 6 0x327473545473427374534372))).map Grid.toRows)
private def box23068_13_gram117_run64 : Option (Grid 12) := box23068_13_gram117_run64Rows.map Grid.ofRows
private theorem box23068_13_gram117_run64_eq : (box23068_13_gram117_run32.bind (run row23068Orientation.signs 6 0x327473545473427374534372)) = box23068_13_gram117_run64 := by decide +kernel

private theorem box23068_13_gram117_run : box23068_13_gram115_right.bind (run row23068Orientation.signs 70 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b46042977194547360527532713274b154b142b1b751b7419231432191b0b490b960b460321042977194b75365b26052b73275327132b3514351b251b05192317450325021505310) = box23068_13_gram117_run64 :=
  run_from_eq row23068Orientation.signs 32 38 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b46042977194547360527532713274b154b142b1b751b7419231432191b0b490b960b460321042977194b75365b26052b73275327132b3514351b251b05192317450325021505310 box23068_13_gram117_run0_eq (run_from_eq row23068Orientation.signs 32 6 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b460429771945473 box23068_13_gram117_run32_eq (box23068_13_gram117_run64_eq))

def box23068_13_gram117 : Tree 12 := .close 70 0x327473545473427374534372753274b154b15471b751b741423173214321b46043757194547342737532713274b154b1b75143514051b741b42154217321432191b0b960b46042977194547360527532713274b154b142b1b751b7419231432191b0b490b960b460321042977194b75365b26052b73275327132b3514351b251b05192317450325021505310
private theorem box23068_13_gram117_checked : box23068_13_gram117.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram117_run (by decide +kernel)

def box23068_13_gram115 : Tree 12 := .split 20 0x709465b154b1406191b061b0b960b46074507094605265b154b1406161b0b460745061b554b1b051 0 5 (182108026427360) box23068_13_gram116 box23068_13_gram117
private theorem box23068_13_gram115_checked : box23068_13_gram115.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram114_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram115_run box23068_13_gram115_left_eq box23068_13_gram115_right_eq box23068_13_gram116_checked box23068_13_gram117_checked

private def box23068_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram114_right.bind (run row23068Orientation.signs 32 0x42977194a18474b1b751719474b18461b751b7407194709474b154b14061b75161b0b46092607194605265b174b1b7814061b75192b091b061b0b960b46071948753605285b165b1b7814381b26191b061b0b960745081b561b5b73254b14061b351b251b05161b0))).map Grid.toRows)
private def box23068_13_gram118_run0 : Option (Grid 12) := box23068_13_gram118_run0Rows.map Grid.ofRows
private theorem box23068_13_gram118_run0_eq : (box23068_13_gram114_right.bind (run row23068Orientation.signs 32 0x42977194a18474b1b751719474b18461b751b7407194709474b154b14061b75161b0b46092607194605265b174b1b7814061b75192b091b061b0b960b46071948753605285b165b1b7814381b26191b061b0b960745081b561b5b73254b14061b351b251b05161b0)) = box23068_13_gram118_run0 := by decide +kernel

private def box23068_13_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram118_run0.bind (run row23068Orientation.signs 20 0x42977194a18474b1b751719474b18461b751b7407194709474b154b14061b75161b0b46092607194))).map Grid.toRows)
private def box23068_13_gram118_run32 : Option (Grid 12) := box23068_13_gram118_run32Rows.map Grid.ofRows
private theorem box23068_13_gram118_run32_eq : (box23068_13_gram118_run0.bind (run row23068Orientation.signs 20 0x42977194a18474b1b751719474b18461b751b7407194709474b154b14061b75161b0b46092607194)) = box23068_13_gram118_run32 := by decide +kernel

private theorem box23068_13_gram118_run : box23068_13_gram114_right.bind (run row23068Orientation.signs 52 0x42977194a18474b1b751719474b18461b751b7407194709474b154b14061b75161b0b46092607194605265b174b1b7814061b75192b091b061b0b960b46071948753605285b165b1b7814381b26191b061b0b960745081b561b5b73254b14061b351b251b05161b0) = box23068_13_gram118_run32 :=
  run_from_eq row23068Orientation.signs 32 20 0x42977194a18474b1b751719474b18461b751b7407194709474b154b14061b75161b0b46092607194605265b174b1b7814061b75192b091b061b0b960b46071948753605285b165b1b7814381b26191b061b0b960745081b561b5b73254b14061b351b251b05161b0 box23068_13_gram118_run0_eq (box23068_13_gram118_run32_eq)

private def box23068_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram118_run32 0 0 0 5 (182108026427360) false).map Grid.toRows)
private def box23068_13_gram118_left : Option (Grid 12) := box23068_13_gram118_leftRows.map Grid.ofRows
private theorem box23068_13_gram118_left_eq : splitChild? row23068Orientation.signs box23068_13_gram118_run32 0 0 0 5 (182108026427360) false = box23068_13_gram118_left := by decide +kernel

private def box23068_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram118_run32 0 0 0 5 (182108026427360) true).map Grid.toRows)
private def box23068_13_gram118_right : Option (Grid 12) := box23068_13_gram118_rightRows.map Grid.ofRows
private theorem box23068_13_gram118_right_eq : splitChild? row23068Orientation.signs box23068_13_gram118_run32 0 0 0 5 (182108026427360) true = box23068_13_gram118_right := by decide +kernel

private def box23068_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram118_left.bind (run row23068Orientation.signs 4 0xb185815385315310))).map Grid.toRows)
private def box23068_13_gram119_run0 : Option (Grid 12) := box23068_13_gram119_run0Rows.map Grid.ofRows
private theorem box23068_13_gram119_run0_eq : (box23068_13_gram118_left.bind (run row23068Orientation.signs 4 0xb185815385315310)) = box23068_13_gram119_run0 := by decide +kernel

private theorem box23068_13_gram119_run : box23068_13_gram118_left.bind (run row23068Orientation.signs 4 0xb185815385315310) = box23068_13_gram119_run0 :=
  box23068_13_gram119_run0_eq

def box23068_13_gram119 : Tree 12 := .close 4 0xb185815385315310
private theorem box23068_13_gram119_checked : box23068_13_gram119.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram119_run (by decide +kernel)

private def box23068_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram118_right.bind (run row23068Orientation.signs 21 0x732171a881b5a174875374538153437274627532713242b14351b2518531732143213250215076405310))).map Grid.toRows)
private def box23068_13_gram120_run0 : Option (Grid 12) := box23068_13_gram120_run0Rows.map Grid.ofRows
private theorem box23068_13_gram120_run0_eq : (box23068_13_gram118_right.bind (run row23068Orientation.signs 21 0x732171a881b5a174875374538153437274627532713242b14351b2518531732143213250215076405310)) = box23068_13_gram120_run0 := by decide +kernel

private theorem box23068_13_gram120_run : box23068_13_gram118_right.bind (run row23068Orientation.signs 21 0x732171a881b5a174875374538153437274627532713242b14351b2518531732143213250215076405310) = box23068_13_gram120_run0 :=
  box23068_13_gram120_run0_eq

def box23068_13_gram120 : Tree 12 := .close 21 0x732171a881b5a174875374538153437274627532713242b14351b2518531732143213250215076405310
private theorem box23068_13_gram120_checked : box23068_13_gram120.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram120_run (by decide +kernel)

def box23068_13_gram118 : Tree 12 := .split 52 0x42977194a18474b1b751719474b18461b751b7407194709474b154b14061b75161b0b46092607194605265b174b1b7814061b75192b091b061b0b960b46071948753605285b165b1b7814381b26191b061b0b960745081b561b5b73254b14061b351b251b05161b0 0 5 (182108026427360) box23068_13_gram119 box23068_13_gram120
private theorem box23068_13_gram118_checked : box23068_13_gram118.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram114_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram118_run box23068_13_gram118_left_eq box23068_13_gram118_right_eq box23068_13_gram119_checked box23068_13_gram120_checked

def box23068_13_gram114 : Tree 12 := .split 8 0x753271327032b4602130321021505310 1 11 (104302679118578) box23068_13_gram115 box23068_13_gram118
private theorem box23068_13_gram114_checked : box23068_13_gram114.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram114_run box23068_13_gram114_left_eq box23068_13_gram114_right_eq box23068_13_gram115_checked box23068_13_gram118_checked

def box23068_13_gram110 : Tree 12 := .split 4 0x81b561b585b1b781 0 5 (176737634545718) box23068_13_gram111 box23068_13_gram114
theorem box23068_13_gram110_checked : box23068_13_gram110.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram110_run box23068_13_gram110_left_eq box23068_13_gram110_right_eq box23068_13_gram111_checked box23068_13_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
