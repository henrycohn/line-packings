module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram31_left.bind (run row36647Orientation.signs 5 0x86a4a465a452a2654265))).map Grid.toRows)
private def box36647_15_gram32_run0 : Option (Grid 11) := box36647_15_gram32_run0Rows.map Grid.ofRows
private theorem box36647_15_gram32_run0_eq : (box36647_15_gram31_left.bind (run row36647Orientation.signs 5 0x86a4a465a452a2654265)) = box36647_15_gram32_run0 := by decide +kernel

private theorem box36647_15_gram32_run : box36647_15_gram31_left.bind (run row36647Orientation.signs 5 0x86a4a465a452a2654265) = box36647_15_gram32_run0 :=
  box36647_15_gram32_run0_eq

private def box36647_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram32_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram32_left : Option (Grid 11) := box36647_15_gram32_leftRows.map Grid.ofRows
private theorem box36647_15_gram32_left_eq : splitChild? row36647Orientation.signs box36647_15_gram32_run0 0 0 4 5 (16915968338578) false = box36647_15_gram32_left := by decide +kernel

private def box36647_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram32_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram32_right : Option (Grid 11) := box36647_15_gram32_rightRows.map Grid.ofRows
private theorem box36647_15_gram32_right_eq : splitChild? row36647Orientation.signs box36647_15_gram32_run0 0 0 4 5 (16915968338578) true = box36647_15_gram32_right := by decide +kernel

private def box36647_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram32_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686547154954185a67495865491542154954185a6426595648564))).map Grid.toRows)
private def box36647_15_gram33_run0 : Option (Grid 11) := box36647_15_gram33_run0Rows.map Grid.ofRows
private theorem box36647_15_gram33_run0_eq : (box36647_15_gram32_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686547154954185a67495865491542154954185a6426595648564)) = box36647_15_gram33_run0 := by decide +kernel

private def box36647_15_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram33_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686547154954185a67495))).map Grid.toRows)
private def box36647_15_gram33_run8 : Option (Grid 11) := box36647_15_gram33_run8Rows.map Grid.ofRows
private theorem box36647_15_gram33_run8_eq : (box36647_15_gram33_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686547154954185a67495)) = box36647_15_gram33_run8 := by decide +kernel

private def box36647_15_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram33_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram33_run16 : Option (Grid 11) := box36647_15_gram33_run16Rows.map Grid.ofRows
private theorem box36647_15_gram33_run16_eq : (box36647_15_gram33_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_15_gram33_run16 := by decide +kernel

private theorem box36647_15_gram33_run : box36647_15_gram32_left.bind (run row36647Orientation.signs 22 0x85a6865485a6865485a6865485a6865485a686547154954185a67495865491542154954185a6426595648564) = box36647_15_gram33_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a686547154954185a67495865491542154954185a6426595648564 box36647_15_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a686547154954185a67495 box36647_15_gram33_run8_eq (box36647_15_gram33_run16_eq))

private def box36647_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram33_run16 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram33_left : Option (Grid 11) := box36647_15_gram33_leftRows.map Grid.ofRows
private theorem box36647_15_gram33_left_eq : splitChild? row36647Orientation.signs box36647_15_gram33_run16 0 0 4 6 (-188816934543098) false = box36647_15_gram33_left := by decide +kernel

private def box36647_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram33_run16 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram33_right : Option (Grid 11) := box36647_15_gram33_rightRows.map Grid.ofRows
private theorem box36647_15_gram33_right_eq : splitChild? row36647Orientation.signs box36647_15_gram33_run16 0 0 4 6 (-188816934543098) true = box36647_15_gram33_right := by decide +kernel

private def box36647_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram33_left.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a674957195a465426521658694619495646154))).map Grid.toRows)
private def box36647_15_gram34_run0 : Option (Grid 11) := box36647_15_gram34_run0Rows.map Grid.ofRows
private theorem box36647_15_gram34_run0_eq : (box36647_15_gram33_left.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a674957195a465426521658694619495646154)) = box36647_15_gram34_run0 := by decide +kernel

private def box36647_15_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram34_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a67495))).map Grid.toRows)
private def box36647_15_gram34_run8 : Option (Grid 11) := box36647_15_gram34_run8Rows.map Grid.ofRows
private theorem box36647_15_gram34_run8_eq : (box36647_15_gram34_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a67495)) = box36647_15_gram34_run8 := by decide +kernel

private def box36647_15_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram34_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a98498648564))).map Grid.toRows)
private def box36647_15_gram34_run16 : Option (Grid 11) := box36647_15_gram34_run16Rows.map Grid.ofRows
private theorem box36647_15_gram34_run16_eq : (box36647_15_gram34_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a98498648564)) = box36647_15_gram34_run16 := by decide +kernel

private def box36647_15_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram34_run16.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a486928698648754865472547083827387927492809290413270))).map Grid.toRows)
private def box36647_15_gram34_run24 : Option (Grid 11) := box36647_15_gram34_run24Rows.map Grid.ofRows
private theorem box36647_15_gram34_run24_eq : (box36647_15_gram34_run16.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a486928698648754865472547083827387927492809290413270)) = box36647_15_gram34_run24 := by decide +kernel

private def box36647_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram34_run24.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a4869286986487548654))).map Grid.toRows)
private def box36647_15_gram34_run32 : Option (Grid 11) := box36647_15_gram34_run32Rows.map Grid.ofRows
private theorem box36647_15_gram34_run32_eq : (box36647_15_gram34_run24.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a4869286986487548654)) = box36647_15_gram34_run32 := by decide +kernel

private def box36647_15_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram34_run32.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a69286865472547083827380738792749293728072))).map Grid.toRows)
private def box36647_15_gram34_run40 : Option (Grid 11) := box36647_15_gram34_run40Rows.map Grid.ofRows
private theorem box36647_15_gram34_run40_eq : (box36647_15_gram34_run32.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a69286865472547083827380738792749293728072)) = box36647_15_gram34_run40 := by decide +kernel

private def box36647_15_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram34_run40.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a692868654))).map Grid.toRows)
private def box36647_15_gram34_run48 : Option (Grid 11) := box36647_15_gram34_run48Rows.map Grid.ofRows
private theorem box36647_15_gram34_run48_eq : (box36647_15_gram34_run40.bind (run row36647Orientation.signs 8 0x80738792809270929072905182303298509782a692868654)) = box36647_15_gram34_run48 := by decide +kernel

private def box36647_15_gram34_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram34_run48.bind (run row36647Orientation.signs 4 0x8073879280927092))).map Grid.toRows)
private def box36647_15_gram34_run56 : Option (Grid 11) := box36647_15_gram34_run56Rows.map Grid.ofRows
private theorem box36647_15_gram34_run56_eq : (box36647_15_gram34_run48.bind (run row36647Orientation.signs 4 0x8073879280927092)) = box36647_15_gram34_run56 := by decide +kernel

private theorem box36647_15_gram34_run : box36647_15_gram33_left.bind (run row36647Orientation.signs 60 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a674957195a465426521658694619495646154) = box36647_15_gram34_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a674957195a465426521658694619495646154 box36647_15_gram34_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a67495 box36647_15_gram34_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a98498648564 box36647_15_gram34_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a486928698648754865472547083827387927492809290413270 box36647_15_gram34_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a4869286986487548654 box36647_15_gram34_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x80738792809270929072905182303298509782a69286865472547083827380738792749293728072 box36647_15_gram34_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x80738792809270929072905182303298509782a692868654 box36647_15_gram34_run48_eq (box36647_15_gram34_run56_eq)))))))

def box36647_15_gram34 : Tree 11 := .close 60 0x80738792809270929072905182303298509782a6928686547254708382738073879274929372807285a682a642a6a48692869864875486547254708382738792749280929041327085a692a682a6a9868265a9849864856486547254915440517041502185a674957195a465426521658694619495646154
private theorem box36647_15_gram34_checked : box36647_15_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram34_run (by decide +kernel)

private def box36647_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram33_right.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a67495719542652165619495648564916486546154))).map Grid.toRows)
private def box36647_15_gram35_run0 : Option (Grid 11) := box36647_15_gram35_run0Rows.map Grid.ofRows
private theorem box36647_15_gram35_run0_eq : (box36647_15_gram33_right.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a67495719542652165619495648564916486546154)) = box36647_15_gram35_run0 := by decide +kernel

private def box36647_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run0.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a674957195))).map Grid.toRows)
private def box36647_15_gram35_run8 : Option (Grid 11) := box36647_15_gram35_run8Rows.map Grid.ofRows
private theorem box36647_15_gram35_run8_eq : (box36647_15_gram35_run0.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a674957195)) = box36647_15_gram35_run8 := by decide +kernel

private def box36647_15_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run8.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a5749598648654925472549154))).map Grid.toRows)
private def box36647_15_gram35_run16 : Option (Grid 11) := box36647_15_gram35_run16Rows.map Grid.ofRows
private theorem box36647_15_gram35_run16_eq : (box36647_15_gram35_run8.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a5749598648654925472549154)) = box36647_15_gram35_run16 := by decide +kernel

private def box36647_15_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run16.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a6))).map Grid.toRows)
private def box36647_15_gram35_run24 : Option (Grid 11) := box36647_15_gram35_run24Rows.map Grid.ofRows
private theorem box36647_15_gram35_run24_eq : (box36647_15_gram35_run16.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a6)) = box36647_15_gram35_run24 := by decide +kernel

private def box36647_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run24.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273))).map Grid.toRows)
private def box36647_15_gram35_run32 : Option (Grid 11) := box36647_15_gram35_run32Rows.map Grid.ofRows
private theorem box36647_15_gram35_run32_eq : (box36647_15_gram35_run24.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273)) = box36647_15_gram35_run32 := by decide +kernel

private def box36647_15_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run32.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041))).map Grid.toRows)
private def box36647_15_gram35_run40 : Option (Grid 11) := box36647_15_gram35_run40Rows.map Grid.ofRows
private theorem box36647_15_gram35_run40_eq : (box36647_15_gram35_run32.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041)) = box36647_15_gram35_run40 := by decide +kernel

private def box36647_15_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run40.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a69286))).map Grid.toRows)
private def box36647_15_gram35_run48 : Option (Grid 11) := box36647_15_gram35_run48Rows.map Grid.ofRows
private theorem box36647_15_gram35_run48_eq : (box36647_15_gram35_run40.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a69286)) = box36647_15_gram35_run48 := by decide +kernel

private def box36647_15_gram35_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run48.bind (run row36647Orientation.signs 8 0x8073809270929072906287426051927050979286865472547083827380737492))).map Grid.toRows)
private def box36647_15_gram35_run56 : Option (Grid 11) := box36647_15_gram35_run56Rows.map Grid.ofRows
private theorem box36647_15_gram35_run56_eq : (box36647_15_gram35_run48.bind (run row36647Orientation.signs 8 0x8073809270929072906287426051927050979286865472547083827380737492)) = box36647_15_gram35_run56 := by decide +kernel

private def box36647_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram35_run56.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270))).map Grid.toRows)
private def box36647_15_gram35_run64 : Option (Grid 11) := box36647_15_gram35_run64Rows.map Grid.ofRows
private theorem box36647_15_gram35_run64_eq : (box36647_15_gram35_run56.bind (run row36647Orientation.signs 8 0x80738092709290729062874260519270)) = box36647_15_gram35_run64 := by decide +kernel

private theorem box36647_15_gram35_run : box36647_15_gram33_right.bind (run row36647Orientation.signs 72 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a67495719542652165619495648564916486546154) = box36647_15_gram35_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a67495719542652165619495648564916486546154 box36647_15_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a674957195 box36647_15_gram35_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a5749598648654925472549154 box36647_15_gram35_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a6 box36647_15_gram35_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273 box36647_15_gram35_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041 box36647_15_gram35_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a69286 box36647_15_gram35_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x8073809270929072906287426051927050979286865472547083827380737492 box36647_15_gram35_run56_eq (box36647_15_gram35_run64_eq))))))))

def box36647_15_gram35 : Tree 11 := .close 72 0x80738092709290729062874260519270509792868654725470838273807374928072874290513270509785a682a6928686547254708382738073807287429041327085a682a674958654725470838273809287424051954190415021327085a682a682a57495986486549254725491542154405195417041502185a67495719542652165619495648564916486546154
private theorem box36647_15_gram35_checked : box36647_15_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram35_run (by decide +kernel)

def box36647_15_gram33 : Tree 11 := .split 22 0x85a6865485a6865485a6865485a6865485a686547154954185a67495865491542154954185a6426595648564 4 6 (-188816934543098) box36647_15_gram34 box36647_15_gram35
private theorem box36647_15_gram33_checked : box36647_15_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram33_run box36647_15_gram33_left_eq box36647_15_gram33_right_eq box36647_15_gram34_checked box36647_15_gram35_checked

private theorem box36647_15_gram36_run : box36647_15_gram32_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram32_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram32_right

private def box36647_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram32_right 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram36_left : Option (Grid 11) := box36647_15_gram36_leftRows.map Grid.ofRows
private theorem box36647_15_gram36_left_eq : splitChild? row36647Orientation.signs box36647_15_gram32_right 0 0 4 6 (-188816934543098) false = box36647_15_gram36_left := by decide +kernel

private def box36647_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram32_right 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram36_right : Option (Grid 11) := box36647_15_gram36_rightRows.map Grid.ofRows
private theorem box36647_15_gram36_right_eq : splitChild? row36647Orientation.signs box36647_15_gram32_right 0 0 4 6 (-188816934543098) true = box36647_15_gram36_right := by decide +kernel

private def box36647_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram36_left.bind (run row36647Orientation.signs 8 0x85a68654925485a682a674954265869461949564))).map Grid.toRows)
private def box36647_15_gram37_run0 : Option (Grid 11) := box36647_15_gram37_run0Rows.map Grid.ofRows
private theorem box36647_15_gram37_run0_eq : (box36647_15_gram36_left.bind (run row36647Orientation.signs 8 0x85a68654925485a682a674954265869461949564)) = box36647_15_gram37_run0 := by decide +kernel

private def box36647_15_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram37_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_15_gram37_run8 : Option (Grid 11) := box36647_15_gram37_run8Rows.map Grid.ofRows
private theorem box36647_15_gram37_run8_eq : (box36647_15_gram37_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_15_gram37_run8 := by decide +kernel

private theorem box36647_15_gram37_run : box36647_15_gram36_left.bind (run row36647Orientation.signs 10 0x85a68654925485a682a674954265869461949564) = box36647_15_gram37_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a68654925485a682a674954265869461949564 box36647_15_gram37_run0_eq (box36647_15_gram37_run8_eq)

private def box36647_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram37_run8 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram37_left : Option (Grid 11) := box36647_15_gram37_leftRows.map Grid.ofRows
private theorem box36647_15_gram37_left_eq : splitChild? row36647Orientation.signs box36647_15_gram37_run8 0 0 5 6 (66030530111298) false = box36647_15_gram37_left := by decide +kernel

private def box36647_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram37_run8 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram37_right : Option (Grid 11) := box36647_15_gram37_rightRows.map Grid.ofRows
private theorem box36647_15_gram37_right_eq : splitChild? row36647Orientation.signs box36647_15_gram37_run8 0 0 5 6 (66030530111298) true = box36647_15_gram37_right := by decide +kernel

private def box36647_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram37_left.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a2658265426521659864956485648654725461547492))).map Grid.toRows)
private def box36647_15_gram38_run0 : Option (Grid 11) := box36647_15_gram38_run0Rows.map Grid.ofRows
private theorem box36647_15_gram38_run0_eq : (box36647_15_gram37_left.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a2658265426521659864956485648654725461547492)) = box36647_15_gram38_run0 := by decide +kernel

private def box36647_15_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram38_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a26582654265))).map Grid.toRows)
private def box36647_15_gram38_run8 : Option (Grid 11) := box36647_15_gram38_run8Rows.map Grid.ofRows
private theorem box36647_15_gram38_run8_eq : (box36647_15_gram38_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a26582654265)) = box36647_15_gram38_run8 := by decide +kernel

private def box36647_15_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram38_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6a9868265a98498648654725491547492))).map Grid.toRows)
private def box36647_15_gram38_run16 : Option (Grid 11) := box36647_15_gram38_run16Rows.map Grid.ofRows
private theorem box36647_15_gram38_run16_eq : (box36647_15_gram38_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6a9868265a98498648654725491547492)) = box36647_15_gram38_run16 := by decide +kernel

private def box36647_15_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram38_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6))).map Grid.toRows)
private def box36647_15_gram38_run24 : Option (Grid 11) := box36647_15_gram38_run24Rows.map Grid.ofRows
private theorem box36647_15_gram38_run24_eq : (box36647_15_gram38_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073879274928092904192a682a6)) = box36647_15_gram38_run24 := by decide +kernel

private def box36647_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram38_run24.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_15_gram38_run32 : Option (Grid 11) := box36647_15_gram38_run32Rows.map Grid.ofRows
private theorem box36647_15_gram38_run32_eq : (box36647_15_gram38_run24.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_15_gram38_run32 := by decide +kernel

private theorem box36647_15_gram38_run : box36647_15_gram37_left.bind (run row36647Orientation.signs 35 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a2658265426521659864956485648654725461547492) = box36647_15_gram38_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a2658265426521659864956485648654725461547492 box36647_15_gram38_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a26582654265 box36647_15_gram38_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x72107254715470838073879274928092904192a682a6a9868265a98498648654725491547492 box36647_15_gram38_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x72107254715470838073879274928092904192a682a6 box36647_15_gram38_run24_eq (box36647_15_gram38_run32_eq))))

def box36647_15_gram38 : Tree 11 := .close 35 0x72107254715470838073879274928092904192a682a6a9868265a984986486547254915474924051502185a69286a465a2658265426521659864956485648654725461547492
private theorem box36647_15_gram38_checked : box36647_15_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram38_run (by decide +kernel)

private def box36647_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram37_right.bind (run row36647Orientation.signs 8 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a984986486547254749285a6a465a265426521658654))).map Grid.toRows)
private def box36647_15_gram39_run0 : Option (Grid 11) := box36647_15_gram39_run0Rows.map Grid.ofRows
private theorem box36647_15_gram39_run0_eq : (box36647_15_gram37_right.bind (run row36647Orientation.signs 8 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a984986486547254749285a6a465a265426521658654)) = box36647_15_gram39_run0 := by decide +kernel

private def box36647_15_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram39_run0.bind (run row36647Orientation.signs 8 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a98498648654))).map Grid.toRows)
private def box36647_15_gram39_run8 : Option (Grid 11) := box36647_15_gram39_run8Rows.map Grid.ofRows
private theorem box36647_15_gram39_run8_eq : (box36647_15_gram39_run0.bind (run row36647Orientation.signs 8 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a98498648654)) = box36647_15_gram39_run8 := by decide +kernel

private def box36647_15_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram39_run8.bind (run row36647Orientation.signs 8 0x7432435174313120438553743274725471547492438243a8))).map Grid.toRows)
private def box36647_15_gram39_run16 : Option (Grid 11) := box36647_15_gram39_run16Rows.map Grid.ofRows
private theorem box36647_15_gram39_run16_eq : (box36647_15_gram39_run8.bind (run row36647Orientation.signs 8 0x7432435174313120438553743274725471547492438243a8)) = box36647_15_gram39_run16 := by decide +kernel

private def box36647_15_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram39_run16.bind (run row36647Orientation.signs 4 0x7432435174313120))).map Grid.toRows)
private def box36647_15_gram39_run24 : Option (Grid 11) := box36647_15_gram39_run24Rows.map Grid.ofRows
private theorem box36647_15_gram39_run24_eq : (box36647_15_gram39_run16.bind (run row36647Orientation.signs 4 0x7432435174313120)) = box36647_15_gram39_run24 := by decide +kernel

private theorem box36647_15_gram39_run : box36647_15_gram37_right.bind (run row36647Orientation.signs 28 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a984986486547254749285a6a465a265426521658654) = box36647_15_gram39_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a984986486547254749285a6a465a265426521658654 box36647_15_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a98498648654 box36647_15_gram39_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x7432435174313120438553743274725471547492438243a8 box36647_15_gram39_run16_eq (box36647_15_gram39_run24_eq)))

def box36647_15_gram39 : Tree 11 := .close 28 0x7432435174313120438553743274725471547492438243a8a49885a692a682a6a986a984986486547254749285a6a465a265426521658654
private theorem box36647_15_gram39_checked : box36647_15_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram39_run (by decide +kernel)

def box36647_15_gram37 : Tree 11 := .split 10 0x85a68654925485a682a674954265869461949564 5 6 (66030530111298) box36647_15_gram38 box36647_15_gram39
private theorem box36647_15_gram37_checked : box36647_15_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram37_run box36647_15_gram37_left_eq box36647_15_gram37_right_eq box36647_15_gram38_checked box36647_15_gram39_checked

private def box36647_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram36_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474929254915485a686a57495426595648564))).map Grid.toRows)
private def box36647_15_gram40_run0 : Option (Grid 11) := box36647_15_gram40_run0Rows.map Grid.ofRows
private theorem box36647_15_gram40_run0_eq : (box36647_15_gram36_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474929254915485a686a57495426595648564)) = box36647_15_gram40_run0 := by decide +kernel

private def box36647_15_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram40_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492))).map Grid.toRows)
private def box36647_15_gram40_run8 : Option (Grid 11) := box36647_15_gram40_run8Rows.map Grid.ofRows
private theorem box36647_15_gram40_run8_eq : (box36647_15_gram40_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492)) = box36647_15_gram40_run8 := by decide +kernel

private theorem box36647_15_gram40_run : box36647_15_gram36_right.bind (run row36647Orientation.signs 14 0x7254749272547492725474929254915485a686a57495426595648564) = box36647_15_gram40_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x7254749272547492725474929254915485a686a57495426595648564 box36647_15_gram40_run0_eq (box36647_15_gram40_run8_eq)

private def box36647_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram40_run8 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram40_left : Option (Grid 11) := box36647_15_gram40_leftRows.map Grid.ofRows
private theorem box36647_15_gram40_left_eq : splitChild? row36647Orientation.signs box36647_15_gram40_run8 0 0 5 6 (66030530111298) false = box36647_15_gram40_left := by decide +kernel

private def box36647_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram40_run8 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram40_right : Option (Grid 11) := box36647_15_gram40_rightRows.map Grid.ofRows
private theorem box36647_15_gram40_right_eq : splitChild? row36647Orientation.signs box36647_15_gram40_run8 0 0 5 6 (66030530111298) true = box36647_15_gram40_right := by decide +kernel

private def box36647_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram40_left.bind (run row36647Orientation.signs 8 0x721070838073807287427254715470838273749280928742904182a69864865492547254915474924051502185a686a5826542652165956485646154))).map Grid.toRows)
private def box36647_15_gram41_run0 : Option (Grid 11) := box36647_15_gram41_run0Rows.map Grid.ofRows
private theorem box36647_15_gram41_run0_eq : (box36647_15_gram40_left.bind (run row36647Orientation.signs 8 0x721070838073807287427254715470838273749280928742904182a69864865492547254915474924051502185a686a5826542652165956485646154)) = box36647_15_gram41_run0 := by decide +kernel

private def box36647_15_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram41_run0.bind (run row36647Orientation.signs 8 0x721070838073807287427254715470838273749280928742904182a698648654925472549154749240515021))).map Grid.toRows)
private def box36647_15_gram41_run8 : Option (Grid 11) := box36647_15_gram41_run8Rows.map Grid.ofRows
private theorem box36647_15_gram41_run8_eq : (box36647_15_gram41_run0.bind (run row36647Orientation.signs 8 0x721070838073807287427254715470838273749280928742904182a698648654925472549154749240515021)) = box36647_15_gram41_run8 := by decide +kernel

private def box36647_15_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram41_run8.bind (run row36647Orientation.signs 8 0x721070838073807287427254715470838273749280928742904182a6))).map Grid.toRows)
private def box36647_15_gram41_run16 : Option (Grid 11) := box36647_15_gram41_run16Rows.map Grid.ofRows
private theorem box36647_15_gram41_run16_eq : (box36647_15_gram41_run8.bind (run row36647Orientation.signs 8 0x721070838073807287427254715470838273749280928742904182a6)) = box36647_15_gram41_run16 := by decide +kernel

private def box36647_15_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram41_run16.bind (run row36647Orientation.signs 6 0x721070838073807287427254))).map Grid.toRows)
private def box36647_15_gram41_run24 : Option (Grid 11) := box36647_15_gram41_run24Rows.map Grid.ofRows
private theorem box36647_15_gram41_run24_eq : (box36647_15_gram41_run16.bind (run row36647Orientation.signs 6 0x721070838073807287427254)) = box36647_15_gram41_run24 := by decide +kernel

private theorem box36647_15_gram41_run : box36647_15_gram40_left.bind (run row36647Orientation.signs 30 0x721070838073807287427254715470838273749280928742904182a69864865492547254915474924051502185a686a5826542652165956485646154) = box36647_15_gram41_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x721070838073807287427254715470838273749280928742904182a69864865492547254915474924051502185a686a5826542652165956485646154 box36647_15_gram41_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x721070838073807287427254715470838273749280928742904182a698648654925472549154749240515021 box36647_15_gram41_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x721070838073807287427254715470838273749280928742904182a6 box36647_15_gram41_run16_eq (box36647_15_gram41_run24_eq)))

def box36647_15_gram41 : Tree 11 := .close 30 0x721070838073807287427254715470838273749280928742904182a69864865492547254915474924051502185a686a5826542652165956485646154
private theorem box36647_15_gram41_checked : box36647_15_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram41_run (by decide +kernel)

private def box36647_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram40_right.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a682659864865492547254749270424051502185a686a5a26542652165725461547492))).map Grid.toRows)
private def box36647_15_gram42_run0 : Option (Grid 11) := box36647_15_gram42_run0Rows.map Grid.ofRows
private theorem box36647_15_gram42_run0_eq : (box36647_15_gram40_right.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a682659864865492547254749270424051502185a686a5a26542652165725461547492)) = box36647_15_gram42_run0 := by decide +kernel

private def box36647_15_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram42_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a6826598648654925472547492704240515021))).map Grid.toRows)
private def box36647_15_gram42_run8 : Option (Grid 11) := box36647_15_gram42_run8Rows.map Grid.ofRows
private theorem box36647_15_gram42_run8_eq : (box36647_15_gram42_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a6826598648654925472547492704240515021)) = box36647_15_gram42_run8 := by decide +kernel

private def box36647_15_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram42_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a68265))).map Grid.toRows)
private def box36647_15_gram42_run16 : Option (Grid 11) := box36647_15_gram42_run16Rows.map Grid.ofRows
private theorem box36647_15_gram42_run16_eq : (box36647_15_gram42_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a68265)) = box36647_15_gram42_run16 := by decide +kernel

private def box36647_15_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram42_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a68654725470838273))).map Grid.toRows)
private def box36647_15_gram42_run24 : Option (Grid 11) := box36647_15_gram42_run24Rows.map Grid.ofRows
private theorem box36647_15_gram42_run24_eq : (box36647_15_gram42_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928072874282a68654725470838273)) = box36647_15_gram42_run24 := by decide +kernel

private def box36647_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram42_run24.bind (run row36647Orientation.signs 4 0x7210715470838073))).map Grid.toRows)
private def box36647_15_gram42_run32 : Option (Grid 11) := box36647_15_gram42_run32Rows.map Grid.ofRows
private theorem box36647_15_gram42_run32_eq : (box36647_15_gram42_run24.bind (run row36647Orientation.signs 4 0x7210715470838073)) = box36647_15_gram42_run32 := by decide +kernel

private theorem box36647_15_gram42_run : box36647_15_gram40_right.bind (run row36647Orientation.signs 36 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a682659864865492547254749270424051502185a686a5a26542652165725461547492) = box36647_15_gram42_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a682659864865492547254749270424051502185a686a5a26542652165725461547492 box36647_15_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a6826598648654925472547492704240515021 box36647_15_gram42_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a68265 box36647_15_gram42_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x721071547083807374928072874282a68654725470838273 box36647_15_gram42_run24_eq (box36647_15_gram42_run32_eq))))

def box36647_15_gram42 : Tree 11 := .close 36 0x721071547083807374928072874282a686547254708382737492809287429041327085a682a682659864865492547254749270424051502185a686a5a26542652165725461547492
private theorem box36647_15_gram42_checked : box36647_15_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram42_run (by decide +kernel)

def box36647_15_gram40 : Tree 11 := .split 14 0x7254749272547492725474929254915485a686a57495426595648564 5 6 (66030530111298) box36647_15_gram41 box36647_15_gram42
private theorem box36647_15_gram40_checked : box36647_15_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram40_run box36647_15_gram40_left_eq box36647_15_gram40_right_eq box36647_15_gram41_checked box36647_15_gram42_checked

def box36647_15_gram36 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram37 box36647_15_gram40
private theorem box36647_15_gram36_checked : box36647_15_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram36_run box36647_15_gram36_left_eq box36647_15_gram36_right_eq box36647_15_gram37_checked box36647_15_gram40_checked

def box36647_15_gram32 : Tree 11 := .split 5 0x86a4a465a452a2654265 4 5 (16915968338578) box36647_15_gram33 box36647_15_gram36
theorem box36647_15_gram32_checked : box36647_15_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram32_run box36647_15_gram32_left_eq box36647_15_gram32_right_eq box36647_15_gram33_checked box36647_15_gram36_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
