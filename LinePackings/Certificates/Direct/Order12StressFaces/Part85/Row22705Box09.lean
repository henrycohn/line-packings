module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22705 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22705_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22705Pattern row22705Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box22705_9_start : Option (Grid 12) := box22705_9_startRows.map Grid.ofRows
private theorem box22705_9_start_eq : (some (angleStart row22705Pattern row22705Cuts (208221114021707, 208590549928640))) = box22705_9_start := by decide +kernel

private def box22705_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_start.bind (run row22705Orientation.signs 14 0x53715031b38773857185857153715021213032107385718521857351))).map Grid.toRows)
private def box22705_9_gram0_run0 : Option (Grid 12) := box22705_9_gram0_run0Rows.map Grid.ofRows
private theorem box22705_9_gram0_run0_eq : (box22705_9_start.bind (run row22705Orientation.signs 14 0x53715031b38773857185857153715021213032107385718521857351)) = box22705_9_gram0_run0 := by decide +kernel

private theorem box22705_9_gram0_run : box22705_9_start.bind (run row22705Orientation.signs 14 0x53715031b38773857185857153715021213032107385718521857351) = box22705_9_gram0_run0 :=
  box22705_9_gram0_run0_eq

private def box22705_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram0_run0 0 0 4 8 (-119546560246801) false).map Grid.toRows)
private def box22705_9_gram0_left : Option (Grid 12) := box22705_9_gram0_leftRows.map Grid.ofRows
private theorem box22705_9_gram0_left_eq : splitChild? row22705Orientation.signs box22705_9_gram0_run0 0 0 4 8 (-119546560246801) false = box22705_9_gram0_left := by decide +kernel

private def box22705_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram0_run0 0 0 4 8 (-119546560246801) true).map Grid.toRows)
private def box22705_9_gram0_right : Option (Grid 12) := box22705_9_gram0_rightRows.map Grid.ofRows
private theorem box22705_9_gram0_right_eq : splitChild? row22705Orientation.signs box22705_9_gram0_run0 0 0 4 8 (-119546560246801) true = box22705_9_gram0_right := by decide +kernel

private def box22705_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram0_left.bind (run row22705Orientation.signs 27 0xa0958253954132105487918421538271843021303210b083215321303210215343902130321021535481213032102153805121303210))).map Grid.toRows)
private def box22705_9_gram1_run0 : Option (Grid 12) := box22705_9_gram1_run0Rows.map Grid.ofRows
private theorem box22705_9_gram1_run0_eq : (box22705_9_gram0_left.bind (run row22705Orientation.signs 27 0xa0958253954132105487918421538271843021303210b083215321303210215343902130321021535481213032102153805121303210)) = box22705_9_gram1_run0 := by decide +kernel

private theorem box22705_9_gram1_run : box22705_9_gram0_left.bind (run row22705Orientation.signs 27 0xa0958253954132105487918421538271843021303210b083215321303210215343902130321021535481213032102153805121303210) = box22705_9_gram1_run0 :=
  box22705_9_gram1_run0_eq

private def box22705_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram1_run0 0 0 3 4 (86973441971552) false).map Grid.toRows)
private def box22705_9_gram1_left : Option (Grid 12) := box22705_9_gram1_leftRows.map Grid.ofRows
private theorem box22705_9_gram1_left_eq : splitChild? row22705Orientation.signs box22705_9_gram1_run0 0 0 3 4 (86973441971552) false = box22705_9_gram1_left := by decide +kernel

private def box22705_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram1_run0 0 0 3 4 (86973441971552) true).map Grid.toRows)
private def box22705_9_gram1_right : Option (Grid 12) := box22705_9_gram1_rightRows.map Grid.ofRows
private theorem box22705_9_gram1_right_eq : splitChild? row22705Orientation.signs box22705_9_gram1_run0 0 0 3 4 (86973441971552) true = box22705_9_gram1_right := by decide +kernel

private def box22705_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram1_left.bind (run row22705Orientation.signs 32 0xb4a88430809686baa6b886baa6b8a64086baa6b886baa6b8a0936490439086baa6b8a3b8a640b34086baa6b8a095b0649853b043a04390434390a940a64086baa6b8b4a8a09595416490a940a640843086baa095809398539143904395414390a940a640a0959143a0439043405195416490439054a34093914390435431))).map Grid.toRows)
private def box22705_9_gram2_run0 : Option (Grid 12) := box22705_9_gram2_run0Rows.map Grid.ofRows
private theorem box22705_9_gram2_run0_eq : (box22705_9_gram1_left.bind (run row22705Orientation.signs 32 0xb4a88430809686baa6b886baa6b8a64086baa6b886baa6b8a0936490439086baa6b8a3b8a640b34086baa6b8a095b0649853b043a04390434390a940a64086baa6b8b4a8a09595416490a940a640843086baa095809398539143904395414390a940a640a0959143a0439043405195416490439054a34093914390435431)) = box22705_9_gram2_run0 := by decide +kernel

private def box22705_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram2_run0.bind (run row22705Orientation.signs 31 0xb4a88430809686baa6b886baa6b8a64086baa6b886baa6b8a0936490439086baa6b8a3b8a640b34086baa6b8a095b0649853b043a04390434390a940a640))).map Grid.toRows)
private def box22705_9_gram2_run32 : Option (Grid 12) := box22705_9_gram2_run32Rows.map Grid.ofRows
private theorem box22705_9_gram2_run32_eq : (box22705_9_gram2_run0.bind (run row22705Orientation.signs 31 0xb4a88430809686baa6b886baa6b8a64086baa6b886baa6b8a0936490439086baa6b8a3b8a640b34086baa6b8a095b0649853b043a04390434390a940a640)) = box22705_9_gram2_run32 := by decide +kernel

private theorem box22705_9_gram2_run : box22705_9_gram1_left.bind (run row22705Orientation.signs 63 0xb4a88430809686baa6b886baa6b8a64086baa6b886baa6b8a0936490439086baa6b8a3b8a640b34086baa6b8a095b0649853b043a04390434390a940a64086baa6b8b4a8a09595416490a940a640843086baa095809398539143904395414390a940a640a0959143a0439043405195416490439054a34093914390435431) = box22705_9_gram2_run32 :=
  run_from_eq row22705Orientation.signs 32 31 0xb4a88430809686baa6b886baa6b8a64086baa6b886baa6b8a0936490439086baa6b8a3b8a640b34086baa6b8a095b0649853b043a04390434390a940a64086baa6b8b4a8a09595416490a940a640843086baa095809398539143904395414390a940a640a0959143a0439043405195416490439054a34093914390435431 box22705_9_gram2_run0_eq (box22705_9_gram2_run32_eq)

private def box22705_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram2_run32 0 0 4 8 (-143785873015015) false).map Grid.toRows)
private def box22705_9_gram2_left : Option (Grid 12) := box22705_9_gram2_leftRows.map Grid.ofRows
private theorem box22705_9_gram2_left_eq : splitChild? row22705Orientation.signs box22705_9_gram2_run32 0 0 4 8 (-143785873015015) false = box22705_9_gram2_left := by decide +kernel

private def box22705_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram2_run32 0 0 4 8 (-143785873015015) true).map Grid.toRows)
private def box22705_9_gram2_right : Option (Grid 12) := box22705_9_gram2_rightRows.map Grid.ofRows
private theorem box22705_9_gram2_right_eq : splitChild? row22705Orientation.signs box22705_9_gram2_run32 0 0 4 8 (-143785873015015) true = box22705_9_gram2_right := by decide +kernel

private def box22705_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram2_left.bind (run row22705Orientation.signs 3 0x804343919184))).map Grid.toRows)
private def box22705_9_gram3_run0 : Option (Grid 12) := box22705_9_gram3_run0Rows.map Grid.ofRows
private theorem box22705_9_gram3_run0_eq : (box22705_9_gram2_left.bind (run row22705Orientation.signs 3 0x804343919184)) = box22705_9_gram3_run0 := by decide +kernel

private theorem box22705_9_gram3_run : box22705_9_gram2_left.bind (run row22705Orientation.signs 3 0x804343919184) = box22705_9_gram3_run0 :=
  box22705_9_gram3_run0_eq

def box22705_9_gram3 : Tree 12 := .close 3 0x804343919184
private theorem box22705_9_gram3_checked : box22705_9_gram3.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box22705_9_gram3_run (by decide +kernel)

private def box22705_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram2_right.bind (run row22705Orientation.signs 24 0x60b4b0434062604264b04390b460642042b760b4b264b064b273b043405164b0b340b7a8b4a854874287a784b064b043))).map Grid.toRows)
private def box22705_9_gram4_run0 : Option (Grid 12) := box22705_9_gram4_run0Rows.map Grid.ofRows
private theorem box22705_9_gram4_run0_eq : (box22705_9_gram2_right.bind (run row22705Orientation.signs 24 0x60b4b0434062604264b04390b460642042b760b4b264b064b273b043405164b0b340b7a8b4a854874287a784b064b043)) = box22705_9_gram4_run0 := by decide +kernel

private theorem box22705_9_gram4_run : box22705_9_gram2_right.bind (run row22705Orientation.signs 24 0x60b4b0434062604264b04390b460642042b760b4b264b064b273b043405164b0b340b7a8b4a854874287a784b064b043) = box22705_9_gram4_run0 :=
  box22705_9_gram4_run0_eq

def box22705_9_gram4 : Tree 12 := .close 24 0x60b4b0434062604264b04390b460642042b760b4b264b064b273b043405164b0b340b7a8b4a854874287a784b064b043
private theorem box22705_9_gram4_checked : box22705_9_gram4.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box22705_9_gram4_run (by decide +kernel)

def box22705_9_gram2 : Tree 12 := .split 63 0xb4a88430809686baa6b886baa6b8a64086baa6b886baa6b8a0936490439086baa6b8a3b8a640b34086baa6b8a095b0649853b043a04390434390a940a64086baa6b8b4a8a09595416490a940a640843086baa095809398539143904395414390a940a640a0959143a0439043405195416490439054a34093914390435431 4 8 (-143785873015015) box22705_9_gram3 box22705_9_gram4
private theorem box22705_9_gram2_checked : box22705_9_gram2.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box22705_9_gram2_run box22705_9_gram2_left_eq box22705_9_gram2_right_eq box22705_9_gram3_checked box22705_9_gram4_checked

private def box22705_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram1_right.bind (run row22705Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22705_9_gram5_run0 : Option (Grid 12) := box22705_9_gram5_run0Rows.map Grid.ofRows
private theorem box22705_9_gram5_run0_eq : (box22705_9_gram1_right.bind (run row22705Orientation.signs 1 0x8043)) = box22705_9_gram5_run0 := by decide +kernel

private theorem box22705_9_gram5_run : box22705_9_gram1_right.bind (run row22705Orientation.signs 1 0x8043) = box22705_9_gram5_run0 :=
  box22705_9_gram5_run0_eq

def box22705_9_gram5 : Tree 12 := .close 1 0x8043
private theorem box22705_9_gram5_checked : box22705_9_gram5.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box22705_9_gram5_run (by decide +kernel)

def box22705_9_gram1 : Tree 12 := .split 27 0xa0958253954132105487918421538271843021303210b083215321303210215343902130321021535481213032102153805121303210 3 4 (86973441971552) box22705_9_gram2 box22705_9_gram5
private theorem box22705_9_gram1_checked : box22705_9_gram1.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22705_9_gram1_run box22705_9_gram1_left_eq box22705_9_gram1_right_eq box22705_9_gram2_checked box22705_9_gram5_checked

private def box22705_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram0_right.bind (run row22705Orientation.signs 7 0x5371738521534351213032105487))).map Grid.toRows)
private def box22705_9_gram6_run0 : Option (Grid 12) := box22705_9_gram6_run0Rows.map Grid.ofRows
private theorem box22705_9_gram6_run0_eq : (box22705_9_gram0_right.bind (run row22705Orientation.signs 7 0x5371738521534351213032105487)) = box22705_9_gram6_run0 := by decide +kernel

private theorem box22705_9_gram6_run : box22705_9_gram0_right.bind (run row22705Orientation.signs 7 0x5371738521534351213032105487) = box22705_9_gram6_run0 :=
  box22705_9_gram6_run0_eq

private def box22705_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram6_run0 0 0 3 4 (114500055975229) false).map Grid.toRows)
private def box22705_9_gram6_left : Option (Grid 12) := box22705_9_gram6_leftRows.map Grid.ofRows
private theorem box22705_9_gram6_left_eq : splitChild? row22705Orientation.signs box22705_9_gram6_run0 0 0 3 4 (114500055975229) false = box22705_9_gram6_left := by decide +kernel

private def box22705_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram6_run0 0 0 3 4 (114500055975229) true).map Grid.toRows)
private def box22705_9_gram6_right : Option (Grid 12) := box22705_9_gram6_rightRows.map Grid.ofRows
private theorem box22705_9_gram6_right_eq : splitChild? row22705Orientation.signs box22705_9_gram6_run0 0 0 3 4 (114500055975229) true = box22705_9_gram6_right := by decide +kernel

private def box22705_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram6_left.bind (run row22705Orientation.signs 7 0xb4a88475a7844051543121303210))).map Grid.toRows)
private def box22705_9_gram7_run0 : Option (Grid 12) := box22705_9_gram7_run0Rows.map Grid.ofRows
private theorem box22705_9_gram7_run0_eq : (box22705_9_gram6_left.bind (run row22705Orientation.signs 7 0xb4a88475a7844051543121303210)) = box22705_9_gram7_run0 := by decide +kernel

private theorem box22705_9_gram7_run : box22705_9_gram6_left.bind (run row22705Orientation.signs 7 0xb4a88475a7844051543121303210) = box22705_9_gram7_run0 :=
  box22705_9_gram7_run0_eq

private def box22705_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram7_run0 0 0 3 4 (87760180036910) false).map Grid.toRows)
private def box22705_9_gram7_left : Option (Grid 12) := box22705_9_gram7_leftRows.map Grid.ofRows
private theorem box22705_9_gram7_left_eq : splitChild? row22705Orientation.signs box22705_9_gram7_run0 0 0 3 4 (87760180036910) false = box22705_9_gram7_left := by decide +kernel

private def box22705_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram7_run0 0 0 3 4 (87760180036910) true).map Grid.toRows)
private def box22705_9_gram7_right : Option (Grid 12) := box22705_9_gram7_rightRows.map Grid.ofRows
private theorem box22705_9_gram7_right_eq : splitChild? row22705Orientation.signs box22705_9_gram7_run0 0 0 3 4 (87760180036910) true = box22705_9_gram7_right := by decide +kernel

private def box22705_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram7_left.bind (run row22705Orientation.signs 32 0x32b8b29682b48473825373b292403240b7a842b74287b2968253a751b960b940b34092403240b7a842b7428771a4a784b264b06482534253b043a751405150316490b340b2403210b7a8b4a842877385847571a4b064a754a15482532153b0439043405153415431649021303210))).map Grid.toRows)
private def box22705_9_gram8_run0 : Option (Grid 12) := box22705_9_gram8_run0Rows.map Grid.ofRows
private theorem box22705_9_gram8_run0_eq : (box22705_9_gram7_left.bind (run row22705Orientation.signs 32 0x32b8b29682b48473825373b292403240b7a842b74287b2968253a751b960b940b34092403240b7a842b7428771a4a784b264b06482534253b043a751405150316490b340b2403210b7a8b4a842877385847571a4b064a754a15482532153b0439043405153415431649021303210)) = box22705_9_gram8_run0 := by decide +kernel

private def box22705_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram8_run0.bind (run row22705Orientation.signs 23 0x32b8b29682b48473825373b292403240b7a842b74287b2968253a751b960b940b34092403240b7a842b7428771a4))).map Grid.toRows)
private def box22705_9_gram8_run32 : Option (Grid 12) := box22705_9_gram8_run32Rows.map Grid.ofRows
private theorem box22705_9_gram8_run32_eq : (box22705_9_gram8_run0.bind (run row22705Orientation.signs 23 0x32b8b29682b48473825373b292403240b7a842b74287b2968253a751b960b940b34092403240b7a842b7428771a4)) = box22705_9_gram8_run32 := by decide +kernel

private theorem box22705_9_gram8_run : box22705_9_gram7_left.bind (run row22705Orientation.signs 55 0x32b8b29682b48473825373b292403240b7a842b74287b2968253a751b960b940b34092403240b7a842b7428771a4a784b264b06482534253b043a751405150316490b340b2403210b7a8b4a842877385847571a4b064a754a15482532153b0439043405153415431649021303210) = box22705_9_gram8_run32 :=
  run_from_eq row22705Orientation.signs 32 23 0x32b8b29682b48473825373b292403240b7a842b74287b2968253a751b960b940b34092403240b7a842b7428771a4a784b264b06482534253b043a751405150316490b340b2403210b7a8b4a842877385847571a4b064a754a15482532153b0439043405153415431649021303210 box22705_9_gram8_run0_eq (box22705_9_gram8_run32_eq)

def box22705_9_gram8 : Tree 12 := .close 55 0x32b8b29682b48473825373b292403240b7a842b74287b2968253a751b960b940b34092403240b7a842b7428771a4a784b264b06482534253b043a751405150316490b340b2403210b7a8b4a842877385847571a4b064a754a15482532153b0439043405153415431649021303210
private theorem box22705_9_gram8_checked : box22705_9_gram8.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box22705_9_gram8_run (by decide +kernel)

private def box22705_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram7_right.bind (run row22705Orientation.signs 13 0x6490b24032104287a17580b4b06442a382532153b04340316490))).map Grid.toRows)
private def box22705_9_gram9_run0 : Option (Grid 12) := box22705_9_gram9_run0Rows.map Grid.ofRows
private theorem box22705_9_gram9_run0_eq : (box22705_9_gram7_right.bind (run row22705Orientation.signs 13 0x6490b24032104287a17580b4b06442a382532153b04340316490)) = box22705_9_gram9_run0 := by decide +kernel

private theorem box22705_9_gram9_run : box22705_9_gram7_right.bind (run row22705Orientation.signs 13 0x6490b24032104287a17580b4b06442a382532153b04340316490) = box22705_9_gram9_run0 :=
  box22705_9_gram9_run0_eq

private def box22705_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram9_run0 0 0 4 8 (-93975086877432) false).map Grid.toRows)
private def box22705_9_gram9_left : Option (Grid 12) := box22705_9_gram9_leftRows.map Grid.ofRows
private theorem box22705_9_gram9_left_eq : splitChild? row22705Orientation.signs box22705_9_gram9_run0 0 0 4 8 (-93975086877432) false = box22705_9_gram9_left := by decide +kernel

private def box22705_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_9_gram9_run0 0 0 4 8 (-93975086877432) true).map Grid.toRows)
private def box22705_9_gram9_right : Option (Grid 12) := box22705_9_gram9_rightRows.map Grid.ofRows
private theorem box22705_9_gram9_right_eq : splitChild? row22705Orientation.signs box22705_9_gram9_run0 0 0 4 8 (-93975086877432) true = box22705_9_gram9_right := by decide +kernel

private def box22705_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram9_left.bind (run row22705Orientation.signs 32 0x32b832b7b29682b4b2648253537164b0b960b9409240324042b74287b2967385b08382535371b960b940b3409240324042b74287738571a4b264b064b08382535371b340b7a8b4a8a17571a4a784a184))).map Grid.toRows)
private def box22705_9_gram10_run0 : Option (Grid 12) := box22705_9_gram10_run0Rows.map Grid.ofRows
private theorem box22705_9_gram10_run0_eq : (box22705_9_gram9_left.bind (run row22705Orientation.signs 32 0x32b832b7b29682b4b2648253537164b0b960b9409240324042b74287b2967385b08382535371b960b940b3409240324042b74287738571a4b264b064b08382535371b340b7a8b4a8a17571a4a784a184)) = box22705_9_gram10_run0 := by decide +kernel

private def box22705_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram10_run0.bind (run row22705Orientation.signs 8 0x32b832b7b29682b4b2648253537164b0))).map Grid.toRows)
private def box22705_9_gram10_run32 : Option (Grid 12) := box22705_9_gram10_run32Rows.map Grid.ofRows
private theorem box22705_9_gram10_run32_eq : (box22705_9_gram10_run0.bind (run row22705Orientation.signs 8 0x32b832b7b29682b4b2648253537164b0)) = box22705_9_gram10_run32 := by decide +kernel

private theorem box22705_9_gram10_run : box22705_9_gram9_left.bind (run row22705Orientation.signs 40 0x32b832b7b29682b4b2648253537164b0b960b9409240324042b74287b2967385b08382535371b960b940b3409240324042b74287738571a4b264b064b08382535371b340b7a8b4a8a17571a4a784a184) = box22705_9_gram10_run32 :=
  run_from_eq row22705Orientation.signs 32 8 0x32b832b7b29682b4b2648253537164b0b960b9409240324042b74287b2967385b08382535371b960b940b3409240324042b74287738571a4b264b064b08382535371b340b7a8b4a8a17571a4a784a184 box22705_9_gram10_run0_eq (box22705_9_gram10_run32_eq)

def box22705_9_gram10 : Tree 12 := .close 40 0x32b832b7b29682b4b2648253537164b0b960b9409240324042b74287b2967385b08382535371b960b940b3409240324042b74287738571a4b264b064b08382535371b340b7a8b4a8a17571a4a784a184
private theorem box22705_9_gram10_checked : box22705_9_gram10.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box22705_9_gram10_run (by decide +kernel)

private def box22705_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784))).map Grid.toRows)
private def box22705_9_gram11_run0 : Option (Grid 12) := box22705_9_gram11_run0Rows.map Grid.ofRows
private theorem box22705_9_gram11_run0_eq : (box22705_9_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784)) = box22705_9_gram11_run0 := by decide +kernel

private theorem box22705_9_gram11_run : box22705_9_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784) = box22705_9_gram11_run0 :=
  box22705_9_gram11_run0_eq

def box22705_9_gram11 : Tree 12 := .close 2 0xa075a784
private theorem box22705_9_gram11_checked : box22705_9_gram11.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box22705_9_gram11_run (by decide +kernel)

def box22705_9_gram9 : Tree 12 := .split 13 0x6490b24032104287a17580b4b06442a382532153b04340316490 4 8 (-93975086877432) box22705_9_gram10 box22705_9_gram11
private theorem box22705_9_gram9_checked : box22705_9_gram9.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box22705_9_gram9_run box22705_9_gram9_left_eq box22705_9_gram9_right_eq box22705_9_gram10_checked box22705_9_gram11_checked

def box22705_9_gram7 : Tree 12 := .split 7 0xb4a88475a7844051543121303210 3 4 (87760180036910) box22705_9_gram8 box22705_9_gram9
private theorem box22705_9_gram7_checked : box22705_9_gram7.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box22705_9_gram7_run box22705_9_gram7_left_eq box22705_9_gram7_right_eq box22705_9_gram8_checked box22705_9_gram9_checked

private def box22705_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram6_right.bind (run row22705Orientation.signs 32 0x32b7b2967385b9749753925395437532537173514351534197315431321085a9b7a8b4a8b3a8b3877385847571a4a97495a354a3a1939853a753975321539543914385715371735143519541a341534154312130321043b8b7a8b3a57385a17575a471a4b584a754a15495a354a32153a743543121303210))).map Grid.toRows)
private def box22705_9_gram12_run0 : Option (Grid 12) := box22705_9_gram12_run0Rows.map Grid.ofRows
private theorem box22705_9_gram12_run0_eq : (box22705_9_gram6_right.bind (run row22705Orientation.signs 32 0x32b7b2967385b9749753925395437532537173514351534197315431321085a9b7a8b4a8b3a8b3877385847571a4a97495a354a3a1939853a753975321539543914385715371735143519541a341534154312130321043b8b7a8b3a57385a17575a471a4b584a754a15495a354a32153a743543121303210)) = box22705_9_gram12_run0 := by decide +kernel

private def box22705_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_9_gram12_run0.bind (run row22705Orientation.signs 28 0x32b7b2967385b9749753925395437532537173514351534197315431321085a9b7a8b4a8b3a8b3877385847571a4a97495a354a3a1939853))).map Grid.toRows)
private def box22705_9_gram12_run32 : Option (Grid 12) := box22705_9_gram12_run32Rows.map Grid.ofRows
private theorem box22705_9_gram12_run32_eq : (box22705_9_gram12_run0.bind (run row22705Orientation.signs 28 0x32b7b2967385b9749753925395437532537173514351534197315431321085a9b7a8b4a8b3a8b3877385847571a4a97495a354a3a1939853)) = box22705_9_gram12_run32 := by decide +kernel

private theorem box22705_9_gram12_run : box22705_9_gram6_right.bind (run row22705Orientation.signs 60 0x32b7b2967385b9749753925395437532537173514351534197315431321085a9b7a8b4a8b3a8b3877385847571a4a97495a354a3a1939853a753975321539543914385715371735143519541a341534154312130321043b8b7a8b3a57385a17575a471a4b584a754a15495a354a32153a743543121303210) = box22705_9_gram12_run32 :=
  run_from_eq row22705Orientation.signs 32 28 0x32b7b2967385b9749753925395437532537173514351534197315431321085a9b7a8b4a8b3a8b3877385847571a4a97495a354a3a1939853a753975321539543914385715371735143519541a341534154312130321043b8b7a8b3a57385a17575a471a4b584a754a15495a354a32153a743543121303210 box22705_9_gram12_run0_eq (box22705_9_gram12_run32_eq)

def box22705_9_gram12 : Tree 12 := .close 60 0x32b7b2967385b9749753925395437532537173514351534197315431321085a9b7a8b4a8b3a8b3877385847571a4a97495a354a3a1939853a753975321539543914385715371735143519541a341534154312130321043b8b7a8b3a57385a17575a471a4b584a754a15495a354a32153a743543121303210
private theorem box22705_9_gram12_checked : box22705_9_gram12.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box22705_9_gram12_run (by decide +kernel)

def box22705_9_gram6 : Tree 12 := .split 7 0x5371738521534351213032105487 3 4 (114500055975229) box22705_9_gram7 box22705_9_gram12
private theorem box22705_9_gram6_checked : box22705_9_gram6.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22705_9_gram6_run box22705_9_gram6_left_eq box22705_9_gram6_right_eq box22705_9_gram7_checked box22705_9_gram12_checked

def box22705_9_gram0 : Tree 12 := .split 14 0x53715031b38773857185857153715021213032107385718521857351 4 8 (-119546560246801) box22705_9_gram1 box22705_9_gram6
private theorem box22705_9_gram0_checked : box22705_9_gram0.checkToFrom row22705Orientation.signs (fun _ => false) box22705_9_start = true :=
  Tree.checkToFrom_split_eq box22705_9_gram0_run box22705_9_gram0_left_eq box22705_9_gram0_right_eq box22705_9_gram1_checked box22705_9_gram6_checked

def box22705_9 : CoherenceTree 12 := .box box22705_9_gram0

theorem box22705_9_checked : box22705_9.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22705Pattern) (s := row22705Orientation.signs) (cuts := row22705Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22705_9_gram0)
    box22705_9_start_eq box22705_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
