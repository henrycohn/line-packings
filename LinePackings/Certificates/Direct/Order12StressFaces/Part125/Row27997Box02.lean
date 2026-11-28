module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27997_2_start : Option (Grid 12) := box27997_2_startRows.map Grid.ofRows
private theorem box27997_2_start_eq : (some (angleStart row27997Pattern row27997Cuts (204526754952379, 204896190859312))) = box27997_2_start := by decide +kernel

private def box27997_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_start.bind (run row27997Orientation.signs 11 0x6340b195976460927032926121607640869160918640))).map Grid.toRows)
private def box27997_2_gram0_run0 : Option (Grid 12) := box27997_2_gram0_run0Rows.map Grid.ofRows
private theorem box27997_2_gram0_run0_eq : (box27997_2_start.bind (run row27997Orientation.signs 11 0x6340b195976460927032926121607640869160918640)) = box27997_2_gram0_run0 := by decide +kernel

private theorem box27997_2_gram0_run : box27997_2_start.bind (run row27997Orientation.signs 11 0x6340b195976460927032926121607640869160918640) = box27997_2_gram0_run0 :=
  box27997_2_gram0_run0_eq

private def box27997_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram0_run0 0 0 3 11 (-110324860391599) false).map Grid.toRows)
private def box27997_2_gram0_left : Option (Grid 12) := box27997_2_gram0_leftRows.map Grid.ofRows
private theorem box27997_2_gram0_left_eq : splitChild? row27997Orientation.signs box27997_2_gram0_run0 0 0 3 11 (-110324860391599) false = box27997_2_gram0_left := by decide +kernel

private def box27997_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram0_run0 0 0 3 11 (-110324860391599) true).map Grid.toRows)
private def box27997_2_gram0_right : Option (Grid 12) := box27997_2_gram0_rightRows.map Grid.ofRows
private theorem box27997_2_gram0_right_eq : splitChild? row27997Orientation.signs box27997_2_gram0_run0 0 0 3 11 (-110324860391599) true = box27997_2_gram0_right := by decide +kernel

private def box27997_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram0_left.bind (run row27997Orientation.signs 7 0x8793978387a3a3b8b493b083ba53))).map Grid.toRows)
private def box27997_2_gram1_run0 : Option (Grid 12) := box27997_2_gram1_run0Rows.map Grid.ofRows
private theorem box27997_2_gram1_run0_eq : (box27997_2_gram0_left.bind (run row27997Orientation.signs 7 0x8793978387a3a3b8b493b083ba53)) = box27997_2_gram1_run0 := by decide +kernel

private theorem box27997_2_gram1_run : box27997_2_gram0_left.bind (run row27997Orientation.signs 7 0x8793978387a3a3b8b493b083ba53) = box27997_2_gram1_run0 :=
  box27997_2_gram1_run0_eq

private def box27997_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram1_run0 0 0 1 11 (79295128895735) false).map Grid.toRows)
private def box27997_2_gram1_left : Option (Grid 12) := box27997_2_gram1_leftRows.map Grid.ofRows
private theorem box27997_2_gram1_left_eq : splitChild? row27997Orientation.signs box27997_2_gram1_run0 0 0 1 11 (79295128895735) false = box27997_2_gram1_left := by decide +kernel

private def box27997_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram1_run0 0 0 1 11 (79295128895735) true).map Grid.toRows)
private def box27997_2_gram1_right : Option (Grid 12) := box27997_2_gram1_rightRows.map Grid.ofRows
private theorem box27997_2_gram1_right_eq : splitChild? row27997Orientation.signs box27997_2_gram1_run0 0 0 1 11 (79295128895735) true = box27997_2_gram1_right := by decide +kernel

private def box27997_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram1_left.bind (run row27997Orientation.signs 19 0xb7607640762070b9b7a8b09880b4b784b0849084608487938493978398b186b1b691b091b490))).map Grid.toRows)
private def box27997_2_gram2_run0 : Option (Grid 12) := box27997_2_gram2_run0Rows.map Grid.ofRows
private theorem box27997_2_gram2_run0_eq : (box27997_2_gram1_left.bind (run row27997Orientation.signs 19 0xb7607640762070b9b7a8b09880b4b784b0849084608487938493978398b186b1b691b091b490)) = box27997_2_gram2_run0 := by decide +kernel

private theorem box27997_2_gram2_run : box27997_2_gram1_left.bind (run row27997Orientation.signs 19 0xb7607640762070b9b7a8b09880b4b784b0849084608487938493978398b186b1b691b091b490) = box27997_2_gram2_run0 :=
  box27997_2_gram2_run0_eq

def box27997_2_gram2 : Tree 12 := .close 19 0xb7607640762070b9b7a8b09880b4b784b0849084608487938493978398b186b1b691b091b490
private theorem box27997_2_gram2_checked : box27997_2_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_2_gram2_run (by decide +kernel)

private def box27997_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram1_right.bind (run row27997Orientation.signs 32 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b490327091b5b195976498b397839573765395b16591b391639191b5b19598b397839573b04395b1b381b490b19598b387a375a3b04395b1b381a3b8b19595b1b381b051))).map Grid.toRows)
private def box27997_2_gram3_run0 : Option (Grid 12) := box27997_2_gram3_run0Rows.map Grid.ofRows
private theorem box27997_2_gram3_run0_eq : (box27997_2_gram1_right.bind (run row27997Orientation.signs 32 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b490327091b5b195976498b397839573765395b16591b391639191b5b19598b397839573b04395b1b381b490b19598b387a375a3b04395b1b381a3b8b19595b1b381b051)) = box27997_2_gram3_run0 := by decide +kernel

private def box27997_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram3_run0.bind (run row27997Orientation.signs 32 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b4903270))).map Grid.toRows)
private def box27997_2_gram3_run32 : Option (Grid 12) := box27997_2_gram3_run32Rows.map Grid.ofRows
private theorem box27997_2_gram3_run32_eq : (box27997_2_gram3_run0.bind (run row27997Orientation.signs 32 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b4903270)) = box27997_2_gram3_run32 := by decide +kernel

private def box27997_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram3_run32.bind (run row27997Orientation.signs 4 0x90b5907597647593))).map Grid.toRows)
private def box27997_2_gram3_run64 : Option (Grid 12) := box27997_2_gram3_run64Rows.map Grid.ofRows
private theorem box27997_2_gram3_run64_eq : (box27997_2_gram3_run32.bind (run row27997Orientation.signs 4 0x90b5907597647593)) = box27997_2_gram3_run64 := by decide +kernel

private theorem box27997_2_gram3_run : box27997_2_gram1_right.bind (run row27997Orientation.signs 68 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b490327091b5b195976498b397839573765395b16591b391639191b5b19598b397839573b04395b1b381b490b19598b387a375a3b04395b1b381a3b8b19595b1b381b051) = box27997_2_gram3_run64 :=
  run_from_eq row27997Orientation.signs 32 36 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b490327091b5b195976498b397839573765395b16591b391639191b5b19598b397839573b04395b1b381b490b19598b387a375a3b04395b1b381a3b8b19595b1b381b051 box27997_2_gram3_run0_eq (run_from_eq row27997Orientation.signs 32 4 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b4903270 box27997_2_gram3_run32_eq (box27997_2_gram3_run64_eq))

def box27997_2_gram3 : Tree 12 := .close 68 0x90b59075976475939483b0839573706295b17691b3916091509194819831943195b09750714091b5b195976498b39083957376537053b043703295b16591b39163915091b490327091b5b195976498b397839573765395b16591b391639191b5b19598b397839573b04395b1b381b490b19598b387a375a3b04395b1b381a3b8b19595b1b381b051
private theorem box27997_2_gram3_checked : box27997_2_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27997_2_gram3_run (by decide +kernel)

def box27997_2_gram1 : Tree 12 := .split 7 0x8793978387a3a3b8b493b083ba53 1 11 (79295128895735) box27997_2_gram2 box27997_2_gram3
private theorem box27997_2_gram1_checked : box27997_2_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_2_gram1_run box27997_2_gram1_left_eq box27997_2_gram1_right_eq box27997_2_gram2_checked box27997_2_gram3_checked

private theorem box27997_2_gram4_run : box27997_2_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_2_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_2_gram0_right

private def box27997_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram0_right 0 0 1 11 (79295128895735) false).map Grid.toRows)
private def box27997_2_gram4_left : Option (Grid 12) := box27997_2_gram4_leftRows.map Grid.ofRows
private theorem box27997_2_gram4_left_eq : splitChild? row27997Orientation.signs box27997_2_gram0_right 0 0 1 11 (79295128895735) false = box27997_2_gram4_left := by decide +kernel

private def box27997_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram0_right 0 0 1 11 (79295128895735) true).map Grid.toRows)
private def box27997_2_gram4_right : Option (Grid 12) := box27997_2_gram4_rightRows.map Grid.ofRows
private theorem box27997_2_gram4_right_eq : splitChild? row27997Orientation.signs box27997_2_gram0_right 0 0 1 11 (79295128895735) true = box27997_2_gram4_right := by decide +kernel

private def box27997_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box27997_2_gram5_run0 : Option (Grid 12) := box27997_2_gram5_run0Rows.map Grid.ofRows
private theorem box27997_2_gram5_run0_eq : (box27997_2_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1)) = box27997_2_gram5_run0 := by decide +kernel

private theorem box27997_2_gram5_run : box27997_2_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1) = box27997_2_gram5_run0 :=
  box27997_2_gram5_run0_eq

def box27997_2_gram5 : Tree 12 := .close 2 0xb98398b1
private theorem box27997_2_gram5_checked : box27997_2_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27997_2_gram5_run (by decide +kernel)

private def box27997_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram4_right.bind (run row27997Orientation.signs 8 0x5091b19595b1b091b19595b1b19595b1))).map Grid.toRows)
private def box27997_2_gram6_run0 : Option (Grid 12) := box27997_2_gram6_run0Rows.map Grid.ofRows
private theorem box27997_2_gram6_run0_eq : (box27997_2_gram4_right.bind (run row27997Orientation.signs 8 0x5091b19595b1b091b19595b1b19595b1)) = box27997_2_gram6_run0 := by decide +kernel

private theorem box27997_2_gram6_run : box27997_2_gram4_right.bind (run row27997Orientation.signs 8 0x5091b19595b1b091b19595b1b19595b1) = box27997_2_gram6_run0 :=
  box27997_2_gram6_run0_eq

private def box27997_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram6_run0 0 0 3 11 (-63039195157743) false).map Grid.toRows)
private def box27997_2_gram6_left : Option (Grid 12) := box27997_2_gram6_leftRows.map Grid.ofRows
private theorem box27997_2_gram6_left_eq : splitChild? row27997Orientation.signs box27997_2_gram6_run0 0 0 3 11 (-63039195157743) false = box27997_2_gram6_left := by decide +kernel

private def box27997_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram6_run0 0 0 3 11 (-63039195157743) true).map Grid.toRows)
private def box27997_2_gram6_right : Option (Grid 12) := box27997_2_gram6_rightRows.map Grid.ofRows
private theorem box27997_2_gram6_right_eq : splitChild? row27997Orientation.signs box27997_2_gram6_run0 0 0 3 11 (-63039195157743) true = box27997_2_gram6_right := by decide +kernel

private def box27997_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram6_left.bind (run row27997Orientation.signs 3 0xb493b0835410))).map Grid.toRows)
private def box27997_2_gram7_run0 : Option (Grid 12) := box27997_2_gram7_run0Rows.map Grid.ofRows
private theorem box27997_2_gram7_run0_eq : (box27997_2_gram6_left.bind (run row27997Orientation.signs 3 0xb493b0835410)) = box27997_2_gram7_run0 := by decide +kernel

private theorem box27997_2_gram7_run : box27997_2_gram6_left.bind (run row27997Orientation.signs 3 0xb493b0835410) = box27997_2_gram7_run0 :=
  box27997_2_gram7_run0_eq

private def box27997_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram7_run0 0 0 1 11 (107985575277631) false).map Grid.toRows)
private def box27997_2_gram7_left : Option (Grid 12) := box27997_2_gram7_leftRows.map Grid.ofRows
private theorem box27997_2_gram7_left_eq : splitChild? row27997Orientation.signs box27997_2_gram7_run0 0 0 1 11 (107985575277631) false = box27997_2_gram7_left := by decide +kernel

private def box27997_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_2_gram7_run0 0 0 1 11 (107985575277631) true).map Grid.toRows)
private def box27997_2_gram7_right : Option (Grid 12) := box27997_2_gram7_rightRows.map Grid.ofRows
private theorem box27997_2_gram7_right_eq : splitChild? row27997Orientation.signs box27997_2_gram7_run0 0 0 1 11 (107985575277631) true = box27997_2_gram7_right := by decide +kernel

private def box27997_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram7_left.bind (run row27997Orientation.signs 29 0x975075a885a787a597647563706265b165915091854195b05490764063b460b487937593849397839083b04398b195b150b1b691b091b481b451))).map Grid.toRows)
private def box27997_2_gram8_run0 : Option (Grid 12) := box27997_2_gram8_run0Rows.map Grid.ofRows
private theorem box27997_2_gram8_run0_eq : (box27997_2_gram7_left.bind (run row27997Orientation.signs 29 0x975075a885a787a597647563706265b165915091854195b05490764063b460b487937593849397839083b04398b195b150b1b691b091b481b451)) = box27997_2_gram8_run0 := by decide +kernel

private theorem box27997_2_gram8_run : box27997_2_gram7_left.bind (run row27997Orientation.signs 29 0x975075a885a787a597647563706265b165915091854195b05490764063b460b487937593849397839083b04398b195b150b1b691b091b481b451) = box27997_2_gram8_run0 :=
  box27997_2_gram8_run0_eq

def box27997_2_gram8 : Tree 12 := .close 29 0x975075a885a787a597647563706265b165915091854195b05490764063b460b487937593849397839083b04398b195b150b1b691b091b481b451
private theorem box27997_2_gram8_checked : box27997_2_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27997_2_gram8_run (by decide +kernel)

private def box27997_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram7_right.bind (run row27997Orientation.signs 32 0xa6727642a691a291a9619261a651216042a760b4b493a67265b1b6916591a291b0916091a981a4819261b4519831943154b0a9b8a1b591b5b19595b150b1ba81b451b051))).map Grid.toRows)
private def box27997_2_gram9_run0 : Option (Grid 12) := box27997_2_gram9_run0Rows.map Grid.ofRows
private theorem box27997_2_gram9_run0_eq : (box27997_2_gram7_right.bind (run row27997Orientation.signs 32 0xa6727642a691a291a9619261a651216042a760b4b493a67265b1b6916591a291b0916091a981a4819261b4519831943154b0a9b8a1b591b5b19595b150b1ba81b451b051)) = box27997_2_gram9_run0 := by decide +kernel

private def box27997_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram9_run0.bind (run row27997Orientation.signs 2 0xa6727642))).map Grid.toRows)
private def box27997_2_gram9_run32 : Option (Grid 12) := box27997_2_gram9_run32Rows.map Grid.ofRows
private theorem box27997_2_gram9_run32_eq : (box27997_2_gram9_run0.bind (run row27997Orientation.signs 2 0xa6727642)) = box27997_2_gram9_run32 := by decide +kernel

private theorem box27997_2_gram9_run : box27997_2_gram7_right.bind (run row27997Orientation.signs 34 0xa6727642a691a291a9619261a651216042a760b4b493a67265b1b6916591a291b0916091a981a4819261b4519831943154b0a9b8a1b591b5b19595b150b1ba81b451b051) = box27997_2_gram9_run32 :=
  run_from_eq row27997Orientation.signs 32 2 0xa6727642a691a291a9619261a651216042a760b4b493a67265b1b6916591a291b0916091a981a4819261b4519831943154b0a9b8a1b591b5b19595b150b1ba81b451b051 box27997_2_gram9_run0_eq (box27997_2_gram9_run32_eq)

def box27997_2_gram9 : Tree 12 := .close 34 0xa6727642a691a291a9619261a651216042a760b4b493a67265b1b6916591a291b0916091a981a4819261b4519831943154b0a9b8a1b591b5b19595b150b1ba81b451b051
private theorem box27997_2_gram9_checked : box27997_2_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27997_2_gram9_run (by decide +kernel)

def box27997_2_gram7 : Tree 12 := .split 3 0xb493b0835410 1 11 (107985575277631) box27997_2_gram8 box27997_2_gram9
private theorem box27997_2_gram7_checked : box27997_2_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27997_2_gram7_run box27997_2_gram7_left_eq box27997_2_gram7_right_eq box27997_2_gram8_checked box27997_2_gram9_checked

private def box27997_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_2_gram6_right.bind (run row27997Orientation.signs 19 0x53b995b885b3854154b085b995b8b39898b3b053854154b085b9b39898b3b093b483b4515410))).map Grid.toRows)
private def box27997_2_gram10_run0 : Option (Grid 12) := box27997_2_gram10_run0Rows.map Grid.ofRows
private theorem box27997_2_gram10_run0_eq : (box27997_2_gram6_right.bind (run row27997Orientation.signs 19 0x53b995b885b3854154b085b995b8b39898b3b053854154b085b9b39898b3b093b483b4515410)) = box27997_2_gram10_run0 := by decide +kernel

private theorem box27997_2_gram10_run : box27997_2_gram6_right.bind (run row27997Orientation.signs 19 0x53b995b885b3854154b085b995b8b39898b3b053854154b085b9b39898b3b093b483b4515410) = box27997_2_gram10_run0 :=
  box27997_2_gram10_run0_eq

def box27997_2_gram10 : Tree 12 := .close 19 0x53b995b885b3854154b085b995b8b39898b3b053854154b085b9b39898b3b093b483b4515410
private theorem box27997_2_gram10_checked : box27997_2_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27997_2_gram10_run (by decide +kernel)

def box27997_2_gram6 : Tree 12 := .split 8 0x5091b19595b1b091b19595b1b19595b1 3 11 (-63039195157743) box27997_2_gram7 box27997_2_gram10
private theorem box27997_2_gram6_checked : box27997_2_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27997_2_gram6_run box27997_2_gram6_left_eq box27997_2_gram6_right_eq box27997_2_gram7_checked box27997_2_gram10_checked

def box27997_2_gram4 : Tree 12 := .split 0 0x0 1 11 (79295128895735) box27997_2_gram5 box27997_2_gram6
private theorem box27997_2_gram4_checked : box27997_2_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_2_gram4_run box27997_2_gram4_left_eq box27997_2_gram4_right_eq box27997_2_gram5_checked box27997_2_gram6_checked

def box27997_2_gram0 : Tree 12 := .split 11 0x6340b195976460927032926121607640869160918640 3 11 (-110324860391599) box27997_2_gram1 box27997_2_gram4
private theorem box27997_2_gram0_checked : box27997_2_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_2_start = true :=
  Tree.checkToFrom_split_eq box27997_2_gram0_run box27997_2_gram0_left_eq box27997_2_gram0_right_eq box27997_2_gram1_checked box27997_2_gram4_checked

def box27997_2 : CoherenceTree 12 := .box box27997_2_gram0

theorem box27997_2_checked : box27997_2.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27997_2_gram0)
    box27997_2_start_eq box27997_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
