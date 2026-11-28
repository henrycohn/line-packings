module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

/-! # Gram checks for row 30493 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram119_right.bind (run row30493Orientation.signs 10 0x8762756276327650312086532153635270325032))).map Grid.toRows)
private def box30493_14_gram135_run0 : Option (Grid 12) := box30493_14_gram135_run0Rows.map Grid.ofRows
private theorem box30493_14_gram135_run0_eq : (box30493_14_gram119_right.bind (run row30493Orientation.signs 10 0x8762756276327650312086532153635270325032)) = box30493_14_gram135_run0 := by decide +kernel

private theorem box30493_14_gram135_run : box30493_14_gram119_right.bind (run row30493Orientation.signs 10 0x8762756276327650312086532153635270325032) = box30493_14_gram135_run0 :=
  box30493_14_gram135_run0_eq

private def box30493_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram135_run0 0 0 3 5 (-90842788956266) false).map Grid.toRows)
private def box30493_14_gram135_left : Option (Grid 12) := box30493_14_gram135_leftRows.map Grid.ofRows
private theorem box30493_14_gram135_left_eq : splitChild? row30493Orientation.signs box30493_14_gram135_run0 0 0 3 5 (-90842788956266) false = box30493_14_gram135_left := by decide +kernel

private def box30493_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram135_run0 0 0 3 5 (-90842788956266) true).map Grid.toRows)
private def box30493_14_gram135_right : Option (Grid 12) := box30493_14_gram135_rightRows.map Grid.ofRows
private theorem box30493_14_gram135_right_eq : splitChild? row30493Orientation.signs box30493_14_gram135_run0 0 0 3 5 (-90842788956266) true = box30493_14_gram135_right := by decide +kernel

private def box30493_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram135_left.bind (run row30493Orientation.signs 24 0x549743924031745054977430425343924231403143104392503250614231312097839853875361532153635295327532))).map Grid.toRows)
private def box30493_14_gram136_run0 : Option (Grid 12) := box30493_14_gram136_run0Rows.map Grid.ofRows
private theorem box30493_14_gram136_run0_eq : (box30493_14_gram135_left.bind (run row30493Orientation.signs 24 0x549743924031745054977430425343924231403143104392503250614231312097839853875361532153635295327532)) = box30493_14_gram136_run0 := by decide +kernel

private theorem box30493_14_gram136_run : box30493_14_gram135_left.bind (run row30493Orientation.signs 24 0x549743924031745054977430425343924231403143104392503250614231312097839853875361532153635295327532) = box30493_14_gram136_run0 :=
  box30493_14_gram136_run0_eq

private def box30493_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram136_run0 0 0 2 3 (97424853887076) false).map Grid.toRows)
private def box30493_14_gram136_left : Option (Grid 12) := box30493_14_gram136_leftRows.map Grid.ofRows
private theorem box30493_14_gram136_left_eq : splitChild? row30493Orientation.signs box30493_14_gram136_run0 0 0 2 3 (97424853887076) false = box30493_14_gram136_left := by decide +kernel

private def box30493_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram136_run0 0 0 2 3 (97424853887076) true).map Grid.toRows)
private def box30493_14_gram136_right : Option (Grid 12) := box30493_14_gram136_rightRows.map Grid.ofRows
private theorem box30493_14_gram136_right_eq : splitChild? row30493Orientation.signs box30493_14_gram136_run0 0 0 2 3 (97424853887076) true = box30493_14_gram136_right := by decide +kernel

private def box30493_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram136_left.bind (run row30493Orientation.signs 32 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0b860b560a041a0b8a085b075a5b3a2b3a1b3a083b153b860b560b160a3b8b375b075b280b860b5608650b0758073875386538253615363526052753270325032))).map Grid.toRows)
private def box30493_14_gram137_run0 : Option (Grid 12) := box30493_14_gram137_run0Rows.map Grid.ofRows
private theorem box30493_14_gram137_run0_eq : (box30493_14_gram136_left.bind (run row30493Orientation.signs 32 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0b860b560a041a0b8a085b075a5b3a2b3a1b3a083b153b860b560b160a3b8b375b075b280b860b5608650b0758073875386538253615363526052753270325032)) = box30493_14_gram137_run0 := by decide +kernel

private def box30493_14_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram137_run0.bind (run row30493Orientation.signs 32 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0))).map Grid.toRows)
private def box30493_14_gram137_run32 : Option (Grid 12) := box30493_14_gram137_run32Rows.map Grid.ofRows
private theorem box30493_14_gram137_run32_eq : (box30493_14_gram137_run0.bind (run row30493Orientation.signs 32 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0)) = box30493_14_gram137_run32 := by decide +kernel

private def box30493_14_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram137_run32.bind (run row30493Orientation.signs 9 0x321021a881a631a6a386a286a18621866385))).map Grid.toRows)
private def box30493_14_gram137_run64 : Option (Grid 12) := box30493_14_gram137_run64Rows.map Grid.ofRows
private theorem box30493_14_gram137_run64_eq : (box30493_14_gram137_run32.bind (run row30493Orientation.signs 9 0x321021a881a631a6a386a286a18621866385)) = box30493_14_gram137_run64 := by decide +kernel

private theorem box30493_14_gram137_run : box30493_14_gram136_left.bind (run row30493Orientation.signs 73 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0b860b560a041a0b8a085b075a5b3a2b3a1b3a083b153b860b560b160a3b8b375b075b280b860b5608650b0758073875386538253615363526052753270325032) = box30493_14_gram137_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0b860b560a041a0b8a085b075a5b3a2b3a1b3a083b153b860b560b160a3b8b375b075b280b860b5608650b0758073875386538253615363526052753270325032 box30493_14_gram137_run0_eq (run_from_eq row30493Orientation.signs 32 9 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0 box30493_14_gram137_run32_eq (box30493_14_gram137_run64_eq))

def box30493_14_gram137 : Tree 12 := .close 73 0x321021a881a631a6a386a286a18621866385618582658653a6b086b0b8a0a680a280b8608160a0b8b0a881a66385b075a061a6b086b0b8a0b860b560a1608160b0a8a086a061a6b0a0b8b075a061a6b0b8a0b860b560a041a0b8a085b075a5b3a2b3a1b3a083b153b860b560b160a3b8b375b075b280b860b5608650b0758073875386538253615363526052753270325032
private theorem box30493_14_gram137_checked : box30493_14_gram137.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram136_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram137_run (by decide +kernel)

private def box30493_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram136_right.bind (run row30493Orientation.signs 32 0x65216180218081baa1b8b8a0b860b160b0a8b075b1a4a041b860b560b075a184b5608160865084bab475b07581738073875374538253615343926072756276324231b860b56086507450712031205497b075978382738073875321534392607263529832763295327532703250324231403174503120))).map Grid.toRows)
private def box30493_14_gram138_run0 : Option (Grid 12) := box30493_14_gram138_run0Rows.map Grid.ofRows
private theorem box30493_14_gram138_run0_eq : (box30493_14_gram136_right.bind (run row30493Orientation.signs 32 0x65216180218081baa1b8b8a0b860b160b0a8b075b1a4a041b860b560b075a184b5608160865084bab475b07581738073875374538253615343926072756276324231b860b56086507450712031205497b075978382738073875321534392607263529832763295327532703250324231403174503120)) = box30493_14_gram138_run0 := by decide +kernel

private def box30493_14_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram138_run0.bind (run row30493Orientation.signs 27 0x65216180218081baa1b8b8a0b860b160b0a8b075b1a4a041b860b560b075a184b5608160865084bab475b07581738073875374538253))).map Grid.toRows)
private def box30493_14_gram138_run32 : Option (Grid 12) := box30493_14_gram138_run32Rows.map Grid.ofRows
private theorem box30493_14_gram138_run32_eq : (box30493_14_gram138_run0.bind (run row30493Orientation.signs 27 0x65216180218081baa1b8b8a0b860b160b0a8b075b1a4a041b860b560b075a184b5608160865084bab475b07581738073875374538253)) = box30493_14_gram138_run32 := by decide +kernel

private theorem box30493_14_gram138_run : box30493_14_gram136_right.bind (run row30493Orientation.signs 59 0x65216180218081baa1b8b8a0b860b160b0a8b075b1a4a041b860b560b075a184b5608160865084bab475b07581738073875374538253615343926072756276324231b860b56086507450712031205497b075978382738073875321534392607263529832763295327532703250324231403174503120) = box30493_14_gram138_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0x65216180218081baa1b8b8a0b860b160b0a8b075b1a4a041b860b560b075a184b5608160865084bab475b07581738073875374538253615343926072756276324231b860b56086507450712031205497b075978382738073875321534392607263529832763295327532703250324231403174503120 box30493_14_gram138_run0_eq (box30493_14_gram138_run32_eq)

def box30493_14_gram138 : Tree 12 := .close 59 0x65216180218081baa1b8b8a0b860b160b0a8b075b1a4a041b860b560b075a184b5608160865084bab475b07581738073875374538253615343926072756276324231b860b56086507450712031205497b075978382738073875321534392607263529832763295327532703250324231403174503120
private theorem box30493_14_gram138_checked : box30493_14_gram138.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram136_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram138_run (by decide +kernel)

def box30493_14_gram136 : Tree 12 := .split 24 0x549743924031745054977430425343924231403143104392503250614231312097839853875361532153635295327532 2 3 (97424853887076) box30493_14_gram137 box30493_14_gram138
private theorem box30493_14_gram136_checked : box30493_14_gram136.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram135_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram136_run box30493_14_gram136_left_eq box30493_14_gram136_right_eq box30493_14_gram137_checked box30493_14_gram138_checked

private theorem box30493_14_gram139_run : box30493_14_gram135_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram135_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram135_right

private def box30493_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram135_right 0 0 2 3 (97424853887076) false).map Grid.toRows)
private def box30493_14_gram139_left : Option (Grid 12) := box30493_14_gram139_leftRows.map Grid.ofRows
private theorem box30493_14_gram139_left_eq : splitChild? row30493Orientation.signs box30493_14_gram135_right 0 0 2 3 (97424853887076) false = box30493_14_gram139_left := by decide +kernel

private def box30493_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram135_right 0 0 2 3 (97424853887076) true).map Grid.toRows)
private def box30493_14_gram139_right : Option (Grid 12) := box30493_14_gram139_rightRows.map Grid.ofRows
private theorem box30493_14_gram139_right_eq : splitChild? row30493Orientation.signs box30493_14_gram135_right 0 0 2 3 (97424853887076) true = box30493_14_gram139_right := by decide +kernel

private def box30493_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram139_left.bind (run row30493Orientation.signs 32 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b8b375b175b07543924231b860b560215071203120b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_14_gram140_run0 : Option (Grid 12) := box30493_14_gram140_run0Rows.map Grid.ofRows
private theorem box30493_14_gram140_run0_eq : (box30493_14_gram139_left.bind (run row30493Orientation.signs 32 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b8b375b175b07543924231b860b560215071203120b07580738753865363526052753270325032)) = box30493_14_gram140_run0 := by decide +kernel

private def box30493_14_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram140_run0.bind (run row30493Orientation.signs 32 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860))).map Grid.toRows)
private def box30493_14_gram140_run32 : Option (Grid 12) := box30493_14_gram140_run32Rows.map Grid.ofRows
private theorem box30493_14_gram140_run32_eq : (box30493_14_gram140_run0.bind (run row30493Orientation.signs 32 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860)) = box30493_14_gram140_run32 := by decide +kernel

private def box30493_14_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram140_run32.bind (run row30493Orientation.signs 32 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0))).map Grid.toRows)
private def box30493_14_gram140_run64 : Option (Grid 12) := box30493_14_gram140_run64Rows.map Grid.ofRows
private theorem box30493_14_gram140_run64_eq : (box30493_14_gram140_run32.bind (run row30493Orientation.signs 32 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0)) = box30493_14_gram140_run64 := by decide +kernel

private def box30493_14_gram140_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram140_run64.bind (run row30493Orientation.signs 17 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8))).map Grid.toRows)
private def box30493_14_gram140_run96 : Option (Grid 12) := box30493_14_gram140_run96Rows.map Grid.ofRows
private theorem box30493_14_gram140_run96_eq : (box30493_14_gram140_run64.bind (run row30493Orientation.signs 17 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8)) = box30493_14_gram140_run96 := by decide +kernel

private theorem box30493_14_gram140_run : box30493_14_gram139_left.bind (run row30493Orientation.signs 113 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b8b375b175b07543924231b860b560215071203120b07580738753865363526052753270325032) = box30493_14_gram140_run96 :=
  run_from_eq row30493Orientation.signs 32 81 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b8b375b175b07543924231b860b560215071203120b07580738753865363526052753270325032 box30493_14_gram140_run0_eq (run_from_eq row30493Orientation.signs 32 49 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860 box30493_14_gram140_run32_eq (run_from_eq row30493Orientation.signs 32 17 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0 box30493_14_gram140_run64_eq (box30493_14_gram140_run96_eq)))

private def box30493_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram140_run96 0 0 3 5 (-88021678651832) false).map Grid.toRows)
private def box30493_14_gram140_left : Option (Grid 12) := box30493_14_gram140_leftRows.map Grid.ofRows
private theorem box30493_14_gram140_left_eq : splitChild? row30493Orientation.signs box30493_14_gram140_run96 0 0 3 5 (-88021678651832) false = box30493_14_gram140_left := by decide +kernel

private def box30493_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram140_run96 0 0 3 5 (-88021678651832) true).map Grid.toRows)
private def box30493_14_gram140_right : Option (Grid 12) := box30493_14_gram140_rightRows.map Grid.ofRows
private theorem box30493_14_gram140_right_eq : splitChild? row30493Orientation.signs box30493_14_gram140_run96 0 0 3 5 (-88021678651832) true = box30493_14_gram140_right := by decide +kernel

private def box30493_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram140_left.bind (run row30493Orientation.signs 25 0x80a68653a061a6b061a0a680b0a8a08663856185b07581738073875386536352605275325032a061a6b086b0b8a0b860b560))).map Grid.toRows)
private def box30493_14_gram141_run0 : Option (Grid 12) := box30493_14_gram141_run0Rows.map Grid.ofRows
private theorem box30493_14_gram141_run0_eq : (box30493_14_gram140_left.bind (run row30493Orientation.signs 25 0x80a68653a061a6b061a0a680b0a8a08663856185b07581738073875386536352605275325032a061a6b086b0b8a0b860b560)) = box30493_14_gram141_run0 := by decide +kernel

private theorem box30493_14_gram141_run : box30493_14_gram140_left.bind (run row30493Orientation.signs 25 0x80a68653a061a6b061a0a680b0a8a08663856185b07581738073875386536352605275325032a061a6b086b0b8a0b860b560) = box30493_14_gram141_run0 :=
  box30493_14_gram141_run0_eq

def box30493_14_gram141 : Tree 12 := .close 25 0x80a68653a061a6b061a0a680b0a8a08663856185b07581738073875386536352605275325032a061a6b086b0b8a0b860b560
private theorem box30493_14_gram141_checked : box30493_14_gram141.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram141_run (by decide +kernel)

private def box30493_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram140_right.bind (run row30493Orientation.signs 22 0x80bab075a051b860b560b0a8a5b7b0758073875386536352605275325032a061a751a6b0a580b860b560a160))).map Grid.toRows)
private def box30493_14_gram142_run0 : Option (Grid 12) := box30493_14_gram142_run0Rows.map Grid.ofRows
private theorem box30493_14_gram142_run0_eq : (box30493_14_gram140_right.bind (run row30493Orientation.signs 22 0x80bab075a051b860b560b0a8a5b7b0758073875386536352605275325032a061a751a6b0a580b860b560a160)) = box30493_14_gram142_run0 := by decide +kernel

private theorem box30493_14_gram142_run : box30493_14_gram140_right.bind (run row30493Orientation.signs 22 0x80bab075a051b860b560b0a8a5b7b0758073875386536352605275325032a061a751a6b0a580b860b560a160) = box30493_14_gram142_run0 :=
  box30493_14_gram142_run0_eq

def box30493_14_gram142 : Tree 12 := .close 22 0x80bab075a051b860b560b0a8a5b7b0758073875386536352605275325032a061a751a6b0a580b860b560a160
private theorem box30493_14_gram142_checked : box30493_14_gram142.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram142_run (by decide +kernel)

def box30493_14_gram140 : Tree 12 := .split 113 0xa7b8a0b8b0a8a5b76185b075a061a751a6b086b0b8a0b860b560a16081baa7b8a0b8b0a8a5b76185b175b075a061a751a6b086b0b8a0a580b860b560a16081baa0b8b0a8a5b7b175b075a061a6b0b8a0b860b560a160a7b8a0b8b0a8a061a6b0b8a0a780b860a0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a750a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b8b375b175b07543924231b860b560215071203120b07580738753865363526052753270325032 3 5 (-88021678651832) box30493_14_gram141 box30493_14_gram142
private theorem box30493_14_gram140_checked : box30493_14_gram140.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram140_run box30493_14_gram140_left_eq box30493_14_gram140_right_eq box30493_14_gram141_checked box30493_14_gram142_checked

private def box30493_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram139_right.bind (run row30493Orientation.signs 32 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031b860b560a085b375b075a5b3a1b3a083b153b560b1603120a3b8b375b075439260727632b860b5602150b0758073875386534253215363526052753270325032))).map Grid.toRows)
private def box30493_14_gram143_run0 : Option (Grid 12) := box30493_14_gram143_run0Rows.map Grid.ofRows
private theorem box30493_14_gram143_run0_eq : (box30493_14_gram139_right.bind (run row30493Orientation.signs 32 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031b860b560a085b375b075a5b3a1b3a083b153b560b1603120a3b8b375b075439260727632b860b5602150b0758073875386534253215363526052753270325032)) = box30493_14_gram143_run0 := by decide +kernel

private def box30493_14_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram143_run0.bind (run row30493Orientation.signs 32 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031))).map Grid.toRows)
private def box30493_14_gram143_run32 : Option (Grid 12) := box30493_14_gram143_run32Rows.map Grid.ofRows
private theorem box30493_14_gram143_run32_eq : (box30493_14_gram143_run0.bind (run row30493Orientation.signs 32 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031)) = box30493_14_gram143_run32 := by decide +kernel

private def box30493_14_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram143_run32.bind (run row30493Orientation.signs 7 0x821081ba80ba21a881a6a286a186))).map Grid.toRows)
private def box30493_14_gram143_run64 : Option (Grid 12) := box30493_14_gram143_run64Rows.map Grid.ofRows
private theorem box30493_14_gram143_run64_eq : (box30493_14_gram143_run32.bind (run row30493Orientation.signs 7 0x821081ba80ba21a881a6a286a186)) = box30493_14_gram143_run64 := by decide +kernel

private theorem box30493_14_gram143_run : box30493_14_gram139_right.bind (run row30493Orientation.signs 71 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031b860b560a085b375b075a5b3a1b3a083b153b560b1603120a3b8b375b075439260727632b860b5602150b0758073875386534253215363526052753270325032) = box30493_14_gram143_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031b860b560a085b375b075a5b3a1b3a083b153b560b1603120a3b8b375b075439260727632b860b5602150b0758073875386534253215363526052753270325032 box30493_14_gram143_run0_eq (run_from_eq row30493Orientation.signs 32 7 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031 box30493_14_gram143_run32_eq (box30493_14_gram143_run64_eq))

def box30493_14_gram143 : Tree 12 := .close 71 0x821081ba80ba21a881a6a286a186618582658173a061a6b086b0b8a0a680a280b860b1607120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0b860a0b8b075b8536153a0414031b860b560a085b375b075a5b3a1b3a083b153b560b1603120a3b8b375b075439260727632b860b5602150b0758073875386534253215363526052753270325032
private theorem box30493_14_gram143_checked : box30493_14_gram143.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram143_run (by decide +kernel)

def box30493_14_gram139 : Tree 12 := .split 0 0x0 2 3 (97424853887076) box30493_14_gram140 box30493_14_gram143
private theorem box30493_14_gram139_checked : box30493_14_gram139.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram135_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram139_run box30493_14_gram139_left_eq box30493_14_gram139_right_eq box30493_14_gram140_checked box30493_14_gram143_checked

def box30493_14_gram135 : Tree 12 := .split 10 0x8762756276327650312086532153635270325032 3 5 (-90842788956266) box30493_14_gram136 box30493_14_gram139
theorem box30493_14_gram135_checked : box30493_14_gram135.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram119_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram135_run box30493_14_gram135_left_eq box30493_14_gram135_right_eq box30493_14_gram136_checked box30493_14_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
