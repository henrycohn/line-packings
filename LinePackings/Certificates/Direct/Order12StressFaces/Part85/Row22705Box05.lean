module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22705 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22705_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22705Pattern row22705Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22705_5_start : Option (Grid 12) := box22705_5_startRows.map Grid.ofRows
private theorem box22705_5_start_eq : (some (angleStart row22705Pattern row22705Cuts (206743370393976, 207112806300908))) = box22705_5_start := by decide +kernel

private def box22705_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_start.bind (run row22705Orientation.signs 19 0x537150317385b573215353718051503150212130321073852153537173516490439021303210))).map Grid.toRows)
private def box22705_5_gram0_run0 : Option (Grid 12) := box22705_5_gram0_run0Rows.map Grid.ofRows
private theorem box22705_5_gram0_run0_eq : (box22705_5_start.bind (run row22705Orientation.signs 19 0x537150317385b573215353718051503150212130321073852153537173516490439021303210)) = box22705_5_gram0_run0 := by decide +kernel

private theorem box22705_5_gram0_run : box22705_5_start.bind (run row22705Orientation.signs 19 0x537150317385b573215353718051503150212130321073852153537173516490439021303210) = box22705_5_gram0_run0 :=
  box22705_5_gram0_run0_eq

private def box22705_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram0_run0 0 0 4 8 (-119280411778071) false).map Grid.toRows)
private def box22705_5_gram0_left : Option (Grid 12) := box22705_5_gram0_leftRows.map Grid.ofRows
private theorem box22705_5_gram0_left_eq : splitChild? row22705Orientation.signs box22705_5_gram0_run0 0 0 4 8 (-119280411778071) false = box22705_5_gram0_left := by decide +kernel

private def box22705_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram0_run0 0 0 4 8 (-119280411778071) true).map Grid.toRows)
private def box22705_5_gram0_right : Option (Grid 12) := box22705_5_gram0_rightRows.map Grid.ofRows
private theorem box22705_5_gram0_right_eq : splitChild? row22705Orientation.signs box22705_5_gram0_run0 0 0 4 8 (-119280411778071) true = box22705_5_gram0_right := by decide +kernel

private def box22705_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram0_left.bind (run row22705Orientation.signs 21 0xb083b3a5b583b3a5b583213032104287b3a5b5832153827121303210b3a5215321303210215321303210))).map Grid.toRows)
private def box22705_5_gram1_run0 : Option (Grid 12) := box22705_5_gram1_run0Rows.map Grid.ofRows
private theorem box22705_5_gram1_run0_eq : (box22705_5_gram0_left.bind (run row22705Orientation.signs 21 0xb083b3a5b583b3a5b583213032104287b3a5b5832153827121303210b3a5215321303210215321303210)) = box22705_5_gram1_run0 := by decide +kernel

private theorem box22705_5_gram1_run : box22705_5_gram0_left.bind (run row22705Orientation.signs 21 0xb083b3a5b583b3a5b583213032104287b3a5b5832153827121303210b3a5215321303210215321303210) = box22705_5_gram1_run0 :=
  box22705_5_gram1_run0_eq

private def box22705_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram1_run0 0 0 3 4 (88178238328659) false).map Grid.toRows)
private def box22705_5_gram1_left : Option (Grid 12) := box22705_5_gram1_leftRows.map Grid.ofRows
private theorem box22705_5_gram1_left_eq : splitChild? row22705Orientation.signs box22705_5_gram1_run0 0 0 3 4 (88178238328659) false = box22705_5_gram1_left := by decide +kernel

private def box22705_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram1_run0 0 0 3 4 (88178238328659) true).map Grid.toRows)
private def box22705_5_gram1_right : Option (Grid 12) := box22705_5_gram1_rightRows.map Grid.ofRows
private theorem box22705_5_gram1_right_eq : splitChild? row22705Orientation.signs box22705_5_gram1_run0 0 0 3 4 (88178238328659) true = box22705_5_gram1_right := by decide +kernel

private def box22705_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram1_left.bind (run row22705Orientation.signs 32 0xb064b062604264b04260b2406420b4a842b760b4b264b064b08364b06490b460b340843080b9b7a842b760b4b264b064b0839853a73240519541503164b06490b960b940b340321080b9b4a842b77385a784b264b064b083a253215398439143904384514351405153416490b960b340b240b06454a3b043904354314031))).map Grid.toRows)
private def box22705_5_gram2_run0 : Option (Grid 12) := box22705_5_gram2_run0Rows.map Grid.ofRows
private theorem box22705_5_gram2_run0_eq : (box22705_5_gram1_left.bind (run row22705Orientation.signs 32 0xb064b062604264b04260b2406420b4a842b760b4b264b064b08364b06490b460b340843080b9b7a842b760b4b264b064b0839853a73240519541503164b06490b960b940b340321080b9b4a842b77385a784b264b064b083a253215398439143904384514351405153416490b960b340b240b06454a3b043904354314031)) = box22705_5_gram2_run0 := by decide +kernel

private def box22705_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram2_run0.bind (run row22705Orientation.signs 31 0xb064b062604264b04260b2406420b4a842b760b4b264b064b08364b06490b460b340843080b9b7a842b760b4b264b064b0839853a73240519541503164b0))).map Grid.toRows)
private def box22705_5_gram2_run32 : Option (Grid 12) := box22705_5_gram2_run32Rows.map Grid.ofRows
private theorem box22705_5_gram2_run32_eq : (box22705_5_gram2_run0.bind (run row22705Orientation.signs 31 0xb064b062604264b04260b2406420b4a842b760b4b264b064b08364b06490b460b340843080b9b7a842b760b4b264b064b0839853a73240519541503164b0)) = box22705_5_gram2_run32 := by decide +kernel

private theorem box22705_5_gram2_run : box22705_5_gram1_left.bind (run row22705Orientation.signs 63 0xb064b062604264b04260b2406420b4a842b760b4b264b064b08364b06490b460b340843080b9b7a842b760b4b264b064b0839853a73240519541503164b06490b960b940b340321080b9b4a842b77385a784b264b064b083a253215398439143904384514351405153416490b960b340b240b06454a3b043904354314031) = box22705_5_gram2_run32 :=
  run_from_eq row22705Orientation.signs 32 31 0xb064b062604264b04260b2406420b4a842b760b4b264b064b08364b06490b460b340843080b9b7a842b760b4b264b064b0839853a73240519541503164b06490b960b940b340321080b9b4a842b77385a784b264b064b083a253215398439143904384514351405153416490b960b340b240b06454a3b043904354314031 box22705_5_gram2_run0_eq (box22705_5_gram2_run32_eq)

def box22705_5_gram2 : Tree 12 := .close 63 0xb064b062604264b04260b2406420b4a842b760b4b264b064b08364b06490b460b340843080b9b7a842b760b4b264b064b0839853a73240519541503164b06490b960b940b340321080b9b4a842b77385a784b264b064b083a253215398439143904384514351405153416490b960b340b240b06454a3b043904354314031
private theorem box22705_5_gram2_checked : box22705_5_gram2.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box22705_5_gram2_run (by decide +kernel)

private def box22705_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram1_right.bind (run row22705Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22705_5_gram3_run0 : Option (Grid 12) := box22705_5_gram3_run0Rows.map Grid.ofRows
private theorem box22705_5_gram3_run0_eq : (box22705_5_gram1_right.bind (run row22705Orientation.signs 1 0x8043)) = box22705_5_gram3_run0 := by decide +kernel

private theorem box22705_5_gram3_run : box22705_5_gram1_right.bind (run row22705Orientation.signs 1 0x8043) = box22705_5_gram3_run0 :=
  box22705_5_gram3_run0_eq

def box22705_5_gram3 : Tree 12 := .close 1 0x8043
private theorem box22705_5_gram3_checked : box22705_5_gram3.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box22705_5_gram3_run (by decide +kernel)

def box22705_5_gram1 : Tree 12 := .split 21 0xb083b3a5b583b3a5b583213032104287b3a5b5832153827121303210b3a5215321303210215321303210 3 4 (88178238328659) box22705_5_gram2 box22705_5_gram3
private theorem box22705_5_gram1_checked : box22705_5_gram1.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22705_5_gram1_run box22705_5_gram1_left_eq box22705_5_gram1_right_eq box22705_5_gram2_checked box22705_5_gram3_checked

private def box22705_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram0_right.bind (run row22705Orientation.signs 21 0x43a221303210215321303210b083a253215321303210b3a5b58421532130321054a85487215321303210))).map Grid.toRows)
private def box22705_5_gram4_run0 : Option (Grid 12) := box22705_5_gram4_run0Rows.map Grid.ofRows
private theorem box22705_5_gram4_run0_eq : (box22705_5_gram0_right.bind (run row22705Orientation.signs 21 0x43a221303210215321303210b083a253215321303210b3a5b58421532130321054a85487215321303210)) = box22705_5_gram4_run0 := by decide +kernel

private theorem box22705_5_gram4_run : box22705_5_gram0_right.bind (run row22705Orientation.signs 21 0x43a221303210215321303210b083a253215321303210b3a5b58421532130321054a85487215321303210) = box22705_5_gram4_run0 :=
  box22705_5_gram4_run0_eq

private def box22705_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram4_run0 0 0 3 4 (113057485252095) false).map Grid.toRows)
private def box22705_5_gram4_left : Option (Grid 12) := box22705_5_gram4_leftRows.map Grid.ofRows
private theorem box22705_5_gram4_left_eq : splitChild? row22705Orientation.signs box22705_5_gram4_run0 0 0 3 4 (113057485252095) false = box22705_5_gram4_left := by decide +kernel

private def box22705_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram4_run0 0 0 3 4 (113057485252095) true).map Grid.toRows)
private def box22705_5_gram4_right : Option (Grid 12) := box22705_5_gram4_rightRows.map Grid.ofRows
private theorem box22705_5_gram4_right_eq : splitChild? row22705Orientation.signs box22705_5_gram4_run0 0 0 3 4 (113057485252095) true = box22705_5_gram4_right := by decide +kernel

private def box22705_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram4_left.bind (run row22705Orientation.signs 11 0xa051a175a784b0836490b340847580b4b06440515431))).map Grid.toRows)
private def box22705_5_gram5_run0 : Option (Grid 12) := box22705_5_gram5_run0Rows.map Grid.ofRows
private theorem box22705_5_gram5_run0_eq : (box22705_5_gram4_left.bind (run row22705Orientation.signs 11 0xa051a175a784b0836490b340847580b4b06440515431)) = box22705_5_gram5_run0 := by decide +kernel

private theorem box22705_5_gram5_run : box22705_5_gram4_left.bind (run row22705Orientation.signs 11 0xa051a175a784b0836490b340847580b4b06440515431) = box22705_5_gram5_run0 :=
  box22705_5_gram5_run0_eq

private def box22705_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram5_run0 0 0 3 4 (80529165802965) false).map Grid.toRows)
private def box22705_5_gram5_left : Option (Grid 12) := box22705_5_gram5_leftRows.map Grid.ofRows
private theorem box22705_5_gram5_left_eq : splitChild? row22705Orientation.signs box22705_5_gram5_run0 0 0 3 4 (80529165802965) false = box22705_5_gram5_left := by decide +kernel

private def box22705_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_5_gram5_run0 0 0 3 4 (80529165802965) true).map Grid.toRows)
private def box22705_5_gram5_right : Option (Grid 12) := box22705_5_gram5_rightRows.map Grid.ofRows
private theorem box22705_5_gram5_right_eq : splitChild? row22705Orientation.signs box22705_5_gram5_run0 0 0 3 4 (80529165802965) true = box22705_5_gram5_right := by decide +kernel

private def box22705_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram5_left.bind (run row22705Orientation.signs 27 0x312032b721b7b296b19392a0b960b940a940b7a8b4a87385847571a4a754a154a05454a39143b043a04390434351405153415431b340))).map Grid.toRows)
private def box22705_5_gram6_run0 : Option (Grid 12) := box22705_5_gram6_run0Rows.map Grid.ofRows
private theorem box22705_5_gram6_run0_eq : (box22705_5_gram5_left.bind (run row22705Orientation.signs 27 0x312032b721b7b296b19392a0b960b940a940b7a8b4a87385847571a4a754a154a05454a39143b043a04390434351405153415431b340)) = box22705_5_gram6_run0 := by decide +kernel

private theorem box22705_5_gram6_run : box22705_5_gram5_left.bind (run row22705Orientation.signs 27 0x312032b721b7b296b19392a0b960b940a940b7a8b4a87385847571a4a754a154a05454a39143b043a04390434351405153415431b340) = box22705_5_gram6_run0 :=
  box22705_5_gram6_run0_eq

def box22705_5_gram6 : Tree 12 := .close 27 0x312032b721b7b296b19392a0b960b940a940b7a8b4a87385847571a4a754a154a05454a39143b043a04390434351405153415431b340
private theorem box22705_5_gram6_checked : box22705_5_gram6.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box22705_5_gram6_run (by decide +kernel)

private def box22705_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram5_right.bind (run row22705Orientation.signs 17 0xa8b6a640864084baa6b886b4b46086bab083a0436490a640b340a0b880b4b0644031))).map Grid.toRows)
private def box22705_5_gram7_run0 : Option (Grid 12) := box22705_5_gram7_run0Rows.map Grid.ofRows
private theorem box22705_5_gram7_run0_eq : (box22705_5_gram5_right.bind (run row22705Orientation.signs 17 0xa8b6a640864084baa6b886b4b46086bab083a0436490a640b340a0b880b4b0644031)) = box22705_5_gram7_run0 := by decide +kernel

private theorem box22705_5_gram7_run : box22705_5_gram5_right.bind (run row22705Orientation.signs 17 0xa8b6a640864084baa6b886b4b46086bab083a0436490a640b340a0b880b4b0644031) = box22705_5_gram7_run0 :=
  box22705_5_gram7_run0_eq

def box22705_5_gram7 : Tree 12 := .close 17 0xa8b6a640864084baa6b886b4b46086bab083a0436490a640b340a0b880b4b0644031
private theorem box22705_5_gram7_checked : box22705_5_gram7.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box22705_5_gram7_run (by decide +kernel)

def box22705_5_gram5 : Tree 12 := .split 11 0xa051a175a784b0836490b340847580b4b06440515431 3 4 (80529165802965) box22705_5_gram6 box22705_5_gram7
private theorem box22705_5_gram5_checked : box22705_5_gram5.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box22705_5_gram5_run box22705_5_gram5_left_eq box22705_5_gram5_right_eq box22705_5_gram6_checked box22705_5_gram7_checked

private def box22705_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram4_right.bind (run row22705Orientation.signs 32 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8b7a842b7b29654a3b083a253a743b3a243a2b9409240a3b842b7b264b064b083b3a2649042b780b4b26440316490b240b7a8b06442a3a743a04343a242314031))).map Grid.toRows)
private def box22705_5_gram8_run0 : Option (Grid 12) := box22705_5_gram8_run0Rows.map Grid.ofRows
private theorem box22705_5_gram8_run0_eq : (box22705_5_gram4_right.bind (run row22705Orientation.signs 32 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8b7a842b7b29654a3b083a253a743b3a243a2b9409240a3b842b7b264b064b083b3a2649042b780b4b26440316490b240b7a8b06442a3a743a04343a242314031)) = box22705_5_gram8_run0 := by decide +kernel

private def box22705_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram8_run0.bind (run row22705Orientation.signs 32 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8))).map Grid.toRows)
private def box22705_5_gram8_run32 : Option (Grid 12) := box22705_5_gram8_run32Rows.map Grid.ofRows
private theorem box22705_5_gram8_run32_eq : (box22705_5_gram8_run0.bind (run row22705Orientation.signs 32 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8)) = box22705_5_gram8_run32 := by decide +kernel

private def box22705_5_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram8_run32.bind (run row22705Orientation.signs 32 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3))).map Grid.toRows)
private def box22705_5_gram8_run64 : Option (Grid 12) := box22705_5_gram8_run64Rows.map Grid.ofRows
private theorem box22705_5_gram8_run64_eq : (box22705_5_gram8_run32.bind (run row22705Orientation.signs 32 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3)) = box22705_5_gram8_run64 := by decide +kernel

private def box22705_5_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_5_gram8_run64.bind (run row22705Orientation.signs 26 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7))).map Grid.toRows)
private def box22705_5_gram8_run96 : Option (Grid 12) := box22705_5_gram8_run96Rows.map Grid.ofRows
private theorem box22705_5_gram8_run96_eq : (box22705_5_gram8_run64.bind (run row22705Orientation.signs 26 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7)) = box22705_5_gram8_run96 := by decide +kernel

private theorem box22705_5_gram8_run : box22705_5_gram4_right.bind (run row22705Orientation.signs 122 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8b7a842b7b29654a3b083a253a743b3a243a2b9409240a3b842b7b264b064b083b3a2649042b780b4b26440316490b240b7a8b06442a3a743a04343a242314031) = box22705_5_gram8_run96 :=
  run_from_eq row22705Orientation.signs 32 90 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8b7a842b7b29654a3b083a253a743b3a243a2b9409240a3b842b7b264b064b083b3a2649042b780b4b26440316490b240b7a8b06442a3a743a04343a242314031 box22705_5_gram8_run0_eq (run_from_eq row22705Orientation.signs 32 58 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8 box22705_5_gram8_run32_eq (run_from_eq row22705Orientation.signs 32 26 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3 box22705_5_gram8_run64_eq (box22705_5_gram8_run96_eq)))

def box22705_5_gram8 : Tree 12 := .close 122 0x70b676b460b470a4b064b08370b2b3a2b472b74276426042a73242314031432164b06490b460b24021303210a3b8b7a8b4a842b7b29660b4b064b083a253215373b2a0b284a2b3a2a0426042a732735153414231403164b06490b460b94092402130321082baa3b8b7a842b7b29660b4b06454a3b083a2532153a743b3a243a25341423140316490b940b240924021303210a3b8b7a842b7b296b06454a3b083a2532153a743b3a243a253414031b9409240a3b8b7a842b7b29654a3b083a253a743b3a243a2b9409240a3b842b7b264b064b083b3a2649042b780b4b26440316490b240b7a8b06442a3a743a04343a242314031
private theorem box22705_5_gram8_checked : box22705_5_gram8.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box22705_5_gram8_run (by decide +kernel)

def box22705_5_gram4 : Tree 12 := .split 21 0x43a221303210215321303210b083a253215321303210b3a5b58421532130321054a85487215321303210 3 4 (113057485252095) box22705_5_gram5 box22705_5_gram8
private theorem box22705_5_gram4_checked : box22705_5_gram4.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22705_5_gram4_run box22705_5_gram4_left_eq box22705_5_gram4_right_eq box22705_5_gram5_checked box22705_5_gram8_checked

def box22705_5_gram0 : Tree 12 := .split 19 0x537150317385b573215353718051503150212130321073852153537173516490439021303210 4 8 (-119280411778071) box22705_5_gram1 box22705_5_gram4
private theorem box22705_5_gram0_checked : box22705_5_gram0.checkToFrom row22705Orientation.signs (fun _ => false) box22705_5_start = true :=
  Tree.checkToFrom_split_eq box22705_5_gram0_run box22705_5_gram0_left_eq box22705_5_gram0_right_eq box22705_5_gram1_checked box22705_5_gram4_checked

def box22705_5 : CoherenceTree 12 := .box box22705_5_gram0

theorem box22705_5_checked : box22705_5.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22705Pattern) (s := row22705Orientation.signs) (cuts := row22705Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22705_5_gram0)
    box22705_5_start_eq box22705_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
