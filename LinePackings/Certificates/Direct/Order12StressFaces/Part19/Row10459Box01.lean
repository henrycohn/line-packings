module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10459_1_start : Option (Grid 12) := box10459_1_startRows.map Grid.ofRows
private theorem box10459_1_start_eq : (some (angleStart row10459Pattern row10459Cuts (204157319045446, 204526754952379))) = box10459_1_start := by decide +kernel

private def box10459_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270))).map Grid.toRows)
private def box10459_1_gram0_run0 : Option (Grid 12) := box10459_1_gram0_run0Rows.map Grid.ofRows
private theorem box10459_1_gram0_run0_eq : (box10459_1_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270)) = box10459_1_gram0_run0 := by decide +kernel

private theorem box10459_1_gram0_run : box10459_1_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270) = box10459_1_gram0_run0 :=
  box10459_1_gram0_run0_eq

private def box10459_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram0_run0 0 0 4 7 (-115689487621962) false).map Grid.toRows)
private def box10459_1_gram0_left : Option (Grid 12) := box10459_1_gram0_leftRows.map Grid.ofRows
private theorem box10459_1_gram0_left_eq : splitChild? row10459Orientation.signs box10459_1_gram0_run0 0 0 4 7 (-115689487621962) false = box10459_1_gram0_left := by decide +kernel

private def box10459_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram0_run0 0 0 4 7 (-115689487621962) true).map Grid.toRows)
private def box10459_1_gram0_right : Option (Grid 12) := box10459_1_gram0_rightRows.map Grid.ofRows
private theorem box10459_1_gram0_right_eq : splitChild? row10459Orientation.signs box10459_1_gram0_run0 0 0 4 7 (-115689487621962) true = box10459_1_gram0_right := by decide +kernel

private def box10459_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_1_gram1_run0 : Option (Grid 12) := box10459_1_gram1_run0Rows.map Grid.ofRows
private theorem box10459_1_gram1_run0_eq : (box10459_1_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_1_gram1_run0 := by decide +kernel

private theorem box10459_1_gram1_run : box10459_1_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_1_gram1_run0 :=
  box10459_1_gram1_run0_eq

def box10459_1_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_1_gram1_checked : box10459_1_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_1_gram1_run (by decide +kernel)

private def box10459_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram0_right.bind (run row10459Orientation.signs 25 0xa0414310a197a97440314380431074954031431054a7749540314380431054a7749540314380431040314380431040314380))).map Grid.toRows)
private def box10459_1_gram2_run0 : Option (Grid 12) := box10459_1_gram2_run0Rows.map Grid.ofRows
private theorem box10459_1_gram2_run0_eq : (box10459_1_gram0_right.bind (run row10459Orientation.signs 25 0xa0414310a197a97440314380431074954031431054a7749540314380431054a7749540314380431040314380431040314380)) = box10459_1_gram2_run0 := by decide +kernel

private theorem box10459_1_gram2_run : box10459_1_gram0_right.bind (run row10459Orientation.signs 25 0xa0414310a197a97440314380431074954031431054a7749540314380431054a7749540314380431040314380431040314380) = box10459_1_gram2_run0 :=
  box10459_1_gram2_run0_eq

private def box10459_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram2_run0 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10459_1_gram2_left : Option (Grid 12) := box10459_1_gram2_leftRows.map Grid.ofRows
private theorem box10459_1_gram2_left_eq : splitChild? row10459Orientation.signs box10459_1_gram2_run0 0 0 3 4 (88418218383896) false = box10459_1_gram2_left := by decide +kernel

private def box10459_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram2_run0 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10459_1_gram2_right : Option (Grid 12) := box10459_1_gram2_rightRows.map Grid.ofRows
private theorem box10459_1_gram2_right_eq : splitChild? row10459Orientation.signs box10459_1_gram2_run0 0 0 3 4 (88418218383896) true = box10459_1_gram2_right := by decide +kernel

private def box10459_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram2_left.bind (run row10459Orientation.signs 9 0x4210b0a8b184b4a3a043a041a18381434031))).map Grid.toRows)
private def box10459_1_gram3_run0 : Option (Grid 12) := box10459_1_gram3_run0Rows.map Grid.ofRows
private theorem box10459_1_gram3_run0_eq : (box10459_1_gram2_left.bind (run row10459Orientation.signs 9 0x4210b0a8b184b4a3a043a041a18381434031)) = box10459_1_gram3_run0 := by decide +kernel

private theorem box10459_1_gram3_run : box10459_1_gram2_left.bind (run row10459Orientation.signs 9 0x4210b0a8b184b4a3a043a041a18381434031) = box10459_1_gram3_run0 :=
  box10459_1_gram3_run0_eq

private def box10459_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram3_run0 0 0 4 7 (-76686952312163) false).map Grid.toRows)
private def box10459_1_gram3_left : Option (Grid 12) := box10459_1_gram3_leftRows.map Grid.ofRows
private theorem box10459_1_gram3_left_eq : splitChild? row10459Orientation.signs box10459_1_gram3_run0 0 0 4 7 (-76686952312163) false = box10459_1_gram3_left := by decide +kernel

private def box10459_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram3_run0 0 0 4 7 (-76686952312163) true).map Grid.toRows)
private def box10459_1_gram3_right : Option (Grid 12) := box10459_1_gram3_rightRows.map Grid.ofRows
private theorem box10459_1_gram3_right_eq : splitChild? row10459Orientation.signs box10459_1_gram3_run0 0 0 4 7 (-76686952312163) true = box10459_1_gram3_right := by decide +kernel

private def box10459_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7))).map Grid.toRows)
private def box10459_1_gram4_run0 : Option (Grid 12) := box10459_1_gram4_run0Rows.map Grid.ofRows
private theorem box10459_1_gram4_run0_eq : (box10459_1_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7)) = box10459_1_gram4_run0 := by decide +kernel

private theorem box10459_1_gram4_run : box10459_1_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7) = box10459_1_gram4_run0 :=
  box10459_1_gram4_run0_eq

private def box10459_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram4_run0 0 0 3 4 (65740532698851) false).map Grid.toRows)
private def box10459_1_gram4_left : Option (Grid 12) := box10459_1_gram4_leftRows.map Grid.ofRows
private theorem box10459_1_gram4_left_eq : splitChild? row10459Orientation.signs box10459_1_gram4_run0 0 0 3 4 (65740532698851) false = box10459_1_gram4_left := by decide +kernel

private def box10459_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_1_gram4_run0 0 0 3 4 (65740532698851) true).map Grid.toRows)
private def box10459_1_gram4_right : Option (Grid 12) := box10459_1_gram4_rightRows.map Grid.ofRows
private theorem box10459_1_gram4_right_eq : splitChild? row10459Orientation.signs box10459_1_gram4_run0 0 0 3 4 (65740532698851) true = box10459_1_gram4_right := by decide +kernel

private def box10459_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram4_left.bind (run row10459Orientation.signs 14 0x40b8b052b2712170b740b184b0845074b4a370834083874380437043))).map Grid.toRows)
private def box10459_1_gram5_run0 : Option (Grid 12) := box10459_1_gram5_run0Rows.map Grid.ofRows
private theorem box10459_1_gram5_run0_eq : (box10459_1_gram4_left.bind (run row10459Orientation.signs 14 0x40b8b052b2712170b740b184b0845074b4a370834083874380437043)) = box10459_1_gram5_run0 := by decide +kernel

private theorem box10459_1_gram5_run : box10459_1_gram4_left.bind (run row10459Orientation.signs 14 0x40b8b052b2712170b740b184b0845074b4a370834083874380437043) = box10459_1_gram5_run0 :=
  box10459_1_gram5_run0_eq

def box10459_1_gram5 : Tree 12 := .close 14 0x40b8b052b2712170b740b184b0845074b4a370834083874380437043
private theorem box10459_1_gram5_checked : box10459_1_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_1_gram5_run (by decide +kernel)

private def box10459_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram4_right.bind (run row10459Orientation.signs 32 0x428082baa2b8b2a882b5a254a2b3b2a342834231854082403240213042a5a2b3504242313240213042a54231a280324021304296927682b5b2a376929271823142313240a25482544231421021303240421085402130b3a85043a840324042105374a04380434031))).map Grid.toRows)
private def box10459_1_gram6_run0 : Option (Grid 12) := box10459_1_gram6_run0Rows.map Grid.ofRows
private theorem box10459_1_gram6_run0_eq : (box10459_1_gram4_right.bind (run row10459Orientation.signs 32 0x428082baa2b8b2a882b5a254a2b3b2a342834231854082403240213042a5a2b3504242313240213042a54231a280324021304296927682b5b2a376929271823142313240a25482544231421021303240421085402130b3a85043a840324042105374a04380434031)) = box10459_1_gram6_run0 := by decide +kernel

private def box10459_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram6_run0.bind (run row10459Orientation.signs 20 0x428082baa2b8b2a882b5a254a2b3b2a342834231854082403240213042a5a2b35042423132402130))).map Grid.toRows)
private def box10459_1_gram6_run32 : Option (Grid 12) := box10459_1_gram6_run32Rows.map Grid.ofRows
private theorem box10459_1_gram6_run32_eq : (box10459_1_gram6_run0.bind (run row10459Orientation.signs 20 0x428082baa2b8b2a882b5a254a2b3b2a342834231854082403240213042a5a2b35042423132402130)) = box10459_1_gram6_run32 := by decide +kernel

private theorem box10459_1_gram6_run : box10459_1_gram4_right.bind (run row10459Orientation.signs 52 0x428082baa2b8b2a882b5a254a2b3b2a342834231854082403240213042a5a2b3504242313240213042a54231a280324021304296927682b5b2a376929271823142313240a25482544231421021303240421085402130b3a85043a840324042105374a04380434031) = box10459_1_gram6_run32 :=
  run_from_eq row10459Orientation.signs 32 20 0x428082baa2b8b2a882b5a254a2b3b2a342834231854082403240213042a5a2b3504242313240213042a54231a280324021304296927682b5b2a376929271823142313240a25482544231421021303240421085402130b3a85043a840324042105374a04380434031 box10459_1_gram6_run0_eq (box10459_1_gram6_run32_eq)

def box10459_1_gram6 : Tree 12 := .close 52 0x428082baa2b8b2a882b5a254a2b3b2a342834231854082403240213042a5a2b3504242313240213042a54231a280324021304296927682b5b2a376929271823142313240a25482544231421021303240421085402130b3a85043a840324042105374a04380434031
private theorem box10459_1_gram6_checked : box10459_1_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box10459_1_gram6_run (by decide +kernel)

def box10459_1_gram4 : Tree 12 := .split 2 0x705454a7 3 4 (65740532698851) box10459_1_gram5 box10459_1_gram6
private theorem box10459_1_gram4_checked : box10459_1_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_1_gram4_run box10459_1_gram4_left_eq box10459_1_gram4_right_eq box10459_1_gram5_checked box10459_1_gram6_checked

private def box10459_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram3_right.bind (run row10459Orientation.signs 16 0x40b8b453b0524031b2a0438053745074a254b052b27142712170549750747043))).map Grid.toRows)
private def box10459_1_gram7_run0 : Option (Grid 12) := box10459_1_gram7_run0Rows.map Grid.ofRows
private theorem box10459_1_gram7_run0_eq : (box10459_1_gram3_right.bind (run row10459Orientation.signs 16 0x40b8b453b0524031b2a0438053745074a254b052b27142712170549750747043)) = box10459_1_gram7_run0 := by decide +kernel

private theorem box10459_1_gram7_run : box10459_1_gram3_right.bind (run row10459Orientation.signs 16 0x40b8b453b0524031b2a0438053745074a254b052b27142712170549750747043) = box10459_1_gram7_run0 :=
  box10459_1_gram7_run0_eq

def box10459_1_gram7 : Tree 12 := .close 16 0x40b8b453b0524031b2a0438053745074a254b052b27142712170549750747043
private theorem box10459_1_gram7_checked : box10459_1_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box10459_1_gram7_run (by decide +kernel)

def box10459_1_gram3 : Tree 12 := .split 9 0x4210b0a8b184b4a3a043a041a18381434031 4 7 (-76686952312163) box10459_1_gram4 box10459_1_gram7
private theorem box10459_1_gram3_checked : box10459_1_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_1_gram3_run box10459_1_gram3_left_eq box10459_1_gram3_right_eq box10459_1_gram4_checked box10459_1_gram7_checked

private def box10459_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram2_right.bind (run row10459Orientation.signs 32 0xb09690a4b084a97474b3b973a04380436072b932b732b432927142314031b72132402140213093204310b4a8b3a8b1a842a593a491a490a4b184a2b3b4a3b2a3a183a24342314031a8403240a14021304310b3a88143a043804342314031a840324043104210a04380437043403143104031))).map Grid.toRows)
private def box10459_1_gram8_run0 : Option (Grid 12) := box10459_1_gram8_run0Rows.map Grid.ofRows
private theorem box10459_1_gram8_run0_eq : (box10459_1_gram2_right.bind (run row10459Orientation.signs 32 0xb09690a4b084a97474b3b973a04380436072b932b732b432927142314031b72132402140213093204310b4a8b3a8b1a842a593a491a490a4b184a2b3b4a3b2a3a183a24342314031a8403240a14021304310b3a88143a043804342314031a840324043104210a04380437043403143104031)) = box10459_1_gram8_run0 := by decide +kernel

private def box10459_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_1_gram8_run0.bind (run row10459Orientation.signs 25 0xb09690a4b084a97474b3b973a04380436072b932b732b432927142314031b72132402140213093204310b4a8b3a8b1a842a5))).map Grid.toRows)
private def box10459_1_gram8_run32 : Option (Grid 12) := box10459_1_gram8_run32Rows.map Grid.ofRows
private theorem box10459_1_gram8_run32_eq : (box10459_1_gram8_run0.bind (run row10459Orientation.signs 25 0xb09690a4b084a97474b3b973a04380436072b932b732b432927142314031b72132402140213093204310b4a8b3a8b1a842a5)) = box10459_1_gram8_run32 := by decide +kernel

private theorem box10459_1_gram8_run : box10459_1_gram2_right.bind (run row10459Orientation.signs 57 0xb09690a4b084a97474b3b973a04380436072b932b732b432927142314031b72132402140213093204310b4a8b3a8b1a842a593a491a490a4b184a2b3b4a3b2a3a183a24342314031a8403240a14021304310b3a88143a043804342314031a840324043104210a04380437043403143104031) = box10459_1_gram8_run32 :=
  run_from_eq row10459Orientation.signs 32 25 0xb09690a4b084a97474b3b973a04380436072b932b732b432927142314031b72132402140213093204310b4a8b3a8b1a842a593a491a490a4b184a2b3b4a3b2a3a183a24342314031a8403240a14021304310b3a88143a043804342314031a840324043104210a04380437043403143104031 box10459_1_gram8_run0_eq (box10459_1_gram8_run32_eq)

def box10459_1_gram8 : Tree 12 := .close 57 0xb09690a4b084a97474b3b973a04380436072b932b732b432927142314031b72132402140213093204310b4a8b3a8b1a842a593a491a490a4b184a2b3b4a3b2a3a183a24342314031a8403240a14021304310b3a88143a043804342314031a840324043104210a04380437043403143104031
private theorem box10459_1_gram8_checked : box10459_1_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_1_gram8_run (by decide +kernel)

def box10459_1_gram2 : Tree 12 := .split 25 0xa0414310a197a97440314380431074954031431054a7749540314380431054a7749540314380431040314380431040314380 3 4 (88418218383896) box10459_1_gram3 box10459_1_gram8
private theorem box10459_1_gram2_checked : box10459_1_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_1_gram2_run box10459_1_gram2_left_eq box10459_1_gram2_right_eq box10459_1_gram3_checked box10459_1_gram8_checked

def box10459_1_gram0 : Tree 12 := .split 7 0xb0832130b3a842969276a0833270 4 7 (-115689487621962) box10459_1_gram1 box10459_1_gram2
private theorem box10459_1_gram0_checked : box10459_1_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_1_start = true :=
  Tree.checkToFrom_split_eq box10459_1_gram0_run box10459_1_gram0_left_eq box10459_1_gram0_right_eq box10459_1_gram1_checked box10459_1_gram2_checked

def box10459_1 : CoherenceTree 12 := .box box10459_1_gram0

theorem box10459_1_checked : box10459_1.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10459_1_gram0)
    box10459_1_start_eq box10459_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
