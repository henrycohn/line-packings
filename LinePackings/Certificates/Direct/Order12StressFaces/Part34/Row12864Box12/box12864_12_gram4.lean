module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12.Bounds

/-! # Gram checks for row 12864 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12864_12_gram4_run : box12864_12_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_12_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_12_gram0_right

private def box12864_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram0_right 0 0 5 6 (102363927392846) false).map Grid.toRows)
private def box12864_12_gram4_left : Option (Grid 12) := box12864_12_gram4_leftRows.map Grid.ofRows
private theorem box12864_12_gram4_left_eq : splitChild? row12864Orientation.signs box12864_12_gram0_right 0 0 5 6 (102363927392846) false = box12864_12_gram4_left := by decide +kernel

private def box12864_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram0_right 0 0 5 6 (102363927392846) true).map Grid.toRows)
private def box12864_12_gram4_right : Option (Grid 12) := box12864_12_gram4_rightRows.map Grid.ofRows
private theorem box12864_12_gram4_right_eq : splitChild? row12864Orientation.signs box12864_12_gram0_right 0 0 5 6 (102363927392846) true = box12864_12_gram4_right := by decide +kernel

private theorem box12864_12_gram5_run : box12864_12_gram4_left.bind (run row12864Orientation.signs 0 0x0) = box12864_12_gram4_left :=
  run_from_zero row12864Orientation.signs 0 box12864_12_gram4_left

private def box12864_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram4_left 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box12864_12_gram5_left : Option (Grid 12) := box12864_12_gram5_leftRows.map Grid.ofRows
private theorem box12864_12_gram5_left_eq : splitChild? row12864Orientation.signs box12864_12_gram4_left 0 0 4 6 (-72088758595504) false = box12864_12_gram5_left := by decide +kernel

private def box12864_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram4_left 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box12864_12_gram5_right : Option (Grid 12) := box12864_12_gram5_rightRows.map Grid.ofRows
private theorem box12864_12_gram5_right_eq : splitChild? row12864Orientation.signs box12864_12_gram4_left 0 0 4 6 (-72088758595504) true = box12864_12_gram5_right := by decide +kernel

private def box12864_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram5_left.bind (run row12864Orientation.signs 1 0x63b4))).map Grid.toRows)
private def box12864_12_gram6_run0 : Option (Grid 12) := box12864_12_gram6_run0Rows.map Grid.ofRows
private theorem box12864_12_gram6_run0_eq : (box12864_12_gram5_left.bind (run row12864Orientation.signs 1 0x63b4)) = box12864_12_gram6_run0 := by decide +kernel

private theorem box12864_12_gram6_run : box12864_12_gram5_left.bind (run row12864Orientation.signs 1 0x63b4) = box12864_12_gram6_run0 :=
  box12864_12_gram6_run0_eq

private def box12864_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram6_run0 0 0 5 6 (64476044438652) false).map Grid.toRows)
private def box12864_12_gram6_left : Option (Grid 12) := box12864_12_gram6_leftRows.map Grid.ofRows
private theorem box12864_12_gram6_left_eq : splitChild? row12864Orientation.signs box12864_12_gram6_run0 0 0 5 6 (64476044438652) false = box12864_12_gram6_left := by decide +kernel

private def box12864_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram6_run0 0 0 5 6 (64476044438652) true).map Grid.toRows)
private def box12864_12_gram6_right : Option (Grid 12) := box12864_12_gram6_rightRows.map Grid.ofRows
private theorem box12864_12_gram6_right_eq : splitChild? row12864Orientation.signs box12864_12_gram6_run0 0 0 5 6 (64476044438652) true = box12864_12_gram6_right := by decide +kernel

private def box12864_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram6_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_12_gram7_run0 : Option (Grid 12) := box12864_12_gram7_run0Rows.map Grid.ofRows
private theorem box12864_12_gram7_run0_eq : (box12864_12_gram6_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_12_gram7_run0 := by decide +kernel

private theorem box12864_12_gram7_run : box12864_12_gram6_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_12_gram7_run0 :=
  box12864_12_gram7_run0_eq

def box12864_12_gram7 : Tree 12 := .close 1 0xb652
private theorem box12864_12_gram7_checked : box12864_12_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram7_run (by decide +kernel)

private def box12864_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram6_right.bind (run row12864Orientation.signs 18 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654))).map Grid.toRows)
private def box12864_12_gram8_run0 : Option (Grid 12) := box12864_12_gram8_run0Rows.map Grid.ofRows
private theorem box12864_12_gram8_run0_eq : (box12864_12_gram6_right.bind (run row12864Orientation.signs 18 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654)) = box12864_12_gram8_run0 := by decide +kernel

private theorem box12864_12_gram8_run : box12864_12_gram6_right.bind (run row12864Orientation.signs 18 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654) = box12864_12_gram8_run0 :=
  box12864_12_gram8_run0_eq

private def box12864_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram8_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box12864_12_gram8_left : Option (Grid 12) := box12864_12_gram8_leftRows.map Grid.ofRows
private theorem box12864_12_gram8_left_eq : splitChild? row12864Orientation.signs box12864_12_gram8_run0 0 0 4 6 (-94839057151027) false = box12864_12_gram8_left := by decide +kernel

private def box12864_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram8_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box12864_12_gram8_right : Option (Grid 12) := box12864_12_gram8_rightRows.map Grid.ofRows
private theorem box12864_12_gram8_right_eq : splitChild? row12864Orientation.signs box12864_12_gram8_run0 0 0 4 6 (-94839057151027) true = box12864_12_gram8_right := by decide +kernel

private def box12864_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram8_left.bind (run row12864Orientation.signs 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654))).map Grid.toRows)
private def box12864_12_gram9_run0 : Option (Grid 12) := box12864_12_gram9_run0Rows.map Grid.ofRows
private theorem box12864_12_gram9_run0_eq : (box12864_12_gram8_left.bind (run row12864Orientation.signs 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654)) = box12864_12_gram9_run0 := by decide +kernel

private theorem box12864_12_gram9_run : box12864_12_gram8_left.bind (run row12864Orientation.signs 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654) = box12864_12_gram9_run0 :=
  box12864_12_gram9_run0_eq

def box12864_12_gram9 : Tree 12 := .close 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654
private theorem box12864_12_gram9_checked : box12864_12_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram9_run (by decide +kernel)

private def box12864_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram8_right.bind (run row12864Orientation.signs 8 0x91a2a964a671619491a2a964a6716194))).map Grid.toRows)
private def box12864_12_gram10_run0 : Option (Grid 12) := box12864_12_gram10_run0Rows.map Grid.ofRows
private theorem box12864_12_gram10_run0_eq : (box12864_12_gram8_right.bind (run row12864Orientation.signs 8 0x91a2a964a671619491a2a964a6716194)) = box12864_12_gram10_run0 := by decide +kernel

private theorem box12864_12_gram10_run : box12864_12_gram8_right.bind (run row12864Orientation.signs 8 0x91a2a964a671619491a2a964a6716194) = box12864_12_gram10_run0 :=
  box12864_12_gram10_run0_eq

private def box12864_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram10_run0 0 0 5 6 (83419985915749) false).map Grid.toRows)
private def box12864_12_gram10_left : Option (Grid 12) := box12864_12_gram10_leftRows.map Grid.ofRows
private theorem box12864_12_gram10_left_eq : splitChild? row12864Orientation.signs box12864_12_gram10_run0 0 0 5 6 (83419985915749) false = box12864_12_gram10_left := by decide +kernel

private def box12864_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram10_run0 0 0 5 6 (83419985915749) true).map Grid.toRows)
private def box12864_12_gram10_right : Option (Grid 12) := box12864_12_gram10_rightRows.map Grid.ofRows
private theorem box12864_12_gram10_right_eq : splitChild? row12864Orientation.signs box12864_12_gram10_run0 0 0 5 6 (83419985915749) true = box12864_12_gram10_right := by decide +kernel

private def box12864_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram10_left.bind (run row12864Orientation.signs 7 0xb95261a742b6b465b2659564a654))).map Grid.toRows)
private def box12864_12_gram11_run0 : Option (Grid 12) := box12864_12_gram11_run0Rows.map Grid.ofRows
private theorem box12864_12_gram11_run0_eq : (box12864_12_gram10_left.bind (run row12864Orientation.signs 7 0xb95261a742b6b465b2659564a654)) = box12864_12_gram11_run0 := by decide +kernel

private theorem box12864_12_gram11_run : box12864_12_gram10_left.bind (run row12864Orientation.signs 7 0xb95261a742b6b465b2659564a654) = box12864_12_gram11_run0 :=
  box12864_12_gram11_run0_eq

private def box12864_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram11_run0 0 0 4 6 (-83463907873266) false).map Grid.toRows)
private def box12864_12_gram11_left : Option (Grid 12) := box12864_12_gram11_leftRows.map Grid.ofRows
private theorem box12864_12_gram11_left_eq : splitChild? row12864Orientation.signs box12864_12_gram11_run0 0 0 4 6 (-83463907873266) false = box12864_12_gram11_left := by decide +kernel

private def box12864_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram11_run0 0 0 4 6 (-83463907873266) true).map Grid.toRows)
private def box12864_12_gram11_right : Option (Grid 12) := box12864_12_gram11_rightRows.map Grid.ofRows
private theorem box12864_12_gram11_right_eq : splitChild? row12864Orientation.signs box12864_12_gram11_run0 0 0 4 6 (-83463907873266) true = box12864_12_gram11_right := by decide +kernel

private def box12864_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram11_left.bind (run row12864Orientation.signs 31 0x964343b263524321321093b821b6b964b16453626152b342514243212130321021a992b6a295b965b465426563b46194b964a9649564b36453645164a654))).map Grid.toRows)
private def box12864_12_gram12_run0 : Option (Grid 12) := box12864_12_gram12_run0Rows.map Grid.ofRows
private theorem box12864_12_gram12_run0_eq : (box12864_12_gram11_left.bind (run row12864Orientation.signs 31 0x964343b263524321321093b821b6b964b16453626152b342514243212130321021a992b6a295b965b465426563b46194b964a9649564b36453645164a654)) = box12864_12_gram12_run0 := by decide +kernel

private theorem box12864_12_gram12_run : box12864_12_gram11_left.bind (run row12864Orientation.signs 31 0x964343b263524321321093b821b6b964b16453626152b342514243212130321021a992b6a295b965b465426563b46194b964a9649564b36453645164a654) = box12864_12_gram12_run0 :=
  box12864_12_gram12_run0_eq

def box12864_12_gram12 : Tree 12 := .close 31 0x964343b263524321321093b821b6b964b16453626152b342514243212130321021a992b6a295b965b465426563b46194b964a9649564b36453645164a654
private theorem box12864_12_gram12_checked : box12864_12_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram12_run (by decide +kernel)

private def box12864_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram11_right.bind (run row12864Orientation.signs 32 0xb18381738753b3625362b162635275a1b26163212130321061a721b68596b164a16451645362a6712130321021a961a792b6a1946194b964a964b36453649164a654))).map Grid.toRows)
private def box12864_12_gram13_run0 : Option (Grid 12) := box12864_12_gram13_run0Rows.map Grid.ofRows
private theorem box12864_12_gram13_run0_eq : (box12864_12_gram11_right.bind (run row12864Orientation.signs 32 0xb18381738753b3625362b162635275a1b26163212130321061a721b68596b164a16451645362a6712130321021a961a792b6a1946194b964a964b36453649164a654)) = box12864_12_gram13_run0 := by decide +kernel

private def box12864_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram13_run0.bind (run row12864Orientation.signs 1 0xb183))).map Grid.toRows)
private def box12864_12_gram13_run32 : Option (Grid 12) := box12864_12_gram13_run32Rows.map Grid.ofRows
private theorem box12864_12_gram13_run32_eq : (box12864_12_gram13_run0.bind (run row12864Orientation.signs 1 0xb183)) = box12864_12_gram13_run32 := by decide +kernel

private theorem box12864_12_gram13_run : box12864_12_gram11_right.bind (run row12864Orientation.signs 33 0xb18381738753b3625362b162635275a1b26163212130321061a721b68596b164a16451645362a6712130321021a961a792b6a1946194b964a964b36453649164a654) = box12864_12_gram13_run32 :=
  run_from_eq row12864Orientation.signs 32 1 0xb18381738753b3625362b162635275a1b26163212130321061a721b68596b164a16451645362a6712130321021a961a792b6a1946194b964a964b36453649164a654 box12864_12_gram13_run0_eq (box12864_12_gram13_run32_eq)

def box12864_12_gram13 : Tree 12 := .close 33 0xb18381738753b3625362b162635275a1b26163212130321061a721b68596b164a16451645362a6712130321021a961a792b6a1946194b964a964b36453649164a654
private theorem box12864_12_gram13_checked : box12864_12_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram13_run (by decide +kernel)

def box12864_12_gram11 : Tree 12 := .split 7 0xb95261a742b6b465b2659564a654 4 6 (-83463907873266) box12864_12_gram12 box12864_12_gram13
private theorem box12864_12_gram11_checked : box12864_12_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram11_run box12864_12_gram11_left_eq box12864_12_gram11_right_eq box12864_12_gram12_checked box12864_12_gram13_checked

private def box12864_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265))).map Grid.toRows)
private def box12864_12_gram14_run0 : Option (Grid 12) := box12864_12_gram14_run0Rows.map Grid.ofRows
private theorem box12864_12_gram14_run0_eq : (box12864_12_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265)) = box12864_12_gram14_run0 := by decide +kernel

private theorem box12864_12_gram14_run : box12864_12_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265) = box12864_12_gram14_run0 :=
  box12864_12_gram14_run0_eq

private def box12864_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram14_run0 0 0 4 6 (-83463907873266) false).map Grid.toRows)
private def box12864_12_gram14_left : Option (Grid 12) := box12864_12_gram14_leftRows.map Grid.ofRows
private theorem box12864_12_gram14_left_eq : splitChild? row12864Orientation.signs box12864_12_gram14_run0 0 0 4 6 (-83463907873266) false = box12864_12_gram14_left := by decide +kernel

private def box12864_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram14_run0 0 0 4 6 (-83463907873266) true).map Grid.toRows)
private def box12864_12_gram14_right : Option (Grid 12) := box12864_12_gram14_rightRows.map Grid.ofRows
private theorem box12864_12_gram14_right_eq : splitChild? row12864Orientation.signs box12864_12_gram14_run0 0 0 4 6 (-83463907873266) true = box12864_12_gram14_right := by decide +kernel

private def box12864_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram14_left.bind (run row12864Orientation.signs 16 0x21655164615321535362516261522130321021a963b46194a96453645164a654))).map Grid.toRows)
private def box12864_12_gram15_run0 : Option (Grid 12) := box12864_12_gram15_run0Rows.map Grid.ofRows
private theorem box12864_12_gram15_run0_eq : (box12864_12_gram14_left.bind (run row12864Orientation.signs 16 0x21655164615321535362516261522130321021a963b46194a96453645164a654)) = box12864_12_gram15_run0 := by decide +kernel

private theorem box12864_12_gram15_run : box12864_12_gram14_left.bind (run row12864Orientation.signs 16 0x21655164615321535362516261522130321021a963b46194a96453645164a654) = box12864_12_gram15_run0 :=
  box12864_12_gram15_run0_eq

def box12864_12_gram15 : Tree 12 := .close 16 0x21655164615321535362516261522130321021a963b46194a96453645164a654
private theorem box12864_12_gram15_checked : box12864_12_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram15_run (by decide +kernel)

private def box12864_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram14_right.bind (run row12864Orientation.signs 29 0x72b1b26172612130321021b6b7963265b164635461a25362b16261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2))).map Grid.toRows)
private def box12864_12_gram16_run0 : Option (Grid 12) := box12864_12_gram16_run0Rows.map Grid.ofRows
private theorem box12864_12_gram16_run0_eq : (box12864_12_gram14_right.bind (run row12864Orientation.signs 29 0x72b1b26172612130321021b6b7963265b164635461a25362b16261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2)) = box12864_12_gram16_run0 := by decide +kernel

private theorem box12864_12_gram16_run : box12864_12_gram14_right.bind (run row12864Orientation.signs 29 0x72b1b26172612130321021b6b7963265b164635461a25362b16261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2) = box12864_12_gram16_run0 :=
  box12864_12_gram16_run0_eq

def box12864_12_gram16 : Tree 12 := .close 29 0x72b1b26172612130321021b6b7963265b164635461a25362b16261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2
private theorem box12864_12_gram16_checked : box12864_12_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram16_run (by decide +kernel)

def box12864_12_gram14 : Tree 12 := .split 3 0xb9879765b265 4 6 (-83463907873266) box12864_12_gram15 box12864_12_gram16
private theorem box12864_12_gram14_checked : box12864_12_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram14_run box12864_12_gram14_left_eq box12864_12_gram14_right_eq box12864_12_gram15_checked box12864_12_gram16_checked

def box12864_12_gram10 : Tree 12 := .split 8 0x91a2a964a671619491a2a964a6716194 5 6 (83419985915749) box12864_12_gram11 box12864_12_gram14
private theorem box12864_12_gram10_checked : box12864_12_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram10_run box12864_12_gram10_left_eq box12864_12_gram10_right_eq box12864_12_gram11_checked box12864_12_gram14_checked

def box12864_12_gram8 : Tree 12 := .split 18 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654 4 6 (-94839057151027) box12864_12_gram9 box12864_12_gram10
private theorem box12864_12_gram8_checked : box12864_12_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram8_run box12864_12_gram8_left_eq box12864_12_gram8_right_eq box12864_12_gram9_checked box12864_12_gram10_checked

def box12864_12_gram6 : Tree 12 := .split 1 0x63b4 5 6 (64476044438652) box12864_12_gram7 box12864_12_gram8
private theorem box12864_12_gram6_checked : box12864_12_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram6_run box12864_12_gram6_left_eq box12864_12_gram6_right_eq box12864_12_gram7_checked box12864_12_gram8_checked

private theorem box12864_12_gram17_run : box12864_12_gram5_right.bind (run row12864Orientation.signs 0 0x0) = box12864_12_gram5_right :=
  run_from_zero row12864Orientation.signs 0 box12864_12_gram5_right

private def box12864_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram5_right 0 0 5 6 (64476044438652) false).map Grid.toRows)
private def box12864_12_gram17_left : Option (Grid 12) := box12864_12_gram17_leftRows.map Grid.ofRows
private theorem box12864_12_gram17_left_eq : splitChild? row12864Orientation.signs box12864_12_gram5_right 0 0 5 6 (64476044438652) false = box12864_12_gram17_left := by decide +kernel

private def box12864_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram5_right 0 0 5 6 (64476044438652) true).map Grid.toRows)
private def box12864_12_gram17_right : Option (Grid 12) := box12864_12_gram17_rightRows.map Grid.ofRows
private theorem box12864_12_gram17_right_eq : splitChild? row12864Orientation.signs box12864_12_gram5_right 0 0 5 6 (64476044438652) true = box12864_12_gram17_right := by decide +kernel

private def box12864_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram17_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_12_gram18_run0 : Option (Grid 12) := box12864_12_gram18_run0Rows.map Grid.ofRows
private theorem box12864_12_gram18_run0_eq : (box12864_12_gram17_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_12_gram18_run0 := by decide +kernel

private theorem box12864_12_gram18_run : box12864_12_gram17_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_12_gram18_run0 :=
  box12864_12_gram18_run0_eq

def box12864_12_gram18 : Tree 12 := .close 1 0xb652
private theorem box12864_12_gram18_checked : box12864_12_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram18_run (by decide +kernel)

private def box12864_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265))).map Grid.toRows)
private def box12864_12_gram19_run0 : Option (Grid 12) := box12864_12_gram19_run0Rows.map Grid.ofRows
private theorem box12864_12_gram19_run0_eq : (box12864_12_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265)) = box12864_12_gram19_run0 := by decide +kernel

private theorem box12864_12_gram19_run : box12864_12_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265) = box12864_12_gram19_run0 :=
  box12864_12_gram19_run0_eq

private def box12864_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram19_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box12864_12_gram19_left : Option (Grid 12) := box12864_12_gram19_leftRows.map Grid.ofRows
private theorem box12864_12_gram19_left_eq : splitChild? row12864Orientation.signs box12864_12_gram19_run0 0 0 4 6 (-49338460039981) false = box12864_12_gram19_left := by decide +kernel

private def box12864_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram19_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box12864_12_gram19_right : Option (Grid 12) := box12864_12_gram19_rightRows.map Grid.ofRows
private theorem box12864_12_gram19_right_eq : splitChild? row12864Orientation.signs box12864_12_gram19_run0 0 0 4 6 (-49338460039981) true = box12864_12_gram19_right := by decide +kernel

private def box12864_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram19_left.bind (run row12864Orientation.signs 6 0x619491a242b661b4a964a654))).map Grid.toRows)
private def box12864_12_gram20_run0 : Option (Grid 12) := box12864_12_gram20_run0Rows.map Grid.ofRows
private theorem box12864_12_gram20_run0_eq : (box12864_12_gram19_left.bind (run row12864Orientation.signs 6 0x619491a242b661b4a964a654)) = box12864_12_gram20_run0 := by decide +kernel

private theorem box12864_12_gram20_run : box12864_12_gram19_left.bind (run row12864Orientation.signs 6 0x619491a242b661b4a964a654) = box12864_12_gram20_run0 :=
  box12864_12_gram20_run0_eq

private def box12864_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram20_run0 0 0 5 6 (83419985915749) false).map Grid.toRows)
private def box12864_12_gram20_left : Option (Grid 12) := box12864_12_gram20_leftRows.map Grid.ofRows
private theorem box12864_12_gram20_left_eq : splitChild? row12864Orientation.signs box12864_12_gram20_run0 0 0 5 6 (83419985915749) false = box12864_12_gram20_left := by decide +kernel

private def box12864_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram20_run0 0 0 5 6 (83419985915749) true).map Grid.toRows)
private def box12864_12_gram20_right : Option (Grid 12) := box12864_12_gram20_rightRows.map Grid.ofRows
private theorem box12864_12_gram20_right_eq : splitChild? row12864Orientation.signs box12864_12_gram20_run0 0 0 5 6 (83419985915749) true = box12864_12_gram20_right := by decide +kernel

private def box12864_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram20_left.bind (run row12864Orientation.signs 32 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a194324140312130432040314320916595a46194a964a671324140312130432091656194324140312130432091655164a254514232414031432061a7b465b26542659564a654))).map Grid.toRows)
private def box12864_12_gram21_run0 : Option (Grid 12) := box12864_12_gram21_run0Rows.map Grid.ofRows
private theorem box12864_12_gram21_run0_eq : (box12864_12_gram20_left.bind (run row12864Orientation.signs 32 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a194324140312130432040314320916595a46194a964a671324140312130432091656194324140312130432091655164a254514232414031432061a7b465b26542659564a654)) = box12864_12_gram21_run0 := by decide +kernel

private def box12864_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram21_run0.bind (run row12864Orientation.signs 32 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a19432414031))).map Grid.toRows)
private def box12864_12_gram21_run32 : Option (Grid 12) := box12864_12_gram21_run32Rows.map Grid.ofRows
private theorem box12864_12_gram21_run32_eq : (box12864_12_gram21_run0.bind (run row12864Orientation.signs 32 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a19432414031)) = box12864_12_gram21_run32 := by decide +kernel

private def box12864_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram21_run32.bind (run row12864Orientation.signs 10 0x61a7a194604350624031432063a7916595a4a964))).map Grid.toRows)
private def box12864_12_gram21_run64 : Option (Grid 12) := box12864_12_gram21_run64Rows.map Grid.ofRows
private theorem box12864_12_gram21_run64_eq : (box12864_12_gram21_run32.bind (run row12864Orientation.signs 10 0x61a7a194604350624031432063a7916595a4a964)) = box12864_12_gram21_run64 := by decide +kernel

private theorem box12864_12_gram21_run : box12864_12_gram20_left.bind (run row12864Orientation.signs 74 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a194324140312130432040314320916595a46194a964a671324140312130432091656194324140312130432091655164a254514232414031432061a7b465b26542659564a654) = box12864_12_gram21_run64 :=
  run_from_eq row12864Orientation.signs 32 42 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a194324140312130432040314320916595a46194a964a671324140312130432091656194324140312130432091655164a254514232414031432061a7b465b26542659564a654 box12864_12_gram21_run0_eq (run_from_eq row12864Orientation.signs 32 10 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a19432414031 box12864_12_gram21_run32_eq (box12864_12_gram21_run64_eq))

private def box12864_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram21_run64 0 0 4 6 (-60713609317743) false).map Grid.toRows)
private def box12864_12_gram21_left : Option (Grid 12) := box12864_12_gram21_leftRows.map Grid.ofRows
private theorem box12864_12_gram21_left_eq : splitChild? row12864Orientation.signs box12864_12_gram21_run64 0 0 4 6 (-60713609317743) false = box12864_12_gram21_left := by decide +kernel

private def box12864_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram21_run64 0 0 4 6 (-60713609317743) true).map Grid.toRows)
private def box12864_12_gram21_right : Option (Grid 12) := box12864_12_gram21_rightRows.map Grid.ofRows
private theorem box12864_12_gram21_right_eq : splitChild? row12864Orientation.signs box12864_12_gram21_run64 0 0 4 6 (-60713609317743) true = box12864_12_gram21_right := by decide +kernel

private def box12864_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram21_left.bind (run row12864Orientation.signs 25 0x90759765906595a475a4a9645092a6717461903190b861a792b674a6b9659165b9a495a46194b964a964a164a654b0629051))).map Grid.toRows)
private def box12864_12_gram22_run0 : Option (Grid 12) := box12864_12_gram22_run0Rows.map Grid.ofRows
private theorem box12864_12_gram22_run0_eq : (box12864_12_gram21_left.bind (run row12864Orientation.signs 25 0x90759765906595a475a4a9645092a6717461903190b861a792b674a6b9659165b9a495a46194b964a964a164a654b0629051)) = box12864_12_gram22_run0 := by decide +kernel

private theorem box12864_12_gram22_run : box12864_12_gram21_left.bind (run row12864Orientation.signs 25 0x90759765906595a475a4a9645092a6717461903190b861a792b674a6b9659165b9a495a46194b964a964a164a654b0629051) = box12864_12_gram22_run0 :=
  box12864_12_gram22_run0_eq

def box12864_12_gram22 : Tree 12 := .close 25 0x90759765906595a475a4a9645092a6717461903190b861a792b674a6b9659165b9a495a46194b964a964a164a654b0629051
private theorem box12864_12_gram22_checked : box12864_12_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram22_run (by decide +kernel)

private def box12864_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram21_right.bind (run row12864Orientation.signs 30 0x90759765906595a4a9649764509275a1a6717461905190b861a792b674a6b9659165b9a495a4a1946194ba64b964a9645164a654b0625062a6719051))).map Grid.toRows)
private def box12864_12_gram23_run0 : Option (Grid 12) := box12864_12_gram23_run0Rows.map Grid.ofRows
private theorem box12864_12_gram23_run0_eq : (box12864_12_gram21_right.bind (run row12864Orientation.signs 30 0x90759765906595a4a9649764509275a1a6717461905190b861a792b674a6b9659165b9a495a4a1946194ba64b964a9645164a654b0625062a6719051)) = box12864_12_gram23_run0 := by decide +kernel

private theorem box12864_12_gram23_run : box12864_12_gram21_right.bind (run row12864Orientation.signs 30 0x90759765906595a4a9649764509275a1a6717461905190b861a792b674a6b9659165b9a495a4a1946194ba64b964a9645164a654b0625062a6719051) = box12864_12_gram23_run0 :=
  box12864_12_gram23_run0_eq

def box12864_12_gram23 : Tree 12 := .close 30 0x90759765906595a4a9649764509275a1a6717461905190b861a792b674a6b9659165b9a495a4a1946194ba64b964a9645164a654b0625062a6719051
private theorem box12864_12_gram23_checked : box12864_12_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram23_run (by decide +kernel)

def box12864_12_gram21 : Tree 12 := .split 74 0x61a7a194604350624031432063a7916595a4a96451646043a67132414031a32121402130432063a761a7a194324190414031a321402121304320916595a4a9645164a671324140312130432061a7a194324140312130432040314320916595a46194a964a671324140312130432091656194324140312130432091655164a254514232414031432061a7b465b26542659564a654 4 6 (-60713609317743) box12864_12_gram22 box12864_12_gram23
private theorem box12864_12_gram21_checked : box12864_12_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram21_run box12864_12_gram21_left_eq box12864_12_gram21_right_eq box12864_12_gram22_checked box12864_12_gram23_checked

private def box12864_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram20_right.bind (run row12864Orientation.signs 32 0x63955164604353626152324140312130432063955164536261523241403121304320639551645362615232414031213043206395516453626152324151422140213063956194516491a25362324140312130432063956194324140312130432091a2536232414031213043203241403121304320324140314320b9879765b2654265a9649564a654))).map Grid.toRows)
private def box12864_12_gram24_run0 : Option (Grid 12) := box12864_12_gram24_run0Rows.map Grid.ofRows
private theorem box12864_12_gram24_run0_eq : (box12864_12_gram20_right.bind (run row12864Orientation.signs 32 0x63955164604353626152324140312130432063955164536261523241403121304320639551645362615232414031213043206395516453626152324151422140213063956194516491a25362324140312130432063956194324140312130432091a2536232414031213043203241403121304320324140314320b9879765b2654265a9649564a654)) = box12864_12_gram24_run0 := by decide +kernel

private def box12864_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram24_run0.bind (run row12864Orientation.signs 32 0x639551646043536261523241403121304320639551645362615232414031213043206395516453626152324140312130432063955164536261523241514221402130639561945164))).map Grid.toRows)
private def box12864_12_gram24_run32 : Option (Grid 12) := box12864_12_gram24_run32Rows.map Grid.ofRows
private theorem box12864_12_gram24_run32_eq : (box12864_12_gram24_run0.bind (run row12864Orientation.signs 32 0x639551646043536261523241403121304320639551645362615232414031213043206395516453626152324140312130432063955164536261523241514221402130639561945164)) = box12864_12_gram24_run32 := by decide +kernel

private def box12864_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram24_run32.bind (run row12864Orientation.signs 4 0x6395516460435362))).map Grid.toRows)
private def box12864_12_gram24_run64 : Option (Grid 12) := box12864_12_gram24_run64Rows.map Grid.ofRows
private theorem box12864_12_gram24_run64_eq : (box12864_12_gram24_run32.bind (run row12864Orientation.signs 4 0x6395516460435362)) = box12864_12_gram24_run64 := by decide +kernel

private theorem box12864_12_gram24_run : box12864_12_gram20_right.bind (run row12864Orientation.signs 68 0x63955164604353626152324140312130432063955164536261523241403121304320639551645362615232414031213043206395516453626152324151422140213063956194516491a25362324140312130432063956194324140312130432091a2536232414031213043203241403121304320324140314320b9879765b2654265a9649564a654) = box12864_12_gram24_run64 :=
  run_from_eq row12864Orientation.signs 32 36 0x63955164604353626152324140312130432063955164536261523241403121304320639551645362615232414031213043206395516453626152324151422140213063956194516491a25362324140312130432063956194324140312130432091a2536232414031213043203241403121304320324140314320b9879765b2654265a9649564a654 box12864_12_gram24_run0_eq (run_from_eq row12864Orientation.signs 32 4 0x639551646043536261523241403121304320639551645362615232414031213043206395516453626152324140312130432063955164536261523241514221402130639561945164 box12864_12_gram24_run32_eq (box12864_12_gram24_run64_eq))

private def box12864_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram24_run64 0 0 4 6 (-60713609317743) false).map Grid.toRows)
private def box12864_12_gram24_left : Option (Grid 12) := box12864_12_gram24_leftRows.map Grid.ofRows
private theorem box12864_12_gram24_left_eq : splitChild? row12864Orientation.signs box12864_12_gram24_run64 0 0 4 6 (-60713609317743) false = box12864_12_gram24_left := by decide +kernel

private def box12864_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram24_run64 0 0 4 6 (-60713609317743) true).map Grid.toRows)
private def box12864_12_gram24_right : Option (Grid 12) := box12864_12_gram24_rightRows.map Grid.ofRows
private theorem box12864_12_gram24_right_eq : splitChild? row12864Orientation.signs box12864_12_gram24_run64 0 0 4 6 (-60713609317743) true = box12864_12_gram24_right := by decide +kernel

private def box12864_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram24_left.bind (run row12864Orientation.signs 17 0x921090b8b9649164915261529041402121303210b965b4652165619495645164b062))).map Grid.toRows)
private def box12864_12_gram25_run0 : Option (Grid 12) := box12864_12_gram25_run0Rows.map Grid.ofRows
private theorem box12864_12_gram25_run0_eq : (box12864_12_gram24_left.bind (run row12864Orientation.signs 17 0x921090b8b9649164915261529041402121303210b965b4652165619495645164b062)) = box12864_12_gram25_run0 := by decide +kernel

private theorem box12864_12_gram25_run : box12864_12_gram24_left.bind (run row12864Orientation.signs 17 0x921090b8b9649164915261529041402121303210b965b4652165619495645164b062) = box12864_12_gram25_run0 :=
  box12864_12_gram25_run0_eq

def box12864_12_gram25 : Tree 12 := .close 17 0x921090b8b9649164915261529041402121303210b965b4652165619495645164b062
private theorem box12864_12_gram25_checked : box12864_12_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram25_run (by decide +kernel)

private def box12864_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram24_right.bind (run row12864Orientation.signs 27 0x921090b892b6b9649164b06291526152904140212130321092b6b965b465216595a46194b964a9645164a65460436152403121304320))).map Grid.toRows)
private def box12864_12_gram26_run0 : Option (Grid 12) := box12864_12_gram26_run0Rows.map Grid.ofRows
private theorem box12864_12_gram26_run0_eq : (box12864_12_gram24_right.bind (run row12864Orientation.signs 27 0x921090b892b6b9649164b06291526152904140212130321092b6b965b465216595a46194b964a9645164a65460436152403121304320)) = box12864_12_gram26_run0 := by decide +kernel

private theorem box12864_12_gram26_run : box12864_12_gram24_right.bind (run row12864Orientation.signs 27 0x921090b892b6b9649164b06291526152904140212130321092b6b965b465216595a46194b964a9645164a65460436152403121304320) = box12864_12_gram26_run0 :=
  box12864_12_gram26_run0_eq

def box12864_12_gram26 : Tree 12 := .close 27 0x921090b892b6b9649164b06291526152904140212130321092b6b965b465216595a46194b964a9645164a65460436152403121304320
private theorem box12864_12_gram26_checked : box12864_12_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram26_run (by decide +kernel)

def box12864_12_gram24 : Tree 12 := .split 68 0x63955164604353626152324140312130432063955164536261523241403121304320639551645362615232414031213043206395516453626152324151422140213063956194516491a25362324140312130432063956194324140312130432091a2536232414031213043203241403121304320324140314320b9879765b2654265a9649564a654 4 6 (-60713609317743) box12864_12_gram25 box12864_12_gram26
private theorem box12864_12_gram24_checked : box12864_12_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram24_run box12864_12_gram24_left_eq box12864_12_gram24_right_eq box12864_12_gram25_checked box12864_12_gram26_checked

def box12864_12_gram20 : Tree 12 := .split 6 0x619491a242b661b4a964a654 5 6 (83419985915749) box12864_12_gram21 box12864_12_gram24
private theorem box12864_12_gram20_checked : box12864_12_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram20_run box12864_12_gram20_left_eq box12864_12_gram20_right_eq box12864_12_gram21_checked box12864_12_gram24_checked

private def box12864_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram19_right.bind (run row12864Orientation.signs 32 0x63a76043603232414031a32140212130432063a732414031a3212140213043203241403121304320324140312130432032414031432042654031432042b6b364a654))).map Grid.toRows)
private def box12864_12_gram27_run0 : Option (Grid 12) := box12864_12_gram27_run0Rows.map Grid.ofRows
private theorem box12864_12_gram27_run0_eq : (box12864_12_gram19_right.bind (run row12864Orientation.signs 32 0x63a76043603232414031a32140212130432063a732414031a3212140213043203241403121304320324140312130432032414031432042654031432042b6b364a654)) = box12864_12_gram27_run0 := by decide +kernel

private def box12864_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram27_run0.bind (run row12864Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box12864_12_gram27_run32 : Option (Grid 12) := box12864_12_gram27_run32Rows.map Grid.ofRows
private theorem box12864_12_gram27_run32_eq : (box12864_12_gram27_run0.bind (run row12864Orientation.signs 1 0x63a7)) = box12864_12_gram27_run32 := by decide +kernel

private theorem box12864_12_gram27_run : box12864_12_gram19_right.bind (run row12864Orientation.signs 33 0x63a76043603232414031a32140212130432063a732414031a3212140213043203241403121304320324140312130432032414031432042654031432042b6b364a654) = box12864_12_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 1 0x63a76043603232414031a32140212130432063a732414031a3212140213043203241403121304320324140312130432032414031432042654031432042b6b364a654 box12864_12_gram27_run0_eq (box12864_12_gram27_run32_eq)

private def box12864_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram27_run32 0 0 5 6 (83419985915749) false).map Grid.toRows)
private def box12864_12_gram27_left : Option (Grid 12) := box12864_12_gram27_leftRows.map Grid.ofRows
private theorem box12864_12_gram27_left_eq : splitChild? row12864Orientation.signs box12864_12_gram27_run32 0 0 5 6 (83419985915749) false = box12864_12_gram27_left := by decide +kernel

private def box12864_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram27_run32 0 0 5 6 (83419985915749) true).map Grid.toRows)
private def box12864_12_gram27_right : Option (Grid 12) := box12864_12_gram27_rightRows.map Grid.ofRows
private theorem box12864_12_gram27_right_eq : splitChild? row12864Orientation.signs box12864_12_gram27_run32 0 0 5 6 (83419985915749) true = box12864_12_gram27_right := by decide +kernel

private def box12864_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram27_left.bind (run row12864Orientation.signs 32 0xb783b342324187b0213043204210b783b043704332414031b34021304320b06232414031402121402130432070b46043b062324140312130432063a774a6b465b2654265a654))).map Grid.toRows)
private def box12864_12_gram28_run0 : Option (Grid 12) := box12864_12_gram28_run0Rows.map Grid.ofRows
private theorem box12864_12_gram28_run0_eq : (box12864_12_gram27_left.bind (run row12864Orientation.signs 32 0xb783b342324187b0213043204210b783b043704332414031b34021304320b06232414031402121402130432070b46043b062324140312130432063a774a6b465b2654265a654)) = box12864_12_gram28_run0 := by decide +kernel

private def box12864_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram28_run0.bind (run row12864Orientation.signs 3 0xb783b3423241))).map Grid.toRows)
private def box12864_12_gram28_run32 : Option (Grid 12) := box12864_12_gram28_run32Rows.map Grid.ofRows
private theorem box12864_12_gram28_run32_eq : (box12864_12_gram28_run0.bind (run row12864Orientation.signs 3 0xb783b3423241)) = box12864_12_gram28_run32 := by decide +kernel

private theorem box12864_12_gram28_run : box12864_12_gram27_left.bind (run row12864Orientation.signs 35 0xb783b342324187b0213043204210b783b043704332414031b34021304320b06232414031402121402130432070b46043b062324140312130432063a774a6b465b2654265a654) = box12864_12_gram28_run32 :=
  run_from_eq row12864Orientation.signs 32 3 0xb783b342324187b0213043204210b783b043704332414031b34021304320b06232414031402121402130432070b46043b062324140312130432063a774a6b465b2654265a654 box12864_12_gram28_run0_eq (box12864_12_gram28_run32_eq)

def box12864_12_gram28 : Tree 12 := .close 35 0xb783b342324187b0213043204210b783b043704332414031b34021304320b06232414031402121402130432070b46043b062324140312130432063a774a6b465b2654265a654
private theorem box12864_12_gram28_checked : box12864_12_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram28_run (by decide +kernel)

private def box12864_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram27_right.bind (run row12864Orientation.signs 32 0x74a57465758385735362635275a1324185b02130432063955164b0435362b062506261526132324140314021214021304320639551646043536261526132324140314021214021304320512085b686956395b465b26542655364536250623241403121304320))).map Grid.toRows)
private def box12864_12_gram29_run0 : Option (Grid 12) := box12864_12_gram29_run0Rows.map Grid.ofRows
private theorem box12864_12_gram29_run0_eq : (box12864_12_gram27_right.bind (run row12864Orientation.signs 32 0x74a57465758385735362635275a1324185b02130432063955164b0435362b062506261526132324140314021214021304320639551646043536261526132324140314021214021304320512085b686956395b465b26542655364536250623241403121304320)) = box12864_12_gram29_run0 := by decide +kernel

private def box12864_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram29_run0.bind (run row12864Orientation.signs 19 0x74a57465758385735362635275a1324185b02130432063955164b0435362b062506261526132))).map Grid.toRows)
private def box12864_12_gram29_run32 : Option (Grid 12) := box12864_12_gram29_run32Rows.map Grid.ofRows
private theorem box12864_12_gram29_run32_eq : (box12864_12_gram29_run0.bind (run row12864Orientation.signs 19 0x74a57465758385735362635275a1324185b02130432063955164b0435362b062506261526132)) = box12864_12_gram29_run32 := by decide +kernel

private theorem box12864_12_gram29_run : box12864_12_gram27_right.bind (run row12864Orientation.signs 51 0x74a57465758385735362635275a1324185b02130432063955164b0435362b062506261526132324140314021214021304320639551646043536261526132324140314021214021304320512085b686956395b465b26542655364536250623241403121304320) = box12864_12_gram29_run32 :=
  run_from_eq row12864Orientation.signs 32 19 0x74a57465758385735362635275a1324185b02130432063955164b0435362b062506261526132324140314021214021304320639551646043536261526132324140314021214021304320512085b686956395b465b26542655364536250623241403121304320 box12864_12_gram29_run0_eq (box12864_12_gram29_run32_eq)

def box12864_12_gram29 : Tree 12 := .close 51 0x74a57465758385735362635275a1324185b02130432063955164b0435362b062506261526132324140314021214021304320639551646043536261526132324140314021214021304320512085b686956395b465b26542655364536250623241403121304320
private theorem box12864_12_gram29_checked : box12864_12_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram29_run (by decide +kernel)

def box12864_12_gram27 : Tree 12 := .split 33 0x63a76043603232414031a32140212130432063a732414031a3212140213043203241403121304320324140312130432032414031432042654031432042b6b364a654 5 6 (83419985915749) box12864_12_gram28 box12864_12_gram29
private theorem box12864_12_gram27_checked : box12864_12_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram27_run box12864_12_gram27_left_eq box12864_12_gram27_right_eq box12864_12_gram28_checked box12864_12_gram29_checked

def box12864_12_gram19 : Tree 12 := .split 2 0xb1a2b265 4 6 (-49338460039981) box12864_12_gram20 box12864_12_gram27
private theorem box12864_12_gram19_checked : box12864_12_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram19_run box12864_12_gram19_left_eq box12864_12_gram19_right_eq box12864_12_gram20_checked box12864_12_gram27_checked

def box12864_12_gram17 : Tree 12 := .split 0 0x0 5 6 (64476044438652) box12864_12_gram18 box12864_12_gram19
private theorem box12864_12_gram17_checked : box12864_12_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram17_run box12864_12_gram17_left_eq box12864_12_gram17_right_eq box12864_12_gram18_checked box12864_12_gram19_checked

def box12864_12_gram5 : Tree 12 := .split 0 0x0 4 6 (-72088758595504) box12864_12_gram6 box12864_12_gram17
private theorem box12864_12_gram5_checked : box12864_12_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram5_run box12864_12_gram5_left_eq box12864_12_gram5_right_eq box12864_12_gram6_checked box12864_12_gram17_checked

private def box12864_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram4_right.bind (run row12864Orientation.signs 6 0x70838173b987879686959765))).map Grid.toRows)
private def box12864_12_gram30_run0 : Option (Grid 12) := box12864_12_gram30_run0Rows.map Grid.ofRows
private theorem box12864_12_gram30_run0_eq : (box12864_12_gram4_right.bind (run row12864Orientation.signs 6 0x70838173b987879686959765)) = box12864_12_gram30_run0 := by decide +kernel

private theorem box12864_12_gram30_run : box12864_12_gram4_right.bind (run row12864Orientation.signs 6 0x70838173b987879686959765) = box12864_12_gram30_run0 :=
  box12864_12_gram30_run0_eq

private def box12864_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram30_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box12864_12_gram30_left : Option (Grid 12) := box12864_12_gram30_leftRows.map Grid.ofRows
private theorem box12864_12_gram30_left_eq : splitChild? row12864Orientation.signs box12864_12_gram30_run0 0 0 4 6 (-72088758595504) false = box12864_12_gram30_left := by decide +kernel

private def box12864_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram30_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box12864_12_gram30_right : Option (Grid 12) := box12864_12_gram30_rightRows.map Grid.ofRows
private theorem box12864_12_gram30_right_eq : splitChild? row12864Orientation.signs box12864_12_gram30_run0 0 0 4 6 (-72088758595504) true = box12864_12_gram30_right := by decide +kernel

private def box12864_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram30_left.bind (run row12864Orientation.signs 32 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74a674657450735362324085b686b574a5b47575a4b0525042403142ba43b7508785b6b79674a5ba7575a4976474a575a474a57465b265426563b465a475645364))).map Grid.toRows)
private def box12864_12_gram31_run0 : Option (Grid 12) := box12864_12_gram31_run0Rows.map Grid.ofRows
private theorem box12864_12_gram31_run0_eq : (box12864_12_gram30_left.bind (run row12864Orientation.signs 32 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74a674657450735362324085b686b574a5b47575a4b0525042403142ba43b7508785b6b79674a5ba7575a4976474a575a474a57465b265426563b465a475645364)) = box12864_12_gram31_run0 := by decide +kernel

private def box12864_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram31_run0.bind (run row12864Orientation.signs 32 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74))).map Grid.toRows)
private def box12864_12_gram31_run32 : Option (Grid 12) := box12864_12_gram31_run32Rows.map Grid.ofRows
private theorem box12864_12_gram31_run32_eq : (box12864_12_gram31_run0.bind (run row12864Orientation.signs 32 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74)) = box12864_12_gram31_run32 := by decide +kernel

private def box12864_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram31_run32.bind (run row12864Orientation.signs 23 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4))).map Grid.toRows)
private def box12864_12_gram31_run64 : Option (Grid 12) := box12864_12_gram31_run64Rows.map Grid.ofRows
private theorem box12864_12_gram31_run64_eq : (box12864_12_gram31_run32.bind (run row12864Orientation.signs 23 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4)) = box12864_12_gram31_run64 := by decide +kernel

private theorem box12864_12_gram31_run : box12864_12_gram30_left.bind (run row12864Orientation.signs 87 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74a674657450735362324085b686b574a5b47575a4b0525042403142ba43b7508785b6b79674a5ba7575a4976474a575a474a57465b265426563b465a475645364) = box12864_12_gram31_run64 :=
  run_from_eq row12864Orientation.signs 32 55 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74a674657450735362324085b686b574a5b47575a4b0525042403142ba43b7508785b6b79674a5ba7575a4976474a575a474a57465b265426563b465a475645364 box12864_12_gram31_run0_eq (run_from_eq row12864Orientation.signs 32 23 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74 box12864_12_gram31_run32_eq (box12864_12_gram31_run64_eq))

def box12864_12_gram31 : Tree 12 := .close 87 0x813232418231432142b02130b420321021a9b09892b682b690a6907686b5a2953295b9759375b075b265426575a4a974a67495746574a96497645364a064a654a05490835362a062b9526052b04250423240213042ba85b692b686b574a5ba7564759375b265426563b475a4ba74a674657450735362324085b686b574a5b47575a4b0525042403142ba43b7508785b6b79674a5ba7575a4976474a575a474a57465b265426563b465a475645364
private theorem box12864_12_gram31_checked : box12864_12_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram31_run (by decide +kernel)

private theorem box12864_12_gram32_run : box12864_12_gram30_right.bind (run row12864Orientation.signs 0 0x0) = box12864_12_gram30_right :=
  run_from_zero row12864Orientation.signs 0 box12864_12_gram30_right

private def box12864_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram30_right 0 0 5 6 (133003127764581) false).map Grid.toRows)
private def box12864_12_gram32_left : Option (Grid 12) := box12864_12_gram32_leftRows.map Grid.ofRows
private theorem box12864_12_gram32_left_eq : splitChild? row12864Orientation.signs box12864_12_gram30_right 0 0 5 6 (133003127764581) false = box12864_12_gram32_left := by decide +kernel

private def box12864_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram30_right 0 0 5 6 (133003127764581) true).map Grid.toRows)
private def box12864_12_gram32_right : Option (Grid 12) := box12864_12_gram32_rightRows.map Grid.ofRows
private theorem box12864_12_gram32_right_eq : splitChild? row12864Orientation.signs box12864_12_gram30_right 0 0 5 6 (133003127764581) true = box12864_12_gram32_right := by decide +kernel

private def box12864_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram32_left.bind (run row12864Orientation.signs 6 0x85b686b585b686b585b6b265))).map Grid.toRows)
private def box12864_12_gram33_run0 : Option (Grid 12) := box12864_12_gram33_run0Rows.map Grid.ofRows
private theorem box12864_12_gram33_run0_eq : (box12864_12_gram32_left.bind (run row12864Orientation.signs 6 0x85b686b585b686b585b6b265)) = box12864_12_gram33_run0 := by decide +kernel

private theorem box12864_12_gram33_run : box12864_12_gram32_left.bind (run row12864Orientation.signs 6 0x85b686b585b686b585b6b265) = box12864_12_gram33_run0 :=
  box12864_12_gram33_run0_eq

private def box12864_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram33_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box12864_12_gram33_left : Option (Grid 12) := box12864_12_gram33_leftRows.map Grid.ofRows
private theorem box12864_12_gram33_left_eq : splitChild? row12864Orientation.signs box12864_12_gram33_run0 0 0 4 6 (-49338460039981) false = box12864_12_gram33_left := by decide +kernel

private def box12864_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram33_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box12864_12_gram33_right : Option (Grid 12) := box12864_12_gram33_rightRows.map Grid.ofRows
private theorem box12864_12_gram33_right_eq : splitChild? row12864Orientation.signs box12864_12_gram33_run0 0 0 4 6 (-49338460039981) true = box12864_12_gram33_right := by decide +kernel

private def box12864_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram33_left.bind (run row12864Orientation.signs 2 0xb3645364))).map Grid.toRows)
private def box12864_12_gram34_run0 : Option (Grid 12) := box12864_12_gram34_run0Rows.map Grid.ofRows
private theorem box12864_12_gram34_run0_eq : (box12864_12_gram33_left.bind (run row12864Orientation.signs 2 0xb3645364)) = box12864_12_gram34_run0 := by decide +kernel

private theorem box12864_12_gram34_run : box12864_12_gram33_left.bind (run row12864Orientation.signs 2 0xb3645364) = box12864_12_gram34_run0 :=
  box12864_12_gram34_run0_eq

private def box12864_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram34_run0 0 0 5 6 (117683527578713) false).map Grid.toRows)
private def box12864_12_gram34_left : Option (Grid 12) := box12864_12_gram34_leftRows.map Grid.ofRows
private theorem box12864_12_gram34_left_eq : splitChild? row12864Orientation.signs box12864_12_gram34_run0 0 0 5 6 (117683527578713) false = box12864_12_gram34_left := by decide +kernel

private def box12864_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram34_run0 0 0 5 6 (117683527578713) true).map Grid.toRows)
private def box12864_12_gram34_right : Option (Grid 12) := box12864_12_gram34_rightRows.map Grid.ofRows
private theorem box12864_12_gram34_right_eq : splitChild? row12864Orientation.signs box12864_12_gram34_run0 0 0 5 6 (117683527578713) true = box12864_12_gram34_right := by decide +kernel

private def box12864_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram34_left.bind (run row12864Orientation.signs 32 0x321032b5b365635421838173875353623241213032b5639553623241213082b686b563955362324121306395536232412130432085b6324121303241426563b442b6b465b265))).map Grid.toRows)
private def box12864_12_gram35_run0 : Option (Grid 12) := box12864_12_gram35_run0Rows.map Grid.ofRows
private theorem box12864_12_gram35_run0_eq : (box12864_12_gram34_left.bind (run row12864Orientation.signs 32 0x321032b5b365635421838173875353623241213032b5639553623241213082b686b563955362324121306395536232412130432085b6324121303241426563b442b6b465b265)) = box12864_12_gram35_run0 := by decide +kernel

private def box12864_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram35_run0.bind (run row12864Orientation.signs 3 0x321032b5b365))).map Grid.toRows)
private def box12864_12_gram35_run32 : Option (Grid 12) := box12864_12_gram35_run32Rows.map Grid.ofRows
private theorem box12864_12_gram35_run32_eq : (box12864_12_gram35_run0.bind (run row12864Orientation.signs 3 0x321032b5b365)) = box12864_12_gram35_run32 := by decide +kernel

private theorem box12864_12_gram35_run : box12864_12_gram34_left.bind (run row12864Orientation.signs 35 0x321032b5b365635421838173875353623241213032b5639553623241213082b686b563955362324121306395536232412130432085b6324121303241426563b442b6b465b265) = box12864_12_gram35_run32 :=
  run_from_eq row12864Orientation.signs 32 3 0x321032b5b365635421838173875353623241213032b5639553623241213082b686b563955362324121306395536232412130432085b6324121303241426563b442b6b465b265 box12864_12_gram35_run0_eq (box12864_12_gram35_run32_eq)

def box12864_12_gram35 : Tree 12 := .close 35 0x321032b5b365635421838173875353623241213032b5639553623241213082b686b563955362324121306395536232412130432085b6324121303241426563b442b6b465b265
private theorem box12864_12_gram35_checked : box12864_12_gram35.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram35_run (by decide +kernel)

private def box12864_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram34_right.bind (run row12864Orientation.signs 11 0x823121303210218782b6879686b572b586959765b265))).map Grid.toRows)
private def box12864_12_gram36_run0 : Option (Grid 12) := box12864_12_gram36_run0Rows.map Grid.ofRows
private theorem box12864_12_gram36_run0_eq : (box12864_12_gram34_right.bind (run row12864Orientation.signs 11 0x823121303210218782b6879686b572b586959765b265)) = box12864_12_gram36_run0 := by decide +kernel

private theorem box12864_12_gram36_run : box12864_12_gram34_right.bind (run row12864Orientation.signs 11 0x823121303210218782b6879686b572b586959765b265) = box12864_12_gram36_run0 :=
  box12864_12_gram36_run0_eq

def box12864_12_gram36 : Tree 12 := .close 11 0x823121303210218782b6879686b572b586959765b265
private theorem box12864_12_gram36_checked : box12864_12_gram36.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram36_run (by decide +kernel)

def box12864_12_gram34 : Tree 12 := .split 2 0xb3645364 5 6 (117683527578713) box12864_12_gram35 box12864_12_gram36
private theorem box12864_12_gram34_checked : box12864_12_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram34_run box12864_12_gram34_left_eq box12864_12_gram34_right_eq box12864_12_gram35_checked box12864_12_gram36_checked

private def box12864_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram33_right.bind (run row12864Orientation.signs 32 0x54a774a574657564758074a5708587535362506275a132417580213051206395604353625062324140312130432063956043536232414031213043206395536232414031213043206395536232414031213043206395324140312130432053b7426532414031432042b65364))).map Grid.toRows)
private def box12864_12_gram37_run0 : Option (Grid 12) := box12864_12_gram37_run0Rows.map Grid.ofRows
private theorem box12864_12_gram37_run0_eq : (box12864_12_gram33_right.bind (run row12864Orientation.signs 32 0x54a774a574657564758074a5708587535362506275a132417580213051206395604353625062324140312130432063956043536232414031213043206395536232414031213043206395536232414031213043206395324140312130432053b7426532414031432042b65364)) = box12864_12_gram37_run0 := by decide +kernel

private def box12864_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram37_run0.bind (run row12864Orientation.signs 22 0x54a774a574657564758074a5708587535362506275a132417580213051206395604353625062324140312130))).map Grid.toRows)
private def box12864_12_gram37_run32 : Option (Grid 12) := box12864_12_gram37_run32Rows.map Grid.ofRows
private theorem box12864_12_gram37_run32_eq : (box12864_12_gram37_run0.bind (run row12864Orientation.signs 22 0x54a774a574657564758074a5708587535362506275a132417580213051206395604353625062324140312130)) = box12864_12_gram37_run32 := by decide +kernel

private theorem box12864_12_gram37_run : box12864_12_gram33_right.bind (run row12864Orientation.signs 54 0x54a774a574657564758074a5708587535362506275a132417580213051206395604353625062324140312130432063956043536232414031213043206395536232414031213043206395536232414031213043206395324140312130432053b7426532414031432042b65364) = box12864_12_gram37_run32 :=
  run_from_eq row12864Orientation.signs 32 22 0x54a774a574657564758074a5708587535362506275a132417580213051206395604353625062324140312130432063956043536232414031213043206395536232414031213043206395536232414031213043206395324140312130432053b7426532414031432042b65364 box12864_12_gram37_run0_eq (box12864_12_gram37_run32_eq)

def box12864_12_gram37 : Tree 12 := .close 54 0x54a774a574657564758074a5708587535362506275a132417580213051206395604353625062324140312130432063956043536232414031213043206395536232414031213043206395536232414031213043206395324140312130432053b7426532414031432042b65364
private theorem box12864_12_gram37_checked : box12864_12_gram37.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram37_run (by decide +kernel)

def box12864_12_gram33 : Tree 12 := .split 6 0x85b686b585b686b585b6b265 4 6 (-49338460039981) box12864_12_gram34 box12864_12_gram37
private theorem box12864_12_gram33_checked : box12864_12_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram33_run box12864_12_gram33_left_eq box12864_12_gram33_right_eq box12864_12_gram34_checked box12864_12_gram37_checked

private def box12864_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram32_right.bind (run row12864Orientation.signs 2 0x90879765))).map Grid.toRows)
private def box12864_12_gram38_run0 : Option (Grid 12) := box12864_12_gram38_run0Rows.map Grid.ofRows
private theorem box12864_12_gram38_run0_eq : (box12864_12_gram32_right.bind (run row12864Orientation.signs 2 0x90879765)) = box12864_12_gram38_run0 := by decide +kernel

private theorem box12864_12_gram38_run : box12864_12_gram32_right.bind (run row12864Orientation.signs 2 0x90879765) = box12864_12_gram38_run0 :=
  box12864_12_gram38_run0_eq

def box12864_12_gram38 : Tree 12 := .close 2 0x90879765
private theorem box12864_12_gram38_checked : box12864_12_gram38.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram38_run (by decide +kernel)

def box12864_12_gram32 : Tree 12 := .split 0 0x0 5 6 (133003127764581) box12864_12_gram33 box12864_12_gram38
private theorem box12864_12_gram32_checked : box12864_12_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram32_run box12864_12_gram32_left_eq box12864_12_gram32_right_eq box12864_12_gram33_checked box12864_12_gram38_checked

def box12864_12_gram30 : Tree 12 := .split 6 0x70838173b987879686959765 4 6 (-72088758595504) box12864_12_gram31 box12864_12_gram32
private theorem box12864_12_gram30_checked : box12864_12_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram30_run box12864_12_gram30_left_eq box12864_12_gram30_right_eq box12864_12_gram31_checked box12864_12_gram32_checked

def box12864_12_gram4 : Tree 12 := .split 0 0x0 5 6 (102363927392846) box12864_12_gram5 box12864_12_gram30
theorem box12864_12_gram4_checked : box12864_12_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_12_gram4_run box12864_12_gram4_left_eq box12864_12_gram4_right_eq box12864_12_gram5_checked box12864_12_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
