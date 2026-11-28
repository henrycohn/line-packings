module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06.Bounds

/-! # Gram checks for row 30612 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30612_6_gram14_run : box30612_6_gram0_right.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram0_right :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram0_right

private def box30612_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram0_right 0 0 8 9 (113807947509048) false).map Grid.toRows)
private def box30612_6_gram14_left : Option (Grid 12) := box30612_6_gram14_leftRows.map Grid.ofRows
private theorem box30612_6_gram14_left_eq : splitChild? row30612Orientation.signs box30612_6_gram0_right 0 0 8 9 (113807947509048) false = box30612_6_gram14_left := by decide +kernel

private def box30612_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram0_right 0 0 8 9 (113807947509048) true).map Grid.toRows)
private def box30612_6_gram14_right : Option (Grid 12) := box30612_6_gram14_rightRows.map Grid.ofRows
private theorem box30612_6_gram14_right_eq : splitChild? row30612Orientation.signs box30612_6_gram0_right 0 0 8 9 (113807947509048) true = box30612_6_gram14_right := by decide +kernel

private theorem box30612_6_gram15_run : box30612_6_gram14_left.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram14_left :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram14_left

private def box30612_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram14_left 0 0 8 10 (-71446237879839) false).map Grid.toRows)
private def box30612_6_gram15_left : Option (Grid 12) := box30612_6_gram15_leftRows.map Grid.ofRows
private theorem box30612_6_gram15_left_eq : splitChild? row30612Orientation.signs box30612_6_gram14_left 0 0 8 10 (-71446237879839) false = box30612_6_gram15_left := by decide +kernel

private def box30612_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram14_left 0 0 8 10 (-71446237879839) true).map Grid.toRows)
private def box30612_6_gram15_right : Option (Grid 12) := box30612_6_gram15_rightRows.map Grid.ofRows
private theorem box30612_6_gram15_right_eq : splitChild? row30612Orientation.signs box30612_6_gram14_left 0 0 8 10 (-71446237879839) true = box30612_6_gram15_right := by decide +kernel

private theorem box30612_6_gram16_run : box30612_6_gram15_left.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram15_left :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram15_left

private def box30612_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram15_left 0 0 8 9 (70745119805688) false).map Grid.toRows)
private def box30612_6_gram16_left : Option (Grid 12) := box30612_6_gram16_leftRows.map Grid.ofRows
private theorem box30612_6_gram16_left_eq : splitChild? row30612Orientation.signs box30612_6_gram15_left 0 0 8 9 (70745119805688) false = box30612_6_gram16_left := by decide +kernel

private def box30612_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram15_left 0 0 8 9 (70745119805688) true).map Grid.toRows)
private def box30612_6_gram16_right : Option (Grid 12) := box30612_6_gram16_rightRows.map Grid.ofRows
private theorem box30612_6_gram16_right_eq : splitChild? row30612Orientation.signs box30612_6_gram15_left 0 0 8 9 (70745119805688) true = box30612_6_gram16_right := by decide +kernel

private def box30612_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram16_left.bind (run row30612Orientation.signs 2 0xb983b398))).map Grid.toRows)
private def box30612_6_gram17_run0 : Option (Grid 12) := box30612_6_gram17_run0Rows.map Grid.ofRows
private theorem box30612_6_gram17_run0_eq : (box30612_6_gram16_left.bind (run row30612Orientation.signs 2 0xb983b398)) = box30612_6_gram17_run0 := by decide +kernel

private theorem box30612_6_gram17_run : box30612_6_gram16_left.bind (run row30612Orientation.signs 2 0xb983b398) = box30612_6_gram17_run0 :=
  box30612_6_gram17_run0_eq

def box30612_6_gram17 : Tree 12 := .close 2 0xb983b398
private theorem box30612_6_gram17_checked : box30612_6_gram17.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram17_run (by decide +kernel)

private theorem box30612_6_gram18_run : box30612_6_gram16_right.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram16_right :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram16_right

private def box30612_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram16_right 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box30612_6_gram18_left : Option (Grid 12) := box30612_6_gram18_leftRows.map Grid.ofRows
private theorem box30612_6_gram18_left_eq : splitChild? row30612Orientation.signs box30612_6_gram16_right 0 0 8 10 (-93328210768595) false = box30612_6_gram18_left := by decide +kernel

private def box30612_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram16_right 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box30612_6_gram18_right : Option (Grid 12) := box30612_6_gram18_rightRows.map Grid.ofRows
private theorem box30612_6_gram18_right_eq : splitChild? row30612Orientation.signs box30612_6_gram16_right 0 0 8 10 (-93328210768595) true = box30612_6_gram18_right := by decide +kernel

private def box30612_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram18_left.bind (run row30612Orientation.signs 2 0x85a782a7))).map Grid.toRows)
private def box30612_6_gram19_run0 : Option (Grid 12) := box30612_6_gram19_run0Rows.map Grid.ofRows
private theorem box30612_6_gram19_run0_eq : (box30612_6_gram18_left.bind (run row30612Orientation.signs 2 0x85a782a7)) = box30612_6_gram19_run0 := by decide +kernel

private theorem box30612_6_gram19_run : box30612_6_gram18_left.bind (run row30612Orientation.signs 2 0x85a782a7) = box30612_6_gram19_run0 :=
  box30612_6_gram19_run0_eq

private def box30612_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram19_run0 0 0 8 9 (92276533657368) false).map Grid.toRows)
private def box30612_6_gram19_left : Option (Grid 12) := box30612_6_gram19_leftRows.map Grid.ofRows
private theorem box30612_6_gram19_left_eq : splitChild? row30612Orientation.signs box30612_6_gram19_run0 0 0 8 9 (92276533657368) false = box30612_6_gram19_left := by decide +kernel

private def box30612_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram19_run0 0 0 8 9 (92276533657368) true).map Grid.toRows)
private def box30612_6_gram19_right : Option (Grid 12) := box30612_6_gram19_rightRows.map Grid.ofRows
private theorem box30612_6_gram19_right_eq : splitChild? row30612Orientation.signs box30612_6_gram19_run0 0 0 8 9 (92276533657368) true = box30612_6_gram19_right := by decide +kernel

private def box30612_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram19_left.bind (run row30612Orientation.signs 2 0xb3988297))).map Grid.toRows)
private def box30612_6_gram20_run0 : Option (Grid 12) := box30612_6_gram20_run0Rows.map Grid.ofRows
private theorem box30612_6_gram20_run0_eq : (box30612_6_gram19_left.bind (run row30612Orientation.signs 2 0xb3988297)) = box30612_6_gram20_run0 := by decide +kernel

private theorem box30612_6_gram20_run : box30612_6_gram19_left.bind (run row30612Orientation.signs 2 0xb3988297) = box30612_6_gram20_run0 :=
  box30612_6_gram20_run0_eq

private def box30612_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram20_run0 0 0 8 10 (-104269197212973) false).map Grid.toRows)
private def box30612_6_gram20_left : Option (Grid 12) := box30612_6_gram20_leftRows.map Grid.ofRows
private theorem box30612_6_gram20_left_eq : splitChild? row30612Orientation.signs box30612_6_gram20_run0 0 0 8 10 (-104269197212973) false = box30612_6_gram20_left := by decide +kernel

private def box30612_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram20_run0 0 0 8 10 (-104269197212973) true).map Grid.toRows)
private def box30612_6_gram20_right : Option (Grid 12) := box30612_6_gram20_rightRows.map Grid.ofRows
private theorem box30612_6_gram20_right_eq : splitChild? row30612Orientation.signs box30612_6_gram20_run0 0 0 8 10 (-104269197212973) true = box30612_6_gram20_right := by decide +kernel

private def box30612_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram20_left.bind (run row30612Orientation.signs 6 0xb68386a7764373b974a873a8))).map Grid.toRows)
private def box30612_6_gram21_run0 : Option (Grid 12) := box30612_6_gram21_run0Rows.map Grid.ofRows
private theorem box30612_6_gram21_run0_eq : (box30612_6_gram20_left.bind (run row30612Orientation.signs 6 0xb68386a7764373b974a873a8)) = box30612_6_gram21_run0 := by decide +kernel

private theorem box30612_6_gram21_run : box30612_6_gram20_left.bind (run row30612Orientation.signs 6 0xb68386a7764373b974a873a8) = box30612_6_gram21_run0 :=
  box30612_6_gram21_run0_eq

private def box30612_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram21_run0 0 0 8 9 (81510826731528) false).map Grid.toRows)
private def box30612_6_gram21_left : Option (Grid 12) := box30612_6_gram21_leftRows.map Grid.ofRows
private theorem box30612_6_gram21_left_eq : splitChild? row30612Orientation.signs box30612_6_gram21_run0 0 0 8 9 (81510826731528) false = box30612_6_gram21_left := by decide +kernel

private def box30612_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram21_run0 0 0 8 9 (81510826731528) true).map Grid.toRows)
private def box30612_6_gram21_right : Option (Grid 12) := box30612_6_gram21_rightRows.map Grid.ofRows
private theorem box30612_6_gram21_right_eq : splitChild? row30612Orientation.signs box30612_6_gram21_run0 0 0 8 9 (81510826731528) true = box30612_6_gram21_right := by decide +kernel

private def box30612_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram21_left.bind (run row30612Orientation.signs 21 0x213032b921a8b2988297a28731a6a386a286928681a4a184a163816386b982b986a997a8a398b2988297))).map Grid.toRows)
private def box30612_6_gram22_run0 : Option (Grid 12) := box30612_6_gram22_run0Rows.map Grid.ofRows
private theorem box30612_6_gram22_run0_eq : (box30612_6_gram21_left.bind (run row30612Orientation.signs 21 0x213032b921a8b2988297a28731a6a386a286928681a4a184a163816386b982b986a997a8a398b2988297)) = box30612_6_gram22_run0 := by decide +kernel

private theorem box30612_6_gram22_run : box30612_6_gram21_left.bind (run row30612Orientation.signs 21 0x213032b921a8b2988297a28731a6a386a286928681a4a184a163816386b982b986a997a8a398b2988297) = box30612_6_gram22_run0 :=
  box30612_6_gram22_run0_eq

def box30612_6_gram22 : Tree 12 := .close 21 0x213032b921a8b2988297a28731a6a386a286928681a4a184a163816386b982b986a997a8a398b2988297
private theorem box30612_6_gram22_checked : box30612_6_gram22.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram22_run (by decide +kernel)

private def box30612_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram21_right.bind (run row30612Orientation.signs 32 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184b0839083a1638063715376a280618160316053ba86b963b986a7a387a28781a471a47684b683a1638063316086b963b982b932b994a8b798b498b398a3987398))).map Grid.toRows)
private def box30612_6_gram23_run0 : Option (Grid 12) := box30612_6_gram23_run0Rows.map Grid.ofRows
private theorem box30612_6_gram23_run0_eq : (box30612_6_gram21_right.bind (run row30612Orientation.signs 32 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184b0839083a1638063715376a280618160316053ba86b963b986a7a387a28781a471a47684b683a1638063316086b963b982b932b994a8b798b498b398a3987398)) = box30612_6_gram23_run0 := by decide +kernel

private def box30612_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram23_run0.bind (run row30612Orientation.signs 32 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184))).map Grid.toRows)
private def box30612_6_gram23_run32 : Option (Grid 12) := box30612_6_gram23_run32Rows.map Grid.ofRows
private theorem box30612_6_gram23_run32_eq : (box30612_6_gram23_run0.bind (run row30612Orientation.signs 32 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184)) = box30612_6_gram23_run32 := by decide +kernel

private def box30612_6_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram23_run32.bind (run row30612Orientation.signs 6 0x9162615291429271972142b0))).map Grid.toRows)
private def box30612_6_gram23_run64 : Option (Grid 12) := box30612_6_gram23_run64Rows.map Grid.ofRows
private theorem box30612_6_gram23_run64_eq : (box30612_6_gram23_run32.bind (run row30612Orientation.signs 6 0x9162615291429271972142b0)) = box30612_6_gram23_run64 := by decide +kernel

private theorem box30612_6_gram23_run : box30612_6_gram21_right.bind (run row30612Orientation.signs 70 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184b0839083a1638063715376a280618160316053ba86b963b986a7a387a28781a471a47684b683a1638063316086b963b982b932b994a8b798b498b398a3987398) = box30612_6_gram23_run64 :=
  run_from_eq row30612Orientation.signs 32 38 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184b0839083a1638063715376a280618160316053ba86b963b986a7a387a28781a471a47684b683a1638063316086b963b982b932b994a8b798b498b398a3987398 box30612_6_gram23_run0_eq (run_from_eq row30612Orientation.signs 32 6 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184 box30612_6_gram23_run32_eq (box30612_6_gram23_run64_eq))

def box30612_6_gram23 : Tree 12 := .close 70 0x9162615291429271972142b071b021b0917021707120b17571a4a184b09390837083a16370b29082806121b081609130213082b931b8b29821b786a78297428792a69186b17581a471a4a184b0839083a1638063715376a280618160316053ba86b963b986a7a387a28781a471a47684b683a1638063316086b963b982b932b994a8b798b498b398a3987398
private theorem box30612_6_gram23_checked : box30612_6_gram23.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram23_run (by decide +kernel)

def box30612_6_gram21 : Tree 12 := .split 6 0xb68386a7764373b974a873a8 8 9 (81510826731528) box30612_6_gram22 box30612_6_gram23
private theorem box30612_6_gram21_checked : box30612_6_gram21.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram21_run box30612_6_gram21_left_eq box30612_6_gram21_right_eq box30612_6_gram22_checked box30612_6_gram23_checked

private def box30612_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram20_right.bind (run row30612Orientation.signs 3 0xa2b7b7a8a287))).map Grid.toRows)
private def box30612_6_gram24_run0 : Option (Grid 12) := box30612_6_gram24_run0Rows.map Grid.ofRows
private theorem box30612_6_gram24_run0_eq : (box30612_6_gram20_right.bind (run row30612Orientation.signs 3 0xa2b7b7a8a287)) = box30612_6_gram24_run0 := by decide +kernel

private theorem box30612_6_gram24_run : box30612_6_gram20_right.bind (run row30612Orientation.signs 3 0xa2b7b7a8a287) = box30612_6_gram24_run0 :=
  box30612_6_gram24_run0_eq

private def box30612_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram24_run0 0 0 8 9 (81510826731528) false).map Grid.toRows)
private def box30612_6_gram24_left : Option (Grid 12) := box30612_6_gram24_leftRows.map Grid.ofRows
private theorem box30612_6_gram24_left_eq : splitChild? row30612Orientation.signs box30612_6_gram24_run0 0 0 8 9 (81510826731528) false = box30612_6_gram24_left := by decide +kernel

private def box30612_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram24_run0 0 0 8 9 (81510826731528) true).map Grid.toRows)
private def box30612_6_gram24_right : Option (Grid 12) := box30612_6_gram24_rightRows.map Grid.ofRows
private theorem box30612_6_gram24_right_eq : splitChild? row30612Orientation.signs box30612_6_gram24_run0 0 0 8 9 (81510826731528) true = box30612_6_gram24_right := by decide +kernel

private def box30612_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram24_left.bind (run row30612Orientation.signs 4 0xa2b8ba98a2988297))).map Grid.toRows)
private def box30612_6_gram25_run0 : Option (Grid 12) := box30612_6_gram25_run0Rows.map Grid.ofRows
private theorem box30612_6_gram25_run0_eq : (box30612_6_gram24_left.bind (run row30612Orientation.signs 4 0xa2b8ba98a2988297)) = box30612_6_gram25_run0 := by decide +kernel

private theorem box30612_6_gram25_run : box30612_6_gram24_left.bind (run row30612Orientation.signs 4 0xa2b8ba98a2988297) = box30612_6_gram25_run0 :=
  box30612_6_gram25_run0_eq

def box30612_6_gram25 : Tree 12 := .close 4 0xa2b8ba98a2988297
private theorem box30612_6_gram25_checked : box30612_6_gram25.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram25_run (by decide +kernel)

private def box30612_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram24_right.bind (run row30612Orientation.signs 30 0x321032b921a8a29882a7a28792a681a631a6a386a286a186a184816382b986a9b29886a7829781a476a286b9a287b683a16382b9a39886a792a676a2))).map Grid.toRows)
private def box30612_6_gram26_run0 : Option (Grid 12) := box30612_6_gram26_run0Rows.map Grid.ofRows
private theorem box30612_6_gram26_run0_eq : (box30612_6_gram24_right.bind (run row30612Orientation.signs 30 0x321032b921a8a29882a7a28792a681a631a6a386a286a186a184816382b986a9b29886a7829781a476a286b9a287b683a16382b9a39886a792a676a2)) = box30612_6_gram26_run0 := by decide +kernel

private theorem box30612_6_gram26_run : box30612_6_gram24_right.bind (run row30612Orientation.signs 30 0x321032b921a8a29882a7a28792a681a631a6a386a286a186a184816382b986a9b29886a7829781a476a286b9a287b683a16382b9a39886a792a676a2) = box30612_6_gram26_run0 :=
  box30612_6_gram26_run0_eq

def box30612_6_gram26 : Tree 12 := .close 30 0x321032b921a8a29882a7a28792a681a631a6a386a286a186a184816382b986a9b29886a7829781a476a286b9a287b683a16382b9a39886a792a676a2
private theorem box30612_6_gram26_checked : box30612_6_gram26.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram26_run (by decide +kernel)

def box30612_6_gram24 : Tree 12 := .split 3 0xa2b7b7a8a287 8 9 (81510826731528) box30612_6_gram25 box30612_6_gram26
private theorem box30612_6_gram24_checked : box30612_6_gram24.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram24_run box30612_6_gram24_left_eq box30612_6_gram24_right_eq box30612_6_gram25_checked box30612_6_gram26_checked

def box30612_6_gram20 : Tree 12 := .split 2 0xb3988297 8 10 (-104269197212973) box30612_6_gram21 box30612_6_gram24
private theorem box30612_6_gram20_checked : box30612_6_gram20.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram20_run box30612_6_gram20_left_eq box30612_6_gram20_right_eq box30612_6_gram21_checked box30612_6_gram24_checked

private def box30612_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram19_right.bind (run row30612Orientation.signs 27 0x85b963b9b683806386b963b9b68363b995b8b68363b982b9b68363b9b68363b9b68363b9b68386a792a676a295a2a28782b9b398a398))).map Grid.toRows)
private def box30612_6_gram27_run0 : Option (Grid 12) := box30612_6_gram27_run0Rows.map Grid.ofRows
private theorem box30612_6_gram27_run0_eq : (box30612_6_gram19_right.bind (run row30612Orientation.signs 27 0x85b963b9b683806386b963b9b68363b995b8b68363b982b9b68363b9b68363b9b68363b9b68386a792a676a295a2a28782b9b398a398)) = box30612_6_gram27_run0 := by decide +kernel

private theorem box30612_6_gram27_run : box30612_6_gram19_right.bind (run row30612Orientation.signs 27 0x85b963b9b683806386b963b9b68363b995b8b68363b982b9b68363b9b68363b9b68363b9b68386a792a676a295a2a28782b9b398a398) = box30612_6_gram27_run0 :=
  box30612_6_gram27_run0_eq

private def box30612_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram27_run0 0 0 8 10 (-104269197212973) false).map Grid.toRows)
private def box30612_6_gram27_left : Option (Grid 12) := box30612_6_gram27_leftRows.map Grid.ofRows
private theorem box30612_6_gram27_left_eq : splitChild? row30612Orientation.signs box30612_6_gram27_run0 0 0 8 10 (-104269197212973) false = box30612_6_gram27_left := by decide +kernel

private def box30612_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram27_run0 0 0 8 10 (-104269197212973) true).map Grid.toRows)
private def box30612_6_gram27_right : Option (Grid 12) := box30612_6_gram27_rightRows.map Grid.ofRows
private theorem box30612_6_gram27_right_eq : splitChild? row30612Orientation.signs box30612_6_gram27_run0 0 0 8 10 (-104269197212973) true = box30612_6_gram27_right := by decide +kernel

private def box30612_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram27_left.bind (run row30612Orientation.signs 32 0x718481748193916371629142423131603240213063b932b931b8429792a6b695b175917581a471a4a184b1a3a163816376a2316063b995b8b7a894a874a821a8a39886a785a7a287b18581a4a184b683a16381603160))).map Grid.toRows)
private def box30612_6_gram28_run0 : Option (Grid 12) := box30612_6_gram28_run0Rows.map Grid.ofRows
private theorem box30612_6_gram28_run0_eq : (box30612_6_gram27_left.bind (run row30612Orientation.signs 32 0x718481748193916371629142423131603240213063b932b931b8429792a6b695b175917581a471a4a184b1a3a163816376a2316063b995b8b7a894a874a821a8a39886a785a7a287b18581a4a184b683a16381603160)) = box30612_6_gram28_run0 := by decide +kernel

private def box30612_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram28_run0.bind (run row30612Orientation.signs 11 0x718481748193916371629142423131603240213063b9))).map Grid.toRows)
private def box30612_6_gram28_run32 : Option (Grid 12) := box30612_6_gram28_run32Rows.map Grid.ofRows
private theorem box30612_6_gram28_run32_eq : (box30612_6_gram28_run0.bind (run row30612Orientation.signs 11 0x718481748193916371629142423131603240213063b9)) = box30612_6_gram28_run32 := by decide +kernel

private theorem box30612_6_gram28_run : box30612_6_gram27_left.bind (run row30612Orientation.signs 43 0x718481748193916371629142423131603240213063b932b931b8429792a6b695b175917581a471a4a184b1a3a163816376a2316063b995b8b7a894a874a821a8a39886a785a7a287b18581a4a184b683a16381603160) = box30612_6_gram28_run32 :=
  run_from_eq row30612Orientation.signs 32 11 0x718481748193916371629142423131603240213063b932b931b8429792a6b695b175917581a471a4a184b1a3a163816376a2316063b995b8b7a894a874a821a8a39886a785a7a287b18581a4a184b683a16381603160 box30612_6_gram28_run0_eq (box30612_6_gram28_run32_eq)

def box30612_6_gram28 : Tree 12 := .close 43 0x718481748193916371629142423131603240213063b932b931b8429792a6b695b175917581a471a4a184b1a3a163816376a2316063b995b8b7a894a874a821a8a39886a785a7a287b18581a4a184b683a16381603160
private theorem box30612_6_gram28_checked : box30612_6_gram28.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram28_run (by decide +kernel)

private def box30612_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram27_right.bind (run row30612Orientation.signs 32 0xa287b17571a4a18470b2b0428160b083a163806380613160423086b963b932b9b18581a4b683a1638160316085b963b954a74287b68395b8b7a8b4a894a874a873a8a39886a78297))).map Grid.toRows)
private def box30612_6_gram29_run0 : Option (Grid 12) := box30612_6_gram29_run0Rows.map Grid.ofRows
private theorem box30612_6_gram29_run0_eq : (box30612_6_gram27_right.bind (run row30612Orientation.signs 32 0xa287b17571a4a18470b2b0428160b083a163806380613160423086b963b932b9b18581a4b683a1638160316085b963b954a74287b68395b8b7a8b4a894a874a873a8a39886a78297)) = box30612_6_gram29_run0 := by decide +kernel

private def box30612_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram29_run0.bind (run row30612Orientation.signs 4 0xa287b17571a4a184))).map Grid.toRows)
private def box30612_6_gram29_run32 : Option (Grid 12) := box30612_6_gram29_run32Rows.map Grid.ofRows
private theorem box30612_6_gram29_run32_eq : (box30612_6_gram29_run0.bind (run row30612Orientation.signs 4 0xa287b17571a4a184)) = box30612_6_gram29_run32 := by decide +kernel

private theorem box30612_6_gram29_run : box30612_6_gram27_right.bind (run row30612Orientation.signs 36 0xa287b17571a4a18470b2b0428160b083a163806380613160423086b963b932b9b18581a4b683a1638160316085b963b954a74287b68395b8b7a8b4a894a874a873a8a39886a78297) = box30612_6_gram29_run32 :=
  run_from_eq row30612Orientation.signs 32 4 0xa287b17571a4a18470b2b0428160b083a163806380613160423086b963b932b9b18581a4b683a1638160316085b963b954a74287b68395b8b7a8b4a894a874a873a8a39886a78297 box30612_6_gram29_run0_eq (box30612_6_gram29_run32_eq)

private def box30612_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram29_run32 0 0 8 9 (103042240583208) false).map Grid.toRows)
private def box30612_6_gram29_left : Option (Grid 12) := box30612_6_gram29_leftRows.map Grid.ofRows
private theorem box30612_6_gram29_left_eq : splitChild? row30612Orientation.signs box30612_6_gram29_run32 0 0 8 9 (103042240583208) false = box30612_6_gram29_left := by decide +kernel

private def box30612_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram29_run32 0 0 8 9 (103042240583208) true).map Grid.toRows)
private def box30612_6_gram29_right : Option (Grid 12) := box30612_6_gram29_rightRows.map Grid.ofRows
private theorem box30612_6_gram29_right_eq : splitChild? row30612Orientation.signs box30612_6_gram29_run32 0 0 8 9 (103042240583208) true = box30612_6_gram29_right := by decide +kernel

private def box30612_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram29_left.bind (run row30612Orientation.signs 32 0xb183816331b2b17261728142b2718271327173514251543171b08160316061302130321053b831b876a854a821b74287b17581a471a47094a184b1a3b0839083a16381638063316085ba86b985b963b982b932b995b8b798b398a398829792a6))).map Grid.toRows)
private def box30612_6_gram30_run0 : Option (Grid 12) := box30612_6_gram30_run0Rows.map Grid.ofRows
private theorem box30612_6_gram30_run0_eq : (box30612_6_gram29_left.bind (run row30612Orientation.signs 32 0xb183816331b2b17261728142b2718271327173514251543171b08160316061302130321053b831b876a854a821b74287b17581a471a47094a184b1a3b0839083a16381638063316085ba86b985b963b982b932b995b8b798b398a398829792a6)) = box30612_6_gram30_run0 := by decide +kernel

private def box30612_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram30_run0.bind (run row30612Orientation.signs 16 0xb183816331b2b17261728142b2718271327173514251543171b0816031606130))).map Grid.toRows)
private def box30612_6_gram30_run32 : Option (Grid 12) := box30612_6_gram30_run32Rows.map Grid.ofRows
private theorem box30612_6_gram30_run32_eq : (box30612_6_gram30_run0.bind (run row30612Orientation.signs 16 0xb183816331b2b17261728142b2718271327173514251543171b0816031606130)) = box30612_6_gram30_run32 := by decide +kernel

private theorem box30612_6_gram30_run : box30612_6_gram29_left.bind (run row30612Orientation.signs 48 0xb183816331b2b17261728142b2718271327173514251543171b08160316061302130321053b831b876a854a821b74287b17581a471a47094a184b1a3b0839083a16381638063316085ba86b985b963b982b932b995b8b798b398a398829792a6) = box30612_6_gram30_run32 :=
  run_from_eq row30612Orientation.signs 32 16 0xb183816331b2b17261728142b2718271327173514251543171b08160316061302130321053b831b876a854a821b74287b17581a471a47094a184b1a3b0839083a16381638063316085ba86b985b963b982b932b995b8b798b398a398829792a6 box30612_6_gram30_run0_eq (box30612_6_gram30_run32_eq)

def box30612_6_gram30 : Tree 12 := .close 48 0xb183816331b2b17261728142b2718271327173514251543171b08160316061302130321053b831b876a854a821b74287b17581a471a47094a184b1a3b0839083a16381638063316085ba86b985b963b982b932b995b8b798b398a398829792a6
private theorem box30612_6_gram30_checked : box30612_6_gram30.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram30_run (by decide +kernel)

private def box30612_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram29_right.bind (run row30612Orientation.signs 24 0x817585a481a471a4a184a563a16381636153a3b1537154317160316085ba53ba85b9a3b963b931b8b398a39870949083))).map Grid.toRows)
private def box30612_6_gram31_run0 : Option (Grid 12) := box30612_6_gram31_run0Rows.map Grid.ofRows
private theorem box30612_6_gram31_run0_eq : (box30612_6_gram29_right.bind (run row30612Orientation.signs 24 0x817585a481a471a4a184a563a16381636153a3b1537154317160316085ba53ba85b9a3b963b931b8b398a39870949083)) = box30612_6_gram31_run0 := by decide +kernel

private theorem box30612_6_gram31_run : box30612_6_gram29_right.bind (run row30612Orientation.signs 24 0x817585a481a471a4a184a563a16381636153a3b1537154317160316085ba53ba85b9a3b963b931b8b398a39870949083) = box30612_6_gram31_run0 :=
  box30612_6_gram31_run0_eq

def box30612_6_gram31 : Tree 12 := .close 24 0x817585a481a471a4a184a563a16381636153a3b1537154317160316085ba53ba85b9a3b963b931b8b398a39870949083
private theorem box30612_6_gram31_checked : box30612_6_gram31.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram31_run (by decide +kernel)

def box30612_6_gram29 : Tree 12 := .split 36 0xa287b17571a4a18470b2b0428160b083a163806380613160423086b963b932b9b18581a4b683a1638160316085b963b954a74287b68395b8b7a8b4a894a874a873a8a39886a78297 8 9 (103042240583208) box30612_6_gram30 box30612_6_gram31
private theorem box30612_6_gram29_checked : box30612_6_gram29.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram29_run box30612_6_gram29_left_eq box30612_6_gram29_right_eq box30612_6_gram30_checked box30612_6_gram31_checked

def box30612_6_gram27 : Tree 12 := .split 27 0x85b963b9b683806386b963b9b68363b995b8b68363b982b9b68363b9b68363b9b68363b9b68386a792a676a295a2a28782b9b398a398 8 10 (-104269197212973) box30612_6_gram28 box30612_6_gram29
private theorem box30612_6_gram27_checked : box30612_6_gram27.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram27_run box30612_6_gram27_left_eq box30612_6_gram27_right_eq box30612_6_gram28_checked box30612_6_gram29_checked

def box30612_6_gram19 : Tree 12 := .split 2 0x85a782a7 8 9 (92276533657368) box30612_6_gram20 box30612_6_gram27
private theorem box30612_6_gram19_checked : box30612_6_gram19.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram19_run box30612_6_gram19_left_eq box30612_6_gram19_right_eq box30612_6_gram20_checked box30612_6_gram27_checked

private def box30612_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram18_right.bind (run row30612Orientation.signs 3 0x86a785a782a7))).map Grid.toRows)
private def box30612_6_gram32_run0 : Option (Grid 12) := box30612_6_gram32_run0Rows.map Grid.ofRows
private theorem box30612_6_gram32_run0_eq : (box30612_6_gram18_right.bind (run row30612Orientation.signs 3 0x86a785a782a7)) = box30612_6_gram32_run0 := by decide +kernel

private theorem box30612_6_gram32_run : box30612_6_gram18_right.bind (run row30612Orientation.signs 3 0x86a785a782a7) = box30612_6_gram32_run0 :=
  box30612_6_gram32_run0_eq

private def box30612_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram32_run0 0 0 8 9 (92276533657368) false).map Grid.toRows)
private def box30612_6_gram32_left : Option (Grid 12) := box30612_6_gram32_leftRows.map Grid.ofRows
private theorem box30612_6_gram32_left_eq : splitChild? row30612Orientation.signs box30612_6_gram32_run0 0 0 8 9 (92276533657368) false = box30612_6_gram32_left := by decide +kernel

private def box30612_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram32_run0 0 0 8 9 (92276533657368) true).map Grid.toRows)
private def box30612_6_gram32_right : Option (Grid 12) := box30612_6_gram32_rightRows.map Grid.ofRows
private theorem box30612_6_gram32_right_eq : splitChild? row30612Orientation.signs box30612_6_gram32_run0 0 0 8 9 (92276533657368) true = box30612_6_gram32_right := by decide +kernel

private def box30612_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram32_left.bind (run row30612Orientation.signs 18 0x95a8a5989587958686a2a58282ba82a995b892a8a298a2b7a28785ba97a8ba9882978693))).map Grid.toRows)
private def box30612_6_gram33_run0 : Option (Grid 12) := box30612_6_gram33_run0Rows.map Grid.ofRows
private theorem box30612_6_gram33_run0_eq : (box30612_6_gram32_left.bind (run row30612Orientation.signs 18 0x95a8a5989587958686a2a58282ba82a995b892a8a298a2b7a28785ba97a8ba9882978693)) = box30612_6_gram33_run0 := by decide +kernel

private theorem box30612_6_gram33_run : box30612_6_gram32_left.bind (run row30612Orientation.signs 18 0x95a8a5989587958686a2a58282ba82a995b892a8a298a2b7a28785ba97a8ba9882978693) = box30612_6_gram33_run0 :=
  box30612_6_gram33_run0_eq

def box30612_6_gram33 : Tree 12 := .close 18 0x95a8a5989587958686a2a58282ba82a995b892a8a298a2b7a28785ba97a8ba9882978693
private theorem box30612_6_gram33_checked : box30612_6_gram33.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram33_run (by decide +kernel)

private theorem box30612_6_gram34_run : box30612_6_gram32_right.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram32_right :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram32_right

private def box30612_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram32_right 0 0 8 10 (-82387224324217) false).map Grid.toRows)
private def box30612_6_gram34_left : Option (Grid 12) := box30612_6_gram34_leftRows.map Grid.ofRows
private theorem box30612_6_gram34_left_eq : splitChild? row30612Orientation.signs box30612_6_gram32_right 0 0 8 10 (-82387224324217) false = box30612_6_gram34_left := by decide +kernel

private def box30612_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram32_right 0 0 8 10 (-82387224324217) true).map Grid.toRows)
private def box30612_6_gram34_right : Option (Grid 12) := box30612_6_gram34_rightRows.map Grid.ofRows
private theorem box30612_6_gram34_right_eq : splitChild? row30612Orientation.signs box30612_6_gram32_right 0 0 8 10 (-82387224324217) true = box30612_6_gram34_right := by decide +kernel

private def box30612_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram34_left.bind (run row30612Orientation.signs 12 0x85a754a7b69595b875a885a775a885a7b4a785bab7a874a8))).map Grid.toRows)
private def box30612_6_gram35_run0 : Option (Grid 12) := box30612_6_gram35_run0Rows.map Grid.ofRows
private theorem box30612_6_gram35_run0_eq : (box30612_6_gram34_left.bind (run row30612Orientation.signs 12 0x85a754a7b69595b875a885a775a885a7b4a785bab7a874a8)) = box30612_6_gram35_run0 := by decide +kernel

private theorem box30612_6_gram35_run : box30612_6_gram34_left.bind (run row30612Orientation.signs 12 0x85a754a7b69595b875a885a775a885a7b4a785bab7a874a8) = box30612_6_gram35_run0 :=
  box30612_6_gram35_run0_eq

private def box30612_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram35_run0 0 0 8 9 (103042240583208) false).map Grid.toRows)
private def box30612_6_gram35_left : Option (Grid 12) := box30612_6_gram35_leftRows.map Grid.ofRows
private theorem box30612_6_gram35_left_eq : splitChild? row30612Orientation.signs box30612_6_gram35_run0 0 0 8 9 (103042240583208) false = box30612_6_gram35_left := by decide +kernel

private def box30612_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram35_run0 0 0 8 9 (103042240583208) true).map Grid.toRows)
private def box30612_6_gram35_right : Option (Grid 12) := box30612_6_gram35_rightRows.map Grid.ofRows
private theorem box30612_6_gram35_right_eq : splitChild? row30612Orientation.signs box30612_6_gram35_run0 0 0 8 9 (103042240583208) true = box30612_6_gram35_right := by decide +kernel

private def box30612_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram35_left.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8b1a8b298a287b17581a471a4a184a163816082b9b2988297a38792a6806373a8739886a7a28776844063316086b973b963b982b995b8a3b853b894a8b3988297))).map Grid.toRows)
private def box30612_6_gram36_run0 : Option (Grid 12) := box30612_6_gram36_run0Rows.map Grid.ofRows
private theorem box30612_6_gram36_run0_eq : (box30612_6_gram35_left.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8b1a8b298a287b17581a471a4a184a163816082b9b2988297a38792a6806373a8739886a7a28776844063316086b973b963b982b995b8a3b853b894a8b3988297)) = box30612_6_gram36_run0 := by decide +kernel

private def box30612_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram36_run0.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8))).map Grid.toRows)
private def box30612_6_gram36_run32 : Option (Grid 12) := box30612_6_gram36_run32Rows.map Grid.ofRows
private theorem box30612_6_gram36_run32_eq : (box30612_6_gram36_run0.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8)) = box30612_6_gram36_run32 := by decide +kernel

private def box30612_6_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram36_run32.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298))).map Grid.toRows)
private def box30612_6_gram36_run64 : Option (Grid 12) := box30612_6_gram36_run64Rows.map Grid.ofRows
private theorem box30612_6_gram36_run64_eq : (box30612_6_gram36_run32.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298)) = box30612_6_gram36_run64 := by decide +kernel

private def box30612_6_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram36_run64.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b298))).map Grid.toRows)
private def box30612_6_gram36_run96 : Option (Grid 12) := box30612_6_gram36_run96Rows.map Grid.ofRows
private theorem box30612_6_gram36_run96_eq : (box30612_6_gram36_run64.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b298)) = box30612_6_gram36_run96 := by decide +kernel

private def box30612_6_gram36_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram36_run96.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197))).map Grid.toRows)
private def box30612_6_gram36_run128 : Option (Grid 12) := box30612_6_gram36_run128Rows.map Grid.ofRows
private theorem box30612_6_gram36_run128_eq : (box30612_6_gram36_run96.bind (run row30612Orientation.signs 32 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197)) = box30612_6_gram36_run128 := by decide +kernel

private def box30612_6_gram36_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram36_run128.bind (run row30612Orientation.signs 12 0x10a990a8a09890a6a096917571a47584a184a08490649083))).map Grid.toRows)
private def box30612_6_gram36_run160 : Option (Grid 12) := box30612_6_gram36_run160Rows.map Grid.ofRows
private theorem box30612_6_gram36_run160_eq : (box30612_6_gram36_run128.bind (run row30612Orientation.signs 12 0x10a990a8a09890a6a096917571a47584a184a08490649083)) = box30612_6_gram36_run160 := by decide +kernel

private theorem box30612_6_gram36_run : box30612_6_gram35_left.bind (run row30612Orientation.signs 172 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8b1a8b298a287b17581a471a4a184a163816082b9b2988297a38792a6806373a8739886a7a28776844063316086b973b963b982b995b8a3b853b894a8b3988297) = box30612_6_gram36_run160 :=
  run_from_eq row30612Orientation.signs 32 140 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8b1a8b298a287b17581a471a4a184a163816082b9b2988297a38792a6806373a8739886a7a28776844063316086b973b963b982b995b8a3b853b894a8b3988297 box30612_6_gram36_run0_eq (run_from_eq row30612Orientation.signs 32 108 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8 box30612_6_gram36_run32_eq (run_from_eq row30612Orientation.signs 32 76 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298 box30612_6_gram36_run64_eq (run_from_eq row30612Orientation.signs 32 44 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b298 box30612_6_gram36_run96_eq (run_from_eq row30612Orientation.signs 32 12 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197 box30612_6_gram36_run128_eq (box30612_6_gram36_run160_eq)))))

def box30612_6_gram36 : Tree 12 := .close 172 0x10a990a8a09890a6a096917571a47584a184a08490649083a163816380634063615395a294a25462a0526052a091537150718061406142515431502191302130312085ba32b995b853b843b831b8b1a8b29885a782972197a287428792a6a596b485b175917581a471a4a184a1639163615370b295a2546253714251543171b081602130312085ba82b932b995b853b831b875a8b1a8b29885a754a782972197a287428792a6a596b175917581a471a4a184b0939083a16391637153615370b295a290425371b071806140618160316082b931b8b1a8b298a287428792a6b17581a471a4b0939083a163615370b2904253718061423082b932b931b8b1a8b2988297a287428792a6b17581a471a4b083a163806182b931b8b1a8b298a287b17581a471a4a184a163816082b9b2988297a38792a6806373a8739886a7a28776844063316086b973b963b982b995b8a3b853b894a8b3988297
private theorem box30612_6_gram36_checked : box30612_6_gram36.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram36_run (by decide +kernel)

private def box30612_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram35_right.bind (run row30612Orientation.signs 13 0xa295a265a584546353415431316063b995b853b843b8b498b398))).map Grid.toRows)
private def box30612_6_gram37_run0 : Option (Grid 12) := box30612_6_gram37_run0Rows.map Grid.ofRows
private theorem box30612_6_gram37_run0_eq : (box30612_6_gram35_right.bind (run row30612Orientation.signs 13 0xa295a265a584546353415431316063b995b853b843b8b498b398)) = box30612_6_gram37_run0 := by decide +kernel

private theorem box30612_6_gram37_run : box30612_6_gram35_right.bind (run row30612Orientation.signs 13 0xa295a265a584546353415431316063b995b853b843b8b498b398) = box30612_6_gram37_run0 :=
  box30612_6_gram37_run0_eq

def box30612_6_gram37 : Tree 12 := .close 13 0xa295a265a584546353415431316063b995b853b843b8b498b398
private theorem box30612_6_gram37_checked : box30612_6_gram37.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram37_run (by decide +kernel)

def box30612_6_gram35 : Tree 12 := .split 12 0x85a754a7b69595b875a885a775a885a7b4a785bab7a874a8 8 9 (103042240583208) box30612_6_gram36 box30612_6_gram37
private theorem box30612_6_gram35_checked : box30612_6_gram35.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram35_run box30612_6_gram35_left_eq box30612_6_gram35_right_eq box30612_6_gram36_checked box30612_6_gram37_checked

private def box30612_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram34_right.bind (run row30612Orientation.signs 13 0x86b9b6a7768486b9b6a74297769494b8b4a8b4a785bab7a874a8))).map Grid.toRows)
private def box30612_6_gram38_run0 : Option (Grid 12) := box30612_6_gram38_run0Rows.map Grid.ofRows
private theorem box30612_6_gram38_run0_eq : (box30612_6_gram34_right.bind (run row30612Orientation.signs 13 0x86b9b6a7768486b9b6a74297769494b8b4a8b4a785bab7a874a8)) = box30612_6_gram38_run0 := by decide +kernel

private theorem box30612_6_gram38_run : box30612_6_gram34_right.bind (run row30612Orientation.signs 13 0x86b9b6a7768486b9b6a74297769494b8b4a8b4a785bab7a874a8) = box30612_6_gram38_run0 :=
  box30612_6_gram38_run0_eq

private def box30612_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram38_run0 0 0 8 9 (103042240583208) false).map Grid.toRows)
private def box30612_6_gram38_left : Option (Grid 12) := box30612_6_gram38_leftRows.map Grid.ofRows
private theorem box30612_6_gram38_left_eq : splitChild? row30612Orientation.signs box30612_6_gram38_run0 0 0 8 9 (103042240583208) false = box30612_6_gram38_left := by decide +kernel

private def box30612_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram38_run0 0 0 8 9 (103042240583208) true).map Grid.toRows)
private def box30612_6_gram38_right : Option (Grid 12) := box30612_6_gram38_rightRows.map Grid.ofRows
private theorem box30612_6_gram38_right_eq : splitChild? row30612Orientation.signs box30612_6_gram38_run0 0 0 8 9 (103042240583208) true = box30612_6_gram38_right := by decide +kernel

private def box30612_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram38_left.bind (run row30612Orientation.signs 2 0x86a986a7))).map Grid.toRows)
private def box30612_6_gram39_run0 : Option (Grid 12) := box30612_6_gram39_run0Rows.map Grid.ofRows
private theorem box30612_6_gram39_run0_eq : (box30612_6_gram38_left.bind (run row30612Orientation.signs 2 0x86a986a7)) = box30612_6_gram39_run0 := by decide +kernel

private theorem box30612_6_gram39_run : box30612_6_gram38_left.bind (run row30612Orientation.signs 2 0x86a986a7) = box30612_6_gram39_run0 :=
  box30612_6_gram39_run0_eq

def box30612_6_gram39 : Tree 12 := .close 2 0x86a986a7
private theorem box30612_6_gram39_checked : box30612_6_gram39.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram39_run (by decide +kernel)

private def box30612_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram38_right.bind (run row30612Orientation.signs 22 0x604360525042503253415041543131603240423063b932b9b6a954b853b843b8b6a8b4a8ba98b498b39886a7))).map Grid.toRows)
private def box30612_6_gram40_run0 : Option (Grid 12) := box30612_6_gram40_run0Rows.map Grid.ofRows
private theorem box30612_6_gram40_run0_eq : (box30612_6_gram38_right.bind (run row30612Orientation.signs 22 0x604360525042503253415041543131603240423063b932b9b6a954b853b843b8b6a8b4a8ba98b498b39886a7)) = box30612_6_gram40_run0 := by decide +kernel

private theorem box30612_6_gram40_run : box30612_6_gram38_right.bind (run row30612Orientation.signs 22 0x604360525042503253415041543131603240423063b932b9b6a954b853b843b8b6a8b4a8ba98b498b39886a7) = box30612_6_gram40_run0 :=
  box30612_6_gram40_run0_eq

def box30612_6_gram40 : Tree 12 := .close 22 0x604360525042503253415041543131603240423063b932b9b6a954b853b843b8b6a8b4a8ba98b498b39886a7
private theorem box30612_6_gram40_checked : box30612_6_gram40.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram40_run (by decide +kernel)

def box30612_6_gram38 : Tree 12 := .split 13 0x86b9b6a7768486b9b6a74297769494b8b4a8b4a785bab7a874a8 8 9 (103042240583208) box30612_6_gram39 box30612_6_gram40
private theorem box30612_6_gram38_checked : box30612_6_gram38.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram38_run box30612_6_gram38_left_eq box30612_6_gram38_right_eq box30612_6_gram39_checked box30612_6_gram40_checked

def box30612_6_gram34 : Tree 12 := .split 0 0x0 8 10 (-82387224324217) box30612_6_gram35 box30612_6_gram38
private theorem box30612_6_gram34_checked : box30612_6_gram34.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram34_run box30612_6_gram34_left_eq box30612_6_gram34_right_eq box30612_6_gram35_checked box30612_6_gram38_checked

def box30612_6_gram32 : Tree 12 := .split 3 0x86a785a782a7 8 9 (92276533657368) box30612_6_gram33 box30612_6_gram34
private theorem box30612_6_gram32_checked : box30612_6_gram32.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram32_run box30612_6_gram32_left_eq box30612_6_gram32_right_eq box30612_6_gram33_checked box30612_6_gram34_checked

def box30612_6_gram18 : Tree 12 := .split 0 0x0 8 10 (-93328210768595) box30612_6_gram19 box30612_6_gram32
private theorem box30612_6_gram18_checked : box30612_6_gram18.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram18_run box30612_6_gram18_left_eq box30612_6_gram18_right_eq box30612_6_gram19_checked box30612_6_gram32_checked

def box30612_6_gram16 : Tree 12 := .split 0 0x0 8 9 (70745119805688) box30612_6_gram17 box30612_6_gram18
private theorem box30612_6_gram16_checked : box30612_6_gram16.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram16_run box30612_6_gram16_left_eq box30612_6_gram16_right_eq box30612_6_gram17_checked box30612_6_gram18_checked

private def box30612_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram15_right.bind (run row30612Orientation.signs 4 0xa87474a8a87474a8))).map Grid.toRows)
private def box30612_6_gram41_run0 : Option (Grid 12) := box30612_6_gram41_run0Rows.map Grid.ofRows
private theorem box30612_6_gram41_run0_eq : (box30612_6_gram15_right.bind (run row30612Orientation.signs 4 0xa87474a8a87474a8)) = box30612_6_gram41_run0 := by decide +kernel

private theorem box30612_6_gram41_run : box30612_6_gram15_right.bind (run row30612Orientation.signs 4 0xa87474a8a87474a8) = box30612_6_gram41_run0 :=
  box30612_6_gram41_run0_eq

def box30612_6_gram41 : Tree 12 := .close 4 0xa87474a8a87474a8
private theorem box30612_6_gram41_checked : box30612_6_gram41.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram41_run (by decide +kernel)

def box30612_6_gram15 : Tree 12 := .split 0 0x0 8 10 (-71446237879839) box30612_6_gram16 box30612_6_gram41
private theorem box30612_6_gram15_checked : box30612_6_gram15.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram15_run box30612_6_gram15_left_eq box30612_6_gram15_right_eq box30612_6_gram16_checked box30612_6_gram41_checked

private theorem box30612_6_gram42_run : box30612_6_gram14_right.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram14_right :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram14_right

private def box30612_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram14_right 0 0 8 10 (-71446237879839) false).map Grid.toRows)
private def box30612_6_gram42_left : Option (Grid 12) := box30612_6_gram42_leftRows.map Grid.ofRows
private theorem box30612_6_gram42_left_eq : splitChild? row30612Orientation.signs box30612_6_gram14_right 0 0 8 10 (-71446237879839) false = box30612_6_gram42_left := by decide +kernel

private def box30612_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram14_right 0 0 8 10 (-71446237879839) true).map Grid.toRows)
private def box30612_6_gram42_right : Option (Grid 12) := box30612_6_gram42_rightRows.map Grid.ofRows
private theorem box30612_6_gram42_right_eq : splitChild? row30612Orientation.signs box30612_6_gram14_right 0 0 8 10 (-71446237879839) true = box30612_6_gram42_right := by decide +kernel

private theorem box30612_6_gram43_run : box30612_6_gram42_left.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram42_left :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram42_left

private def box30612_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram42_left 0 0 8 9 (150887439789539) false).map Grid.toRows)
private def box30612_6_gram43_left : Option (Grid 12) := box30612_6_gram43_leftRows.map Grid.ofRows
private theorem box30612_6_gram43_left_eq : splitChild? row30612Orientation.signs box30612_6_gram42_left 0 0 8 9 (150887439789539) false = box30612_6_gram43_left := by decide +kernel

private def box30612_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram42_left 0 0 8 9 (150887439789539) true).map Grid.toRows)
private def box30612_6_gram43_right : Option (Grid 12) := box30612_6_gram43_rightRows.map Grid.ofRows
private theorem box30612_6_gram43_right_eq : splitChild? row30612Orientation.signs box30612_6_gram42_left 0 0 8 9 (150887439789539) true = box30612_6_gram43_right := by decide +kernel

private def box30612_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram43_left.bind (run row30612Orientation.signs 3 0x76a2a28782b9))).map Grid.toRows)
private def box30612_6_gram44_run0 : Option (Grid 12) := box30612_6_gram44_run0Rows.map Grid.ofRows
private theorem box30612_6_gram44_run0_eq : (box30612_6_gram43_left.bind (run row30612Orientation.signs 3 0x76a2a28782b9)) = box30612_6_gram44_run0 := by decide +kernel

private theorem box30612_6_gram44_run : box30612_6_gram43_left.bind (run row30612Orientation.signs 3 0x76a2a28782b9) = box30612_6_gram44_run0 :=
  box30612_6_gram44_run0_eq

private def box30612_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram44_run0 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box30612_6_gram44_left : Option (Grid 12) := box30612_6_gram44_leftRows.map Grid.ofRows
private theorem box30612_6_gram44_left_eq : splitChild? row30612Orientation.signs box30612_6_gram44_run0 0 0 8 10 (-93328210768595) false = box30612_6_gram44_left := by decide +kernel

private def box30612_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram44_run0 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box30612_6_gram44_right : Option (Grid 12) := box30612_6_gram44_rightRows.map Grid.ofRows
private theorem box30612_6_gram44_right_eq : splitChild? row30612Orientation.signs box30612_6_gram44_run0 0 0 8 10 (-93328210768595) true = box30612_6_gram44_right := by decide +kernel

private def box30612_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram44_left.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_6_gram45_run0 : Option (Grid 12) := box30612_6_gram45_run0Rows.map Grid.ofRows
private theorem box30612_6_gram45_run0_eq : (box30612_6_gram44_left.bind (run row30612Orientation.signs 1 0xa098)) = box30612_6_gram45_run0 := by decide +kernel

private theorem box30612_6_gram45_run : box30612_6_gram44_left.bind (run row30612Orientation.signs 1 0xa098) = box30612_6_gram45_run0 :=
  box30612_6_gram45_run0_eq

def box30612_6_gram45 : Tree 12 := .close 1 0xa098
private theorem box30612_6_gram45_checked : box30612_6_gram45.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram45_run (by decide +kernel)

private def box30612_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram44_right.bind (run row30612Orientation.signs 8 0x809354a7906485ba94a874a886a785a7))).map Grid.toRows)
private def box30612_6_gram46_run0 : Option (Grid 12) := box30612_6_gram46_run0Rows.map Grid.ofRows
private theorem box30612_6_gram46_run0_eq : (box30612_6_gram44_right.bind (run row30612Orientation.signs 8 0x809354a7906485ba94a874a886a785a7)) = box30612_6_gram46_run0 := by decide +kernel

private theorem box30612_6_gram46_run : box30612_6_gram44_right.bind (run row30612Orientation.signs 8 0x809354a7906485ba94a874a886a785a7) = box30612_6_gram46_run0 :=
  box30612_6_gram46_run0_eq

private def box30612_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram46_run0 0 0 8 9 (132347693649293) false).map Grid.toRows)
private def box30612_6_gram46_left : Option (Grid 12) := box30612_6_gram46_leftRows.map Grid.ofRows
private theorem box30612_6_gram46_left_eq : splitChild? row30612Orientation.signs box30612_6_gram46_run0 0 0 8 9 (132347693649293) false = box30612_6_gram46_left := by decide +kernel

private def box30612_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram46_run0 0 0 8 9 (132347693649293) true).map Grid.toRows)
private def box30612_6_gram46_right : Option (Grid 12) := box30612_6_gram46_rightRows.map Grid.ofRows
private theorem box30612_6_gram46_right_eq : splitChild? row30612Orientation.signs box30612_6_gram46_run0 0 0 8 9 (132347693649293) true = box30612_6_gram46_right := by decide +kernel

private def box30612_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram46_left.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175a1847184b1a380937153816086a7a1847184816490648093a163406376a253418160316086b963b973a8a287b6959064a3b982b932b995b8a3b853b894a8b398))).map Grid.toRows)
private def box30612_6_gram47_run0 : Option (Grid 12) := box30612_6_gram47_run0Rows.map Grid.ofRows
private theorem box30612_6_gram47_run0_eq : (box30612_6_gram46_left.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175a1847184b1a380937153816086a7a1847184816490648093a163406376a253418160316086b963b973a8a287b6959064a3b982b932b995b8a3b853b894a8b398)) = box30612_6_gram47_run0 := by decide +kernel

private def box30612_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram47_run0.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175))).map Grid.toRows)
private def box30612_6_gram47_run32 : Option (Grid 12) := box30612_6_gram47_run32Rows.map Grid.ofRows
private theorem box30612_6_gram47_run32_eq : (box30612_6_gram47_run0.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175)) = box30612_6_gram47_run32 := by decide +kernel

private def box30612_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram47_run32.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b631543181603160))).map Grid.toRows)
private def box30612_6_gram47_run64 : Option (Grid 12) := box30612_6_gram47_run64Rows.map Grid.ofRows
private theorem box30612_6_gram47_run64_eq : (box30612_6_gram47_run32.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b631543181603160)) = box30612_6_gram47_run64 := by decide +kernel

private def box30612_6_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram47_run64.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b63164313160))).map Grid.toRows)
private def box30612_6_gram47_run96 : Option (Grid 12) := box30612_6_gram47_run96Rows.map Grid.ofRows
private theorem box30612_6_gram47_run96_eq : (box30612_6_gram47_run64.bind (run row30612Orientation.signs 32 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b63164313160)) = box30612_6_gram47_run96 := by decide +kernel

private def box30612_6_gram47_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram47_run96.bind (run row30612Orientation.signs 2 0x216561a4))).map Grid.toRows)
private def box30612_6_gram47_run128 : Option (Grid 12) := box30612_6_gram47_run128Rows.map Grid.ofRows
private theorem box30612_6_gram47_run128_eq : (box30612_6_gram47_run96.bind (run row30612Orientation.signs 2 0x216561a4)) = box30612_6_gram47_run128 := by decide +kernel

private theorem box30612_6_gram47_run : box30612_6_gram46_left.bind (run row30612Orientation.signs 130 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175a1847184b1a380937153816086a7a1847184816490648093a163406376a253418160316086b963b973a8a287b6959064a3b982b932b995b8a3b853b894a8b398) = box30612_6_gram47_run128 :=
  run_from_eq row30612Orientation.signs 32 98 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175a1847184b1a380937153816086a7a1847184816490648093a163406376a253418160316086b963b973a8a287b6959064a3b982b932b995b8a3b853b894a8b398 box30612_6_gram47_run0_eq (run_from_eq row30612Orientation.signs 32 66 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175 box30612_6_gram47_run32_eq (run_from_eq row30612Orientation.signs 32 34 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b631543181603160 box30612_6_gram47_run64_eq (run_from_eq row30612Orientation.signs 32 2 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b63164313160 box30612_6_gram47_run96_eq (box30612_6_gram47_run128_eq))))

def box30612_6_gram47 : Tree 12 := .close 130 0x216561a4a1848193a1639163645361536143537154313160213063b931b8b1a8219773a6b1759175a1847184816481939163615361436052537143615041b6316431316063b973a6b175917571848164506340636153605253715041b6318160316063b973a6b17571848164b1a38093a16350634063537180615041b63154318160316086b963b9b175a184718481649064b1a3809340638061b6318160316086b963b9b175a184718481649064b1a340638061b6318160316086b963b9b1a3b631b175a1847184b1a380937153816086a7a1847184816490648093a163406376a253418160316086b963b973a8a287b6959064a3b982b932b995b8a3b853b894a8b398
private theorem box30612_6_gram47_checked : box30612_6_gram47.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram47_run (by decide +kernel)

private def box30612_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram46_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_6_gram48_run0 : Option (Grid 12) := box30612_6_gram48_run0Rows.map Grid.ofRows
private theorem box30612_6_gram48_run0_eq : (box30612_6_gram46_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_6_gram48_run0 := by decide +kernel

private theorem box30612_6_gram48_run : box30612_6_gram46_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_6_gram48_run0 :=
  box30612_6_gram48_run0_eq

def box30612_6_gram48 : Tree 12 := .close 1 0xa098
private theorem box30612_6_gram48_checked : box30612_6_gram48.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram48_run (by decide +kernel)

def box30612_6_gram46 : Tree 12 := .split 8 0x809354a7906485ba94a874a886a785a7 8 9 (132347693649293) box30612_6_gram47 box30612_6_gram48
private theorem box30612_6_gram46_checked : box30612_6_gram46.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram46_run box30612_6_gram46_left_eq box30612_6_gram46_right_eq box30612_6_gram47_checked box30612_6_gram48_checked

def box30612_6_gram44 : Tree 12 := .split 3 0x76a2a28782b9 8 10 (-93328210768595) box30612_6_gram45 box30612_6_gram46
private theorem box30612_6_gram44_checked : box30612_6_gram44.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram44_run box30612_6_gram44_left_eq box30612_6_gram44_right_eq box30612_6_gram45_checked box30612_6_gram46_checked

private def box30612_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram43_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_6_gram49_run0 : Option (Grid 12) := box30612_6_gram49_run0Rows.map Grid.ofRows
private theorem box30612_6_gram49_run0_eq : (box30612_6_gram43_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_6_gram49_run0 := by decide +kernel

private theorem box30612_6_gram49_run : box30612_6_gram43_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_6_gram49_run0 :=
  box30612_6_gram49_run0_eq

def box30612_6_gram49 : Tree 12 := .close 1 0xa098
private theorem box30612_6_gram49_checked : box30612_6_gram49.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram49_run (by decide +kernel)

def box30612_6_gram43 : Tree 12 := .split 0 0x0 8 9 (150887439789539) box30612_6_gram44 box30612_6_gram49
private theorem box30612_6_gram43_checked : box30612_6_gram43.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram43_run box30612_6_gram43_left_eq box30612_6_gram43_right_eq box30612_6_gram44_checked box30612_6_gram49_checked

private def box30612_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram42_right.bind (run row30612Orientation.signs 4 0xa87474a8a87474a8))).map Grid.toRows)
private def box30612_6_gram50_run0 : Option (Grid 12) := box30612_6_gram50_run0Rows.map Grid.ofRows
private theorem box30612_6_gram50_run0_eq : (box30612_6_gram42_right.bind (run row30612Orientation.signs 4 0xa87474a8a87474a8)) = box30612_6_gram50_run0 := by decide +kernel

private theorem box30612_6_gram50_run : box30612_6_gram42_right.bind (run row30612Orientation.signs 4 0xa87474a8a87474a8) = box30612_6_gram50_run0 :=
  box30612_6_gram50_run0_eq

def box30612_6_gram50 : Tree 12 := .close 4 0xa87474a8a87474a8
private theorem box30612_6_gram50_checked : box30612_6_gram50.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram50_run (by decide +kernel)

def box30612_6_gram42 : Tree 12 := .split 0 0x0 8 10 (-71446237879839) box30612_6_gram43 box30612_6_gram50
private theorem box30612_6_gram42_checked : box30612_6_gram42.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram42_run box30612_6_gram42_left_eq box30612_6_gram42_right_eq box30612_6_gram43_checked box30612_6_gram50_checked

def box30612_6_gram14 : Tree 12 := .split 0 0x0 8 9 (113807947509048) box30612_6_gram15 box30612_6_gram42
theorem box30612_6_gram14_checked : box30612_6_gram14.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram14_run box30612_6_gram14_left_eq box30612_6_gram14_right_eq box30612_6_gram15_checked box30612_6_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
