module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_10_gram13_run : box27970_10_gram12_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram12_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram12_left

private def box27970_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram12_left 0 0 3 11 (-139059443395828) false).map Grid.toRows)
private def box27970_10_gram13_left : Option (Grid 12) := box27970_10_gram13_leftRows.map Grid.ofRows
private theorem box27970_10_gram13_left_eq : splitChild? row27970Orientation.signs box27970_10_gram12_left 0 0 3 11 (-139059443395828) false = box27970_10_gram13_left := by decide +kernel

private def box27970_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram12_left 0 0 3 11 (-139059443395828) true).map Grid.toRows)
private def box27970_10_gram13_right : Option (Grid 12) := box27970_10_gram13_rightRows.map Grid.ofRows
private theorem box27970_10_gram13_right_eq : splitChild? row27970Orientation.signs box27970_10_gram12_left 0 0 3 11 (-139059443395828) true = box27970_10_gram13_right := by decide +kernel

private def box27970_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram13_left.bind (run row27970Orientation.signs 3 0x8593809398b3))).map Grid.toRows)
private def box27970_10_gram14_run0 : Option (Grid 12) := box27970_10_gram14_run0Rows.map Grid.ofRows
private theorem box27970_10_gram14_run0_eq : (box27970_10_gram13_left.bind (run row27970Orientation.signs 3 0x8593809398b3)) = box27970_10_gram14_run0 := by decide +kernel

private theorem box27970_10_gram14_run : box27970_10_gram13_left.bind (run row27970Orientation.signs 3 0x8593809398b3) = box27970_10_gram14_run0 :=
  box27970_10_gram14_run0_eq

private def box27970_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram14_run0 0 0 1 11 (38568136762724) false).map Grid.toRows)
private def box27970_10_gram14_left : Option (Grid 12) := box27970_10_gram14_leftRows.map Grid.ofRows
private theorem box27970_10_gram14_left_eq : splitChild? row27970Orientation.signs box27970_10_gram14_run0 0 0 1 11 (38568136762724) false = box27970_10_gram14_left := by decide +kernel

private def box27970_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram14_run0 0 0 1 11 (38568136762724) true).map Grid.toRows)
private def box27970_10_gram14_right : Option (Grid 12) := box27970_10_gram14_rightRows.map Grid.ofRows
private theorem box27970_10_gram14_right_eq : splitChild? row27970Orientation.signs box27970_10_gram14_run0 0 0 1 11 (38568136762724) true = box27970_10_gram14_right := by decide +kernel

private def box27970_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram14_left.bind (run row27970Orientation.signs 14 0x71b461b4b08364b1b78171b461b3b78163b996a571b4b7816598b451))).map Grid.toRows)
private def box27970_10_gram15_run0 : Option (Grid 12) := box27970_10_gram15_run0Rows.map Grid.ofRows
private theorem box27970_10_gram15_run0_eq : (box27970_10_gram14_left.bind (run row27970Orientation.signs 14 0x71b461b4b08364b1b78171b461b3b78163b996a571b4b7816598b451)) = box27970_10_gram15_run0 := by decide +kernel

private theorem box27970_10_gram15_run : box27970_10_gram14_left.bind (run row27970Orientation.signs 14 0x71b461b4b08364b1b78171b461b3b78163b996a571b4b7816598b451) = box27970_10_gram15_run0 :=
  box27970_10_gram15_run0_eq

private def box27970_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram15_run0 0 0 3 11 (-150524815848986) false).map Grid.toRows)
private def box27970_10_gram15_left : Option (Grid 12) := box27970_10_gram15_leftRows.map Grid.ofRows
private theorem box27970_10_gram15_left_eq : splitChild? row27970Orientation.signs box27970_10_gram15_run0 0 0 3 11 (-150524815848986) false = box27970_10_gram15_left := by decide +kernel

private def box27970_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram15_run0 0 0 3 11 (-150524815848986) true).map Grid.toRows)
private def box27970_10_gram15_right : Option (Grid 12) := box27970_10_gram15_rightRows.map Grid.ofRows
private theorem box27970_10_gram15_right_eq : splitChild? row27970Orientation.signs box27970_10_gram15_run0 0 0 3 11 (-150524815848986) true = box27970_10_gram15_right := by decide +kernel

private def box27970_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram15_left.bind (run row27970Orientation.signs 5 0x63b99681b08398b391b3))).map Grid.toRows)
private def box27970_10_gram16_run0 : Option (Grid 12) := box27970_10_gram16_run0Rows.map Grid.ofRows
private theorem box27970_10_gram16_run0_eq : (box27970_10_gram15_left.bind (run row27970Orientation.signs 5 0x63b99681b08398b391b3)) = box27970_10_gram16_run0 := by decide +kernel

private theorem box27970_10_gram16_run : box27970_10_gram15_left.bind (run row27970Orientation.signs 5 0x63b99681b08398b391b3) = box27970_10_gram16_run0 :=
  box27970_10_gram16_run0_eq

private def box27970_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram16_run0 0 0 1 11 (31486927813487) false).map Grid.toRows)
private def box27970_10_gram16_left : Option (Grid 12) := box27970_10_gram16_leftRows.map Grid.ofRows
private theorem box27970_10_gram16_left_eq : splitChild? row27970Orientation.signs box27970_10_gram16_run0 0 0 1 11 (31486927813487) false = box27970_10_gram16_left := by decide +kernel

private def box27970_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram16_run0 0 0 1 11 (31486927813487) true).map Grid.toRows)
private def box27970_10_gram16_right : Option (Grid 12) := box27970_10_gram16_rightRows.map Grid.ofRows
private theorem box27970_10_gram16_right_eq : splitChild? row27970Orientation.signs box27970_10_gram16_run0 0 0 1 11 (31486927813487) true = box27970_10_gram16_right := by decide +kernel

private def box27970_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram16_left.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78143b863b471b461b461b384b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram17_run0 : Option (Grid 12) := box27970_10_gram17_run0Rows.map Grid.ofRows
private theorem box27970_10_gram17_run0_eq : (box27970_10_gram16_left.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78143b863b471b461b461b384b140b1b781b451b031)) = box27970_10_gram17_run0 := by decide +kernel

private theorem box27970_10_gram17_run : box27970_10_gram16_left.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78143b863b471b461b461b384b140b1b781b451b031) = box27970_10_gram17_run0 :=
  box27970_10_gram17_run0_eq

def box27970_10_gram17 : Tree 12 := .close 16 0x4063607276b164b170b1b78143b863b471b461b461b384b140b1b781b451b031
private theorem box27970_10_gram17_checked : box27970_10_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram17_run (by decide +kernel)

private def box27970_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram16_right.bind (run row27970Orientation.signs 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031))).map Grid.toRows)
private def box27970_10_gram18_run0 : Option (Grid 12) := box27970_10_gram18_run0Rows.map Grid.ofRows
private theorem box27970_10_gram18_run0_eq : (box27970_10_gram16_right.bind (run row27970Orientation.signs 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031)) = box27970_10_gram18_run0 := by decide +kernel

private theorem box27970_10_gram18_run : box27970_10_gram16_right.bind (run row27970Orientation.signs 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031) = box27970_10_gram18_run0 :=
  box27970_10_gram18_run0_eq

def box27970_10_gram18 : Tree 12 := .close 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031
private theorem box27970_10_gram18_checked : box27970_10_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram18_run (by decide +kernel)

def box27970_10_gram16 : Tree 12 := .split 5 0x63b99681b08398b391b3 1 11 (31486927813487) box27970_10_gram17 box27970_10_gram18
private theorem box27970_10_gram16_checked : box27970_10_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram16_run box27970_10_gram16_left_eq box27970_10_gram16_right_eq box27970_10_gram17_checked box27970_10_gram18_checked

private def box27970_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram15_right.bind (run row27970Orientation.signs 32 0x1063607276b163b170b1b78161b063b971b461b3607276b170b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b8619898b391b381b3b031))).map Grid.toRows)
private def box27970_10_gram19_run0 : Option (Grid 12) := box27970_10_gram19_run0Rows.map Grid.ofRows
private theorem box27970_10_gram19_run0_eq : (box27970_10_gram15_right.bind (run row27970Orientation.signs 32 0x1063607276b163b170b1b78161b063b971b461b3607276b170b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b8619898b391b381b3b031)) = box27970_10_gram19_run0 := by decide +kernel

private def box27970_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram19_run0.bind (run row27970Orientation.signs 2 0x10636072))).map Grid.toRows)
private def box27970_10_gram19_run32 : Option (Grid 12) := box27970_10_gram19_run32Rows.map Grid.ofRows
private theorem box27970_10_gram19_run32_eq : (box27970_10_gram19_run0.bind (run row27970Orientation.signs 2 0x10636072)) = box27970_10_gram19_run32 := by decide +kernel

private theorem box27970_10_gram19_run : box27970_10_gram15_right.bind (run row27970Orientation.signs 34 0x1063607276b163b170b1b78161b063b971b461b3607276b170b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b8619898b391b381b3b031) = box27970_10_gram19_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x1063607276b163b170b1b78161b063b971b461b3607276b170b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b8619898b391b381b3b031 box27970_10_gram19_run0_eq (box27970_10_gram19_run32_eq)

def box27970_10_gram19 : Tree 12 := .close 34 0x1063607276b163b170b1b78161b063b971b461b3607276b170b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b8619898b391b381b3b031
private theorem box27970_10_gram19_checked : box27970_10_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram19_run (by decide +kernel)

def box27970_10_gram15 : Tree 12 := .split 14 0x71b461b4b08364b1b78171b461b3b78163b996a571b4b7816598b451 3 11 (-150524815848986) box27970_10_gram16 box27970_10_gram19
private theorem box27970_10_gram15_checked : box27970_10_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram15_run box27970_10_gram15_left_eq box27970_10_gram15_right_eq box27970_10_gram16_checked box27970_10_gram19_checked

private def box27970_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram14_right.bind (run row27970Orientation.signs 11 0x61b440b163b996b4b08380b1b083809191b3b451b031))).map Grid.toRows)
private def box27970_10_gram20_run0 : Option (Grid 12) := box27970_10_gram20_run0Rows.map Grid.ofRows
private theorem box27970_10_gram20_run0_eq : (box27970_10_gram14_right.bind (run row27970Orientation.signs 11 0x61b440b163b996b4b08380b1b083809191b3b451b031)) = box27970_10_gram20_run0 := by decide +kernel

private theorem box27970_10_gram20_run : box27970_10_gram14_right.bind (run row27970Orientation.signs 11 0x61b440b163b996b4b08380b1b083809191b3b451b031) = box27970_10_gram20_run0 :=
  box27970_10_gram20_run0_eq

private def box27970_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram20_run0 0 0 3 11 (-150524815848986) false).map Grid.toRows)
private def box27970_10_gram20_left : Option (Grid 12) := box27970_10_gram20_leftRows.map Grid.ofRows
private theorem box27970_10_gram20_left_eq : splitChild? row27970Orientation.signs box27970_10_gram20_run0 0 0 3 11 (-150524815848986) false = box27970_10_gram20_left := by decide +kernel

private def box27970_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram20_run0 0 0 3 11 (-150524815848986) true).map Grid.toRows)
private def box27970_10_gram20_right : Option (Grid 12) := box27970_10_gram20_rightRows.map Grid.ofRows
private theorem box27970_10_gram20_right_eq : splitChild? row27970Orientation.signs box27970_10_gram20_run0 0 0 3 11 (-150524815848986) true = box27970_10_gram20_right := by decide +kernel

private def box27970_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram20_left.bind (run row27970Orientation.signs 32 0xa062a2b1b261213060b932a6ba53a253a0533210a3b952b621b6a194ba7461b39083a791b7819781b261803194b0524063b971b497a4a19465b361b381939683918350b140b1b78194b0a74063b997b863b471b470b498b391b3ba939683b083a05360b263b153b143b180b150b1b781b031))).map Grid.toRows)
private def box27970_10_gram21_run0 : Option (Grid 12) := box27970_10_gram21_run0Rows.map Grid.ofRows
private theorem box27970_10_gram21_run0_eq : (box27970_10_gram20_left.bind (run row27970Orientation.signs 32 0xa062a2b1b261213060b932a6ba53a253a0533210a3b952b621b6a194ba7461b39083a791b7819781b261803194b0524063b971b497a4a19465b361b381939683918350b140b1b78194b0a74063b997b863b471b470b498b391b3ba939683b083a05360b263b153b143b180b150b1b781b031)) = box27970_10_gram21_run0 := by decide +kernel

private def box27970_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram21_run0.bind (run row27970Orientation.signs 25 0xa062a2b1b261213060b932a6ba53a253a0533210a3b952b621b6a194ba7461b39083a791b7819781b261803194b0524063b9))).map Grid.toRows)
private def box27970_10_gram21_run32 : Option (Grid 12) := box27970_10_gram21_run32Rows.map Grid.ofRows
private theorem box27970_10_gram21_run32_eq : (box27970_10_gram21_run0.bind (run row27970Orientation.signs 25 0xa062a2b1b261213060b932a6ba53a253a0533210a3b952b621b6a194ba7461b39083a791b7819781b261803194b0524063b9)) = box27970_10_gram21_run32 := by decide +kernel

private theorem box27970_10_gram21_run : box27970_10_gram20_left.bind (run row27970Orientation.signs 57 0xa062a2b1b261213060b932a6ba53a253a0533210a3b952b621b6a194ba7461b39083a791b7819781b261803194b0524063b971b497a4a19465b361b381939683918350b140b1b78194b0a74063b997b863b471b470b498b391b3ba939683b083a05360b263b153b143b180b150b1b781b031) = box27970_10_gram21_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0xa062a2b1b261213060b932a6ba53a253a0533210a3b952b621b6a194ba7461b39083a791b7819781b261803194b0524063b971b497a4a19465b361b381939683918350b140b1b78194b0a74063b997b863b471b470b498b391b3ba939683b083a05360b263b153b143b180b150b1b781b031 box27970_10_gram21_run0_eq (box27970_10_gram21_run32_eq)

def box27970_10_gram21 : Tree 12 := .close 57 0xa062a2b1b261213060b932a6ba53a253a0533210a3b952b621b6a194ba7461b39083a791b7819781b261803194b0524063b971b497a4a19465b361b381939683918350b140b1b78194b0a74063b997b863b471b470b498b391b3ba939683b083a05360b263b153b143b180b150b1b781b031
private theorem box27970_10_gram21_checked : box27970_10_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram21_run (by decide +kernel)

private def box27970_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram20_right.bind (run row27970Orientation.signs 32 0xa3b9ba63a3b971b4b083ba6380b1b781a3b973b871b4b78175b471b461b3b083ba6380b1b78163b971b481939683b083b78163b963b471b498b391b343b1b781))).map Grid.toRows)
private def box27970_10_gram22_run0 : Option (Grid 12) := box27970_10_gram22_run0Rows.map Grid.ofRows
private theorem box27970_10_gram22_run0_eq : (box27970_10_gram20_right.bind (run row27970Orientation.signs 32 0xa3b9ba63a3b971b4b083ba6380b1b781a3b973b871b4b78175b471b461b3b083ba6380b1b78163b971b481939683b083b78163b963b471b498b391b343b1b781)) = box27970_10_gram22_run0 := by decide +kernel

private theorem box27970_10_gram22_run : box27970_10_gram20_right.bind (run row27970Orientation.signs 32 0xa3b9ba63a3b971b4b083ba6380b1b781a3b973b871b4b78175b471b461b3b083ba6380b1b78163b971b481939683b083b78163b963b471b498b391b343b1b781) = box27970_10_gram22_run0 :=
  box27970_10_gram22_run0_eq

private def box27970_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram22_run0 0 0 1 11 (45649345711961) false).map Grid.toRows)
private def box27970_10_gram22_left : Option (Grid 12) := box27970_10_gram22_leftRows.map Grid.ofRows
private theorem box27970_10_gram22_left_eq : splitChild? row27970Orientation.signs box27970_10_gram22_run0 0 0 1 11 (45649345711961) false = box27970_10_gram22_left := by decide +kernel

private def box27970_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram22_run0 0 0 1 11 (45649345711961) true).map Grid.toRows)
private def box27970_10_gram22_right : Option (Grid 12) := box27970_10_gram22_rightRows.map Grid.ofRows
private theorem box27970_10_gram22_right_eq : splitChild? row27970Orientation.signs box27970_10_gram22_run0 0 0 1 11 (45649345711961) true = box27970_10_gram22_right := by decide +kernel

private def box27970_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram22_left.bind (run row27970Orientation.signs 12 0x4063607276b164b143b170b1b78143b871b461b484b1b451))).map Grid.toRows)
private def box27970_10_gram23_run0 : Option (Grid 12) := box27970_10_gram23_run0Rows.map Grid.ofRows
private theorem box27970_10_gram23_run0_eq : (box27970_10_gram22_left.bind (run row27970Orientation.signs 12 0x4063607276b164b143b170b1b78143b871b461b484b1b451)) = box27970_10_gram23_run0 := by decide +kernel

private theorem box27970_10_gram23_run : box27970_10_gram22_left.bind (run row27970Orientation.signs 12 0x4063607276b164b143b170b1b78143b871b461b484b1b451) = box27970_10_gram23_run0 :=
  box27970_10_gram23_run0_eq

def box27970_10_gram23 : Tree 12 := .close 12 0x4063607276b164b143b170b1b78143b871b461b484b1b451
private theorem box27970_10_gram23_checked : box27970_10_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram23_run (by decide +kernel)

private def box27970_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram22_right.bind (run row27970Orientation.signs 32 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b140b1b781534194b03250a74073b843b852b675b463b471b461b470b465b361b380b3b08390835273a05375b184b164b153b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram24_run0 : Option (Grid 12) := box27970_10_gram24_run0Rows.map Grid.ofRows
private theorem box27970_10_gram24_run0_eq : (box27970_10_gram22_right.bind (run row27970Orientation.signs 32 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b140b1b781534194b03250a74073b843b852b675b463b471b461b470b465b361b380b3b08390835273a05375b184b164b153b143b180b150b140b1b781b451b031)) = box27970_10_gram24_run0 := by decide +kernel

private def box27970_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram24_run0.bind (run row27970Orientation.signs 32 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b1))).map Grid.toRows)
private def box27970_10_gram24_run32 : Option (Grid 12) := box27970_10_gram24_run32Rows.map Grid.ofRows
private theorem box27970_10_gram24_run32_eq : (box27970_10_gram24_run0.bind (run row27970Orientation.signs 32 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b1)) = box27970_10_gram24_run32 := by decide +kernel

private def box27970_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram24_run32.bind (run row27970Orientation.signs 6 0x20b9b0a9b2a692a6b0a6ba74))).map Grid.toRows)
private def box27970_10_gram24_run64 : Option (Grid 12) := box27970_10_gram24_run64Rows.map Grid.ofRows
private theorem box27970_10_gram24_run64_eq : (box27970_10_gram24_run32.bind (run row27970Orientation.signs 6 0x20b9b0a9b2a692a6b0a6ba74)) = box27970_10_gram24_run64 := by decide +kernel

private theorem box27970_10_gram24_run : box27970_10_gram22_right.bind (run row27970Orientation.signs 70 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b140b1b781534194b03250a74073b843b852b675b463b471b461b470b465b361b380b3b08390835273a05375b184b164b153b143b180b150b140b1b781b451b031) = box27970_10_gram24_run64 :=
  run_from_eq row27970Orientation.signs 32 38 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b140b1b781534194b03250a74073b843b852b675b463b471b461b470b465b361b380b3b08390835273a05375b184b164b153b143b180b150b140b1b781b451b031 box27970_10_gram24_run0_eq (run_from_eq row27970Orientation.signs 32 6 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b1 box27970_10_gram24_run32_eq (box27970_10_gram24_run64_eq))

def box27970_10_gram24 : Tree 12 := .close 70 0x20b9b0a9b2a692a6b0a6ba749083a763a2638063ba53a253a0536072a06276b1b781325096406310a3b963b960b952b671b461b470b4ba7496b365b3968390835273a253607276b164b150b140b1b781534194b03250a74073b843b852b675b463b471b461b470b465b361b380b3b08390835273a05375b184b164b153b143b180b150b140b1b781b451b031
private theorem box27970_10_gram24_checked : box27970_10_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram24_run (by decide +kernel)

def box27970_10_gram22 : Tree 12 := .split 32 0xa3b9ba63a3b971b4b083ba6380b1b781a3b973b871b4b78175b471b461b3b083ba6380b1b78163b971b481939683b083b78163b963b471b498b391b343b1b781 1 11 (45649345711961) box27970_10_gram23 box27970_10_gram24
private theorem box27970_10_gram22_checked : box27970_10_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram22_run box27970_10_gram22_left_eq box27970_10_gram22_right_eq box27970_10_gram23_checked box27970_10_gram24_checked

def box27970_10_gram20 : Tree 12 := .split 11 0x61b440b163b996b4b08380b1b083809191b3b451b031 3 11 (-150524815848986) box27970_10_gram21 box27970_10_gram22
private theorem box27970_10_gram20_checked : box27970_10_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram20_run box27970_10_gram20_left_eq box27970_10_gram20_right_eq box27970_10_gram21_checked box27970_10_gram22_checked

def box27970_10_gram14 : Tree 12 := .split 3 0x8593809398b3 1 11 (38568136762724) box27970_10_gram15 box27970_10_gram20
private theorem box27970_10_gram14_checked : box27970_10_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram14_run box27970_10_gram14_left_eq box27970_10_gram14_right_eq box27970_10_gram15_checked box27970_10_gram20_checked

private def box27970_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram13_right.bind (run row27970Orientation.signs 4 0xb083809363b998b3))).map Grid.toRows)
private def box27970_10_gram25_run0 : Option (Grid 12) := box27970_10_gram25_run0Rows.map Grid.ofRows
private theorem box27970_10_gram25_run0_eq : (box27970_10_gram13_right.bind (run row27970Orientation.signs 4 0xb083809363b998b3)) = box27970_10_gram25_run0 := by decide +kernel

private theorem box27970_10_gram25_run : box27970_10_gram13_right.bind (run row27970Orientation.signs 4 0xb083809363b998b3) = box27970_10_gram25_run0 :=
  box27970_10_gram25_run0_eq

private def box27970_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram25_run0 0 0 1 11 (38568136762724) false).map Grid.toRows)
private def box27970_10_gram25_left : Option (Grid 12) := box27970_10_gram25_leftRows.map Grid.ofRows
private theorem box27970_10_gram25_left_eq : splitChild? row27970Orientation.signs box27970_10_gram25_run0 0 0 1 11 (38568136762724) false = box27970_10_gram25_left := by decide +kernel

private def box27970_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram25_run0 0 0 1 11 (38568136762724) true).map Grid.toRows)
private def box27970_10_gram25_right : Option (Grid 12) := box27970_10_gram25_rightRows.map Grid.ofRows
private theorem box27970_10_gram25_right_eq : splitChild? row27970Orientation.signs box27970_10_gram25_run0 0 0 1 11 (38568136762724) true = box27970_10_gram25_right := by decide +kernel

private def box27970_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram25_left.bind (run row27970Orientation.signs 32 0x60838063607286b163b1768161b063b971b4607270b1b7819681768161b071b4607276b180b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031))).map Grid.toRows)
private def box27970_10_gram26_run0 : Option (Grid 12) := box27970_10_gram26_run0Rows.map Grid.ofRows
private theorem box27970_10_gram26_run0_eq : (box27970_10_gram25_left.bind (run row27970Orientation.signs 32 0x60838063607286b163b1768161b063b971b4607270b1b7819681768161b071b4607276b180b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031)) = box27970_10_gram26_run0 := by decide +kernel

private def box27970_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram26_run0.bind (run row27970Orientation.signs 3 0x608380636072))).map Grid.toRows)
private def box27970_10_gram26_run32 : Option (Grid 12) := box27970_10_gram26_run32Rows.map Grid.ofRows
private theorem box27970_10_gram26_run32_eq : (box27970_10_gram26_run0.bind (run row27970Orientation.signs 3 0x608380636072)) = box27970_10_gram26_run32 := by decide +kernel

private theorem box27970_10_gram26_run : box27970_10_gram25_left.bind (run row27970Orientation.signs 35 0x60838063607286b163b1768161b063b971b4607270b1b7819681768161b071b4607276b180b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031) = box27970_10_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x60838063607286b163b1768161b063b971b4607270b1b7819681768161b071b4607276b180b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031 box27970_10_gram26_run0_eq (box27970_10_gram26_run32_eq)

def box27970_10_gram26 : Tree 12 := .close 35 0x60838063607286b163b1768161b063b971b4607270b1b7819681768161b071b4607276b180b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031
private theorem box27970_10_gram26_checked : box27970_10_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram26_run (by decide +kernel)

private def box27970_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram25_right.bind (run row27970Orientation.signs 16 0x71b4b78171b4b78171b4b78171b4b78171b4b78143b891b871b481b3b781b451))).map Grid.toRows)
private def box27970_10_gram27_run0 : Option (Grid 12) := box27970_10_gram27_run0Rows.map Grid.ofRows
private theorem box27970_10_gram27_run0_eq : (box27970_10_gram25_right.bind (run row27970Orientation.signs 16 0x71b4b78171b4b78171b4b78171b4b78171b4b78143b891b871b481b3b781b451)) = box27970_10_gram27_run0 := by decide +kernel

private theorem box27970_10_gram27_run : box27970_10_gram25_right.bind (run row27970Orientation.signs 16 0x71b4b78171b4b78171b4b78171b4b78171b4b78143b891b871b481b3b781b451) = box27970_10_gram27_run0 :=
  box27970_10_gram27_run0_eq

private def box27970_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram27_run0 0 0 3 11 (-127594070942670) false).map Grid.toRows)
private def box27970_10_gram27_left : Option (Grid 12) := box27970_10_gram27_leftRows.map Grid.ofRows
private theorem box27970_10_gram27_left_eq : splitChild? row27970Orientation.signs box27970_10_gram27_run0 0 0 3 11 (-127594070942670) false = box27970_10_gram27_left := by decide +kernel

private def box27970_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram27_run0 0 0 3 11 (-127594070942670) true).map Grid.toRows)
private def box27970_10_gram27_right : Option (Grid 12) := box27970_10_gram27_rightRows.map Grid.ofRows
private theorem box27970_10_gram27_right_eq : splitChild? row27970Orientation.signs box27970_10_gram27_run0 0 0 3 11 (-127594070942670) true = box27970_10_gram27_right := by decide +kernel

private def box27970_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram27_left.bind (run row27970Orientation.signs 32 0x4063607276b164b163b170b1b78161b071b461b38193607276b143b170b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b471b498b391b381b361b343b1b781))).map Grid.toRows)
private def box27970_10_gram28_run0 : Option (Grid 12) := box27970_10_gram28_run0Rows.map Grid.ofRows
private theorem box27970_10_gram28_run0_eq : (box27970_10_gram27_left.bind (run row27970Orientation.signs 32 0x4063607276b164b163b170b1b78161b071b461b38193607276b143b170b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b471b498b391b381b361b343b1b781)) = box27970_10_gram28_run0 := by decide +kernel

private def box27970_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram28_run0.bind (run row27970Orientation.signs 7 0x4063607276b164b163b170b1b781))).map Grid.toRows)
private def box27970_10_gram28_run32 : Option (Grid 12) := box27970_10_gram28_run32Rows.map Grid.ofRows
private theorem box27970_10_gram28_run32_eq : (box27970_10_gram28_run0.bind (run row27970Orientation.signs 7 0x4063607276b164b163b170b1b781)) = box27970_10_gram28_run32 := by decide +kernel

private theorem box27970_10_gram28_run : box27970_10_gram27_left.bind (run row27970Orientation.signs 39 0x4063607276b164b163b170b1b78161b071b461b38193607276b143b170b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b471b498b391b381b361b343b1b781) = box27970_10_gram28_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x4063607276b164b163b170b1b78161b071b461b38193607276b143b170b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b471b498b391b381b361b343b1b781 box27970_10_gram28_run0_eq (box27970_10_gram28_run32_eq)

def box27970_10_gram28 : Tree 12 := .close 39 0x4063607276b164b163b170b1b78161b071b461b38193607276b143b170b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b471b498b391b381b361b343b1b781
private theorem box27970_10_gram28_checked : box27970_10_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram28_run (by decide +kernel)

private def box27970_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram27_right.bind (run row27970Orientation.signs 25 0x706276b170b160b1b78161b071b461b38193607276b170b1b781b03163b9619896b461b498b394b391b381b361b3b04343b1))).map Grid.toRows)
private def box27970_10_gram29_run0 : Option (Grid 12) := box27970_10_gram29_run0Rows.map Grid.ofRows
private theorem box27970_10_gram29_run0_eq : (box27970_10_gram27_right.bind (run row27970Orientation.signs 25 0x706276b170b160b1b78161b071b461b38193607276b170b1b781b03163b9619896b461b498b394b391b381b361b3b04343b1)) = box27970_10_gram29_run0 := by decide +kernel

private theorem box27970_10_gram29_run : box27970_10_gram27_right.bind (run row27970Orientation.signs 25 0x706276b170b160b1b78161b071b461b38193607276b170b1b781b03163b9619896b461b498b394b391b381b361b3b04343b1) = box27970_10_gram29_run0 :=
  box27970_10_gram29_run0_eq

def box27970_10_gram29 : Tree 12 := .close 25 0x706276b170b160b1b78161b071b461b38193607276b170b1b781b03163b9619896b461b498b394b391b381b361b3b04343b1
private theorem box27970_10_gram29_checked : box27970_10_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram29_run (by decide +kernel)

def box27970_10_gram27 : Tree 12 := .split 16 0x71b4b78171b4b78171b4b78171b4b78171b4b78143b891b871b481b3b781b451 3 11 (-127594070942670) box27970_10_gram28 box27970_10_gram29
private theorem box27970_10_gram27_checked : box27970_10_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram27_run box27970_10_gram27_left_eq box27970_10_gram27_right_eq box27970_10_gram28_checked box27970_10_gram29_checked

def box27970_10_gram25 : Tree 12 := .split 4 0xb083809363b998b3 1 11 (38568136762724) box27970_10_gram26 box27970_10_gram27
private theorem box27970_10_gram25_checked : box27970_10_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram25_run box27970_10_gram25_left_eq box27970_10_gram25_right_eq box27970_10_gram26_checked box27970_10_gram27_checked

def box27970_10_gram13 : Tree 12 := .split 0 0x0 3 11 (-139059443395828) box27970_10_gram14 box27970_10_gram25
theorem box27970_10_gram13_checked : box27970_10_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram13_run box27970_10_gram13_left_eq box27970_10_gram13_right_eq box27970_10_gram14_checked box27970_10_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
