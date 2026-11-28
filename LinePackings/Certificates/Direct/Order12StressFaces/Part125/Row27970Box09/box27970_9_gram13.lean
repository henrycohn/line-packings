module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_9_gram13_run : box27970_9_gram12_left.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram12_left :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram12_left

private def box27970_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram12_left 0 0 3 11 (-138420428953119) false).map Grid.toRows)
private def box27970_9_gram13_left : Option (Grid 12) := box27970_9_gram13_leftRows.map Grid.ofRows
private theorem box27970_9_gram13_left_eq : splitChild? row27970Orientation.signs box27970_9_gram12_left 0 0 3 11 (-138420428953119) false = box27970_9_gram13_left := by decide +kernel

private def box27970_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram12_left 0 0 3 11 (-138420428953119) true).map Grid.toRows)
private def box27970_9_gram13_right : Option (Grid 12) := box27970_9_gram13_rightRows.map Grid.ofRows
private theorem box27970_9_gram13_right_eq : splitChild? row27970Orientation.signs box27970_9_gram12_left 0 0 3 11 (-138420428953119) true = box27970_9_gram13_right := by decide +kernel

private def box27970_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram13_left.bind (run row27970Orientation.signs 3 0x809398b361b3))).map Grid.toRows)
private def box27970_9_gram14_run0 : Option (Grid 12) := box27970_9_gram14_run0Rows.map Grid.ofRows
private theorem box27970_9_gram14_run0_eq : (box27970_9_gram13_left.bind (run row27970Orientation.signs 3 0x809398b361b3)) = box27970_9_gram14_run0 := by decide +kernel

private theorem box27970_9_gram14_run : box27970_9_gram13_left.bind (run row27970Orientation.signs 3 0x809398b361b3) = box27970_9_gram14_run0 :=
  box27970_9_gram14_run0_eq

private def box27970_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram14_run0 0 0 1 11 (37783752431790) false).map Grid.toRows)
private def box27970_9_gram14_left : Option (Grid 12) := box27970_9_gram14_leftRows.map Grid.ofRows
private theorem box27970_9_gram14_left_eq : splitChild? row27970Orientation.signs box27970_9_gram14_run0 0 0 1 11 (37783752431790) false = box27970_9_gram14_left := by decide +kernel

private def box27970_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram14_run0 0 0 1 11 (37783752431790) true).map Grid.toRows)
private def box27970_9_gram14_right : Option (Grid 12) := box27970_9_gram14_rightRows.map Grid.ofRows
private theorem box27970_9_gram14_right_eq : splitChild? row27970Orientation.signs box27970_9_gram14_run0 0 0 1 11 (37783752431790) true = box27970_9_gram14_right := by decide +kernel

private def box27970_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram14_left.bind (run row27970Orientation.signs 4 0xb08371b4b781b451))).map Grid.toRows)
private def box27970_9_gram15_run0 : Option (Grid 12) := box27970_9_gram15_run0Rows.map Grid.ofRows
private theorem box27970_9_gram15_run0_eq : (box27970_9_gram14_left.bind (run row27970Orientation.signs 4 0xb08371b4b781b451)) = box27970_9_gram15_run0 := by decide +kernel

private theorem box27970_9_gram15_run : box27970_9_gram14_left.bind (run row27970Orientation.signs 4 0xb08371b4b781b451) = box27970_9_gram15_run0 :=
  box27970_9_gram15_run0_eq

private def box27970_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram15_run0 0 0 3 11 (-149930731162240) false).map Grid.toRows)
private def box27970_9_gram15_left : Option (Grid 12) := box27970_9_gram15_leftRows.map Grid.ofRows
private theorem box27970_9_gram15_left_eq : splitChild? row27970Orientation.signs box27970_9_gram15_run0 0 0 3 11 (-149930731162240) false = box27970_9_gram15_left := by decide +kernel

private def box27970_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram15_run0 0 0 3 11 (-149930731162240) true).map Grid.toRows)
private def box27970_9_gram15_right : Option (Grid 12) := box27970_9_gram15_rightRows.map Grid.ofRows
private theorem box27970_9_gram15_right_eq : splitChild? row27970Orientation.signs box27970_9_gram15_run0 0 0 3 11 (-149930731162240) true = box27970_9_gram15_right := by decide +kernel

private def box27970_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram15_left.bind (run row27970Orientation.signs 5 0x63b9968161b498b391b3))).map Grid.toRows)
private def box27970_9_gram16_run0 : Option (Grid 12) := box27970_9_gram16_run0Rows.map Grid.ofRows
private theorem box27970_9_gram16_run0_eq : (box27970_9_gram15_left.bind (run row27970Orientation.signs 5 0x63b9968161b498b391b3)) = box27970_9_gram16_run0 := by decide +kernel

private theorem box27970_9_gram16_run : box27970_9_gram15_left.bind (run row27970Orientation.signs 5 0x63b9968161b498b391b3) = box27970_9_gram16_run0 :=
  box27970_9_gram16_run0_eq

private def box27970_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram16_run0 0 0 1 11 (30550579646852) false).map Grid.toRows)
private def box27970_9_gram16_left : Option (Grid 12) := box27970_9_gram16_leftRows.map Grid.ofRows
private theorem box27970_9_gram16_left_eq : splitChild? row27970Orientation.signs box27970_9_gram16_run0 0 0 1 11 (30550579646852) false = box27970_9_gram16_left := by decide +kernel

private def box27970_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram16_run0 0 0 1 11 (30550579646852) true).map Grid.toRows)
private def box27970_9_gram16_right : Option (Grid 12) := box27970_9_gram16_rightRows.map Grid.ofRows
private theorem box27970_9_gram16_right_eq : splitChild? row27970Orientation.signs box27970_9_gram16_run0 0 0 1 11 (30550579646852) true = box27970_9_gram16_right := by decide +kernel

private def box27970_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram16_left.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78143b863b471b461b481b361b384b140b1b451b031))).map Grid.toRows)
private def box27970_9_gram17_run0 : Option (Grid 12) := box27970_9_gram17_run0Rows.map Grid.ofRows
private theorem box27970_9_gram17_run0_eq : (box27970_9_gram16_left.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78143b863b471b461b481b361b384b140b1b451b031)) = box27970_9_gram17_run0 := by decide +kernel

private theorem box27970_9_gram17_run : box27970_9_gram16_left.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78143b863b471b461b481b361b384b140b1b451b031) = box27970_9_gram17_run0 :=
  box27970_9_gram17_run0_eq

def box27970_9_gram17 : Tree 12 := .close 16 0x4063607276b164b170b1b78143b863b471b461b481b361b384b140b1b451b031
private theorem box27970_9_gram17_checked : box27970_9_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram17_run (by decide +kernel)

private def box27970_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram16_right.bind (run row27970Orientation.signs 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031))).map Grid.toRows)
private def box27970_9_gram18_run0 : Option (Grid 12) := box27970_9_gram18_run0Rows.map Grid.ofRows
private theorem box27970_9_gram18_run0_eq : (box27970_9_gram16_right.bind (run row27970Orientation.signs 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031)) = box27970_9_gram18_run0 := by decide +kernel

private theorem box27970_9_gram18_run : box27970_9_gram16_right.bind (run row27970Orientation.signs 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031) = box27970_9_gram18_run0 :=
  box27970_9_gram18_run0_eq

def box27970_9_gram18 : Tree 12 := .close 15 0x4063607276b164b170b1b78143b863b471b461b461b384b143b1b451b031
private theorem box27970_9_gram18_checked : box27970_9_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram18_run (by decide +kernel)

def box27970_9_gram16 : Tree 12 := .split 5 0x63b9968161b498b391b3 1 11 (30550579646852) box27970_9_gram17 box27970_9_gram18
private theorem box27970_9_gram16_checked : box27970_9_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram16_run box27970_9_gram16_left_eq box27970_9_gram16_right_eq box27970_9_gram17_checked box27970_9_gram18_checked

private def box27970_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram15_right.bind (run row27970Orientation.signs 27 0x8063607286b176b163b180b170b1b78161b063b98193607276b170b1b781968171b461b491b364b1b78191b8619898b391b381b3b031))).map Grid.toRows)
private def box27970_9_gram19_run0 : Option (Grid 12) := box27970_9_gram19_run0Rows.map Grid.ofRows
private theorem box27970_9_gram19_run0_eq : (box27970_9_gram15_right.bind (run row27970Orientation.signs 27 0x8063607286b176b163b180b170b1b78161b063b98193607276b170b1b781968171b461b491b364b1b78191b8619898b391b381b3b031)) = box27970_9_gram19_run0 := by decide +kernel

private theorem box27970_9_gram19_run : box27970_9_gram15_right.bind (run row27970Orientation.signs 27 0x8063607286b176b163b180b170b1b78161b063b98193607276b170b1b781968171b461b491b364b1b78191b8619898b391b381b3b031) = box27970_9_gram19_run0 :=
  box27970_9_gram19_run0_eq

def box27970_9_gram19 : Tree 12 := .close 27 0x8063607286b176b163b180b170b1b78161b063b98193607276b170b1b781968171b461b491b364b1b78191b8619898b391b381b3b031
private theorem box27970_9_gram19_checked : box27970_9_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram19_run (by decide +kernel)

def box27970_9_gram15 : Tree 12 := .split 4 0xb08371b4b781b451 3 11 (-149930731162240) box27970_9_gram16 box27970_9_gram19
private theorem box27970_9_gram15_checked : box27970_9_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram15_run box27970_9_gram15_left_eq box27970_9_gram15_right_eq box27970_9_gram16_checked box27970_9_gram19_checked

private def box27970_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram14_right.bind (run row27970Orientation.signs 11 0x40b1b08380b171b4b083809175b491b3b781b451b031))).map Grid.toRows)
private def box27970_9_gram20_run0 : Option (Grid 12) := box27970_9_gram20_run0Rows.map Grid.ofRows
private theorem box27970_9_gram20_run0_eq : (box27970_9_gram14_right.bind (run row27970Orientation.signs 11 0x40b1b08380b171b4b083809175b491b3b781b451b031)) = box27970_9_gram20_run0 := by decide +kernel

private theorem box27970_9_gram20_run : box27970_9_gram14_right.bind (run row27970Orientation.signs 11 0x40b1b08380b171b4b083809175b491b3b781b451b031) = box27970_9_gram20_run0 :=
  box27970_9_gram20_run0_eq

private def box27970_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram20_run0 0 0 3 11 (-149930731162240) false).map Grid.toRows)
private def box27970_9_gram20_left : Option (Grid 12) := box27970_9_gram20_leftRows.map Grid.ofRows
private theorem box27970_9_gram20_left_eq : splitChild? row27970Orientation.signs box27970_9_gram20_run0 0 0 3 11 (-149930731162240) false = box27970_9_gram20_left := by decide +kernel

private def box27970_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram20_run0 0 0 3 11 (-149930731162240) true).map Grid.toRows)
private def box27970_9_gram20_right : Option (Grid 12) := box27970_9_gram20_rightRows.map Grid.ofRows
private theorem box27970_9_gram20_right_eq : splitChild? row27970Orientation.signs box27970_9_gram20_run0 0 0 3 11 (-149930731162240) true = box27970_9_gram20_right := by decide +kernel

private def box27970_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram20_left.bind (run row27970Orientation.signs 32 0xa062a2313250213060b932a6a1b35273a253a05360b2534132509640a3b943b852b6ba7465b39083527375b184b164b1a791b7819781b26163b9619871b461b497a4a19481939683918350b140b1b78194b0a74097b873b863b471b470b498b391b380b3ba93b083a05360b253b143b180b150b1b781b031))).map Grid.toRows)
private def box27970_9_gram21_run0 : Option (Grid 12) := box27970_9_gram21_run0Rows.map Grid.ofRows
private theorem box27970_9_gram21_run0_eq : (box27970_9_gram20_left.bind (run row27970Orientation.signs 32 0xa062a2313250213060b932a6a1b35273a253a05360b2534132509640a3b943b852b6ba7465b39083527375b184b164b1a791b7819781b26163b9619871b461b497a4a19481939683918350b140b1b78194b0a74097b873b863b471b470b498b391b380b3ba93b083a05360b253b143b180b150b1b781b031)) = box27970_9_gram21_run0 := by decide +kernel

private def box27970_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram21_run0.bind (run row27970Orientation.signs 28 0xa062a2313250213060b932a6a1b35273a253a05360b2534132509640a3b943b852b6ba7465b39083527375b184b164b1a791b7819781b261))).map Grid.toRows)
private def box27970_9_gram21_run32 : Option (Grid 12) := box27970_9_gram21_run32Rows.map Grid.ofRows
private theorem box27970_9_gram21_run32_eq : (box27970_9_gram21_run0.bind (run row27970Orientation.signs 28 0xa062a2313250213060b932a6a1b35273a253a05360b2534132509640a3b943b852b6ba7465b39083527375b184b164b1a791b7819781b261)) = box27970_9_gram21_run32 := by decide +kernel

private theorem box27970_9_gram21_run : box27970_9_gram20_left.bind (run row27970Orientation.signs 60 0xa062a2313250213060b932a6a1b35273a253a05360b2534132509640a3b943b852b6ba7465b39083527375b184b164b1a791b7819781b26163b9619871b461b497a4a19481939683918350b140b1b78194b0a74097b873b863b471b470b498b391b380b3ba93b083a05360b253b143b180b150b1b781b031) = box27970_9_gram21_run32 :=
  run_from_eq row27970Orientation.signs 32 28 0xa062a2313250213060b932a6a1b35273a253a05360b2534132509640a3b943b852b6ba7465b39083527375b184b164b1a791b7819781b26163b9619871b461b497a4a19481939683918350b140b1b78194b0a74097b873b863b471b470b498b391b380b3ba93b083a05360b253b143b180b150b1b781b031 box27970_9_gram21_run0_eq (box27970_9_gram21_run32_eq)

def box27970_9_gram21 : Tree 12 := .close 60 0xa062a2313250213060b932a6a1b35273a253a05360b2534132509640a3b943b852b6ba7465b39083527375b184b164b1a791b7819781b26163b9619871b461b497a4a19481939683918350b140b1b78194b0a74097b873b863b471b470b498b391b380b3ba93b083a05360b253b143b180b150b1b781b031
private theorem box27970_9_gram21_checked : box27970_9_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram21_run (by decide +kernel)

private def box27970_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram20_right.bind (run row27970Orientation.signs 22 0xb08380b171b4b08380b1b78171b4b78171b461b3b08380b1b78163b98193968363b471b498b391b343b1b781))).map Grid.toRows)
private def box27970_9_gram22_run0 : Option (Grid 12) := box27970_9_gram22_run0Rows.map Grid.ofRows
private theorem box27970_9_gram22_run0_eq : (box27970_9_gram20_right.bind (run row27970Orientation.signs 22 0xb08380b171b4b08380b1b78171b4b78171b461b3b08380b1b78163b98193968363b471b498b391b343b1b781)) = box27970_9_gram22_run0 := by decide +kernel

private theorem box27970_9_gram22_run : box27970_9_gram20_right.bind (run row27970Orientation.signs 22 0xb08380b171b4b08380b1b78171b4b78171b461b3b08380b1b78163b98193968363b471b498b391b343b1b781) = box27970_9_gram22_run0 :=
  box27970_9_gram22_run0_eq

private def box27970_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram22_run0 0 0 1 11 (45016925216728) false).map Grid.toRows)
private def box27970_9_gram22_left : Option (Grid 12) := box27970_9_gram22_leftRows.map Grid.ofRows
private theorem box27970_9_gram22_left_eq : splitChild? row27970Orientation.signs box27970_9_gram22_run0 0 0 1 11 (45016925216728) false = box27970_9_gram22_left := by decide +kernel

private def box27970_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram22_run0 0 0 1 11 (45016925216728) true).map Grid.toRows)
private def box27970_9_gram22_right : Option (Grid 12) := box27970_9_gram22_rightRows.map Grid.ofRows
private theorem box27970_9_gram22_right_eq : splitChild? row27970Orientation.signs box27970_9_gram22_run0 0 0 1 11 (45016925216728) true = box27970_9_gram22_right := by decide +kernel

private def box27970_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram22_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b39083b781b451b031))).map Grid.toRows)
private def box27970_9_gram23_run0 : Option (Grid 12) := box27970_9_gram23_run0Rows.map Grid.ofRows
private theorem box27970_9_gram23_run0_eq : (box27970_9_gram22_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b39083b781b451b031)) = box27970_9_gram23_run0 := by decide +kernel

private theorem box27970_9_gram23_run : box27970_9_gram22_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b39083b781b451b031) = box27970_9_gram23_run0 :=
  box27970_9_gram23_run0_eq

def box27970_9_gram23 : Tree 12 := .close 12 0x706276b170b1b78160b971b461b481b39083b781b451b031
private theorem box27970_9_gram23_checked : box27970_9_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram23_run (by decide +kernel)

private def box27970_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram22_right.bind (run row27970Orientation.signs 28 0x61b0613063b960b99683b083908380636072706276b1b78160b963b471b461b470b461b380b3b083908364b143b180b140b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram24_run0 : Option (Grid 12) := box27970_9_gram24_run0Rows.map Grid.ofRows
private theorem box27970_9_gram24_run0_eq : (box27970_9_gram22_right.bind (run row27970Orientation.signs 28 0x61b0613063b960b99683b083908380636072706276b1b78160b963b471b461b470b461b380b3b083908364b143b180b140b1b781b451b031)) = box27970_9_gram24_run0 := by decide +kernel

private theorem box27970_9_gram24_run : box27970_9_gram22_right.bind (run row27970Orientation.signs 28 0x61b0613063b960b99683b083908380636072706276b1b78160b963b471b461b470b461b380b3b083908364b143b180b140b1b781b451b031) = box27970_9_gram24_run0 :=
  box27970_9_gram24_run0_eq

def box27970_9_gram24 : Tree 12 := .close 28 0x61b0613063b960b99683b083908380636072706276b1b78160b963b471b461b470b461b380b3b083908364b143b180b140b1b781b451b031
private theorem box27970_9_gram24_checked : box27970_9_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram24_run (by decide +kernel)

def box27970_9_gram22 : Tree 12 := .split 22 0xb08380b171b4b08380b1b78171b4b78171b461b3b08380b1b78163b98193968363b471b498b391b343b1b781 1 11 (45016925216728) box27970_9_gram23 box27970_9_gram24
private theorem box27970_9_gram22_checked : box27970_9_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram22_run box27970_9_gram22_left_eq box27970_9_gram22_right_eq box27970_9_gram23_checked box27970_9_gram24_checked

def box27970_9_gram20 : Tree 12 := .split 11 0x40b1b08380b171b4b083809175b491b3b781b451b031 3 11 (-149930731162240) box27970_9_gram21 box27970_9_gram22
private theorem box27970_9_gram20_checked : box27970_9_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram20_run box27970_9_gram20_left_eq box27970_9_gram20_right_eq box27970_9_gram21_checked box27970_9_gram22_checked

def box27970_9_gram14 : Tree 12 := .split 3 0x809398b361b3 1 11 (37783752431790) box27970_9_gram15 box27970_9_gram20
private theorem box27970_9_gram14_checked : box27970_9_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram14_run box27970_9_gram14_left_eq box27970_9_gram14_right_eq box27970_9_gram15_checked box27970_9_gram20_checked

private def box27970_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_9_gram25_run0 : Option (Grid 12) := box27970_9_gram25_run0Rows.map Grid.ofRows
private theorem box27970_9_gram25_run0_eq : (box27970_9_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_9_gram25_run0 := by decide +kernel

private theorem box27970_9_gram25_run : box27970_9_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_9_gram25_run0 :=
  box27970_9_gram25_run0_eq

private def box27970_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram25_run0 0 0 1 11 (37783752431790) false).map Grid.toRows)
private def box27970_9_gram25_left : Option (Grid 12) := box27970_9_gram25_leftRows.map Grid.ofRows
private theorem box27970_9_gram25_left_eq : splitChild? row27970Orientation.signs box27970_9_gram25_run0 0 0 1 11 (37783752431790) false = box27970_9_gram25_left := by decide +kernel

private def box27970_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram25_run0 0 0 1 11 (37783752431790) true).map Grid.toRows)
private def box27970_9_gram25_right : Option (Grid 12) := box27970_9_gram25_rightRows.map Grid.ofRows
private theorem box27970_9_gram25_right_eq : splitChild? row27970Orientation.signs box27970_9_gram25_run0 0 0 1 11 (37783752431790) true = box27970_9_gram25_right := by decide +kernel

private def box27970_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram25_left.bind (run row27970Orientation.signs 26 0xb631613063b99683607263b170b1768161b071b4607276b170b1b78171b461b4819391b361b3b78163b991b896b481b3b451b031))).map Grid.toRows)
private def box27970_9_gram26_run0 : Option (Grid 12) := box27970_9_gram26_run0Rows.map Grid.ofRows
private theorem box27970_9_gram26_run0_eq : (box27970_9_gram25_left.bind (run row27970Orientation.signs 26 0xb631613063b99683607263b170b1768161b071b4607276b170b1b78171b461b4819391b361b3b78163b991b896b481b3b451b031)) = box27970_9_gram26_run0 := by decide +kernel

private theorem box27970_9_gram26_run : box27970_9_gram25_left.bind (run row27970Orientation.signs 26 0xb631613063b99683607263b170b1768161b071b4607276b170b1b78171b461b4819391b361b3b78163b991b896b481b3b451b031) = box27970_9_gram26_run0 :=
  box27970_9_gram26_run0_eq

def box27970_9_gram26 : Tree 12 := .close 26 0xb631613063b99683607263b170b1768161b071b4607276b170b1b78171b461b4819391b361b3b78163b991b896b481b3b451b031
private theorem box27970_9_gram26_checked : box27970_9_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram26_run (by decide +kernel)

private def box27970_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram25_right.bind (run row27970Orientation.signs 4 0x43b891b884b1b451))).map Grid.toRows)
private def box27970_9_gram27_run0 : Option (Grid 12) := box27970_9_gram27_run0Rows.map Grid.ofRows
private theorem box27970_9_gram27_run0_eq : (box27970_9_gram25_right.bind (run row27970Orientation.signs 4 0x43b891b884b1b451)) = box27970_9_gram27_run0 := by decide +kernel

private theorem box27970_9_gram27_run : box27970_9_gram25_right.bind (run row27970Orientation.signs 4 0x43b891b884b1b451) = box27970_9_gram27_run0 :=
  box27970_9_gram27_run0_eq

private def box27970_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram27_run0 0 0 3 11 (-126910126743999) false).map Grid.toRows)
private def box27970_9_gram27_left : Option (Grid 12) := box27970_9_gram27_leftRows.map Grid.ofRows
private theorem box27970_9_gram27_left_eq : splitChild? row27970Orientation.signs box27970_9_gram27_run0 0 0 3 11 (-126910126743999) false = box27970_9_gram27_left := by decide +kernel

private def box27970_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram27_run0 0 0 3 11 (-126910126743999) true).map Grid.toRows)
private def box27970_9_gram27_right : Option (Grid 12) := box27970_9_gram27_rightRows.map Grid.ofRows
private theorem box27970_9_gram27_right_eq : splitChild? row27970Orientation.signs box27970_9_gram27_run0 0 0 3 11 (-126910126743999) true = box27970_9_gram27_right := by decide +kernel

private def box27970_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram27_left.bind (run row27970Orientation.signs 27 0x706276b1603161b061b3607276b170b1b781b03163b971b461b49683b04343b1b78143b8619863b471b498b391b381b361b343b1b781))).map Grid.toRows)
private def box27970_9_gram28_run0 : Option (Grid 12) := box27970_9_gram28_run0Rows.map Grid.ofRows
private theorem box27970_9_gram28_run0_eq : (box27970_9_gram27_left.bind (run row27970Orientation.signs 27 0x706276b1603161b061b3607276b170b1b781b03163b971b461b49683b04343b1b78143b8619863b471b498b391b381b361b343b1b781)) = box27970_9_gram28_run0 := by decide +kernel

private theorem box27970_9_gram28_run : box27970_9_gram27_left.bind (run row27970Orientation.signs 27 0x706276b1603161b061b3607276b170b1b781b03163b971b461b49683b04343b1b78143b8619863b471b498b391b381b361b343b1b781) = box27970_9_gram28_run0 :=
  box27970_9_gram28_run0_eq

def box27970_9_gram28 : Tree 12 := .close 27 0x706276b1603161b061b3607276b170b1b781b03163b971b461b49683b04343b1b78143b8619863b471b498b391b381b361b343b1b781
private theorem box27970_9_gram28_checked : box27970_9_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram28_run (by decide +kernel)

private def box27970_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram27_right.bind (run row27970Orientation.signs 26 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b9619896b471b461b498b394b391b381b361b343b1b781b031))).map Grid.toRows)
private def box27970_9_gram29_run0 : Option (Grid 12) := box27970_9_gram29_run0Rows.map Grid.ofRows
private theorem box27970_9_gram29_run0_eq : (box27970_9_gram27_right.bind (run row27970Orientation.signs 26 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b9619896b471b461b498b394b391b381b361b343b1b781b031)) = box27970_9_gram29_run0 := by decide +kernel

private theorem box27970_9_gram29_run : box27970_9_gram27_right.bind (run row27970Orientation.signs 26 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b9619896b471b461b498b394b391b381b361b343b1b781b031) = box27970_9_gram29_run0 :=
  box27970_9_gram29_run0_eq

def box27970_9_gram29 : Tree 12 := .close 26 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b9619896b471b461b498b394b391b381b361b343b1b781b031
private theorem box27970_9_gram29_checked : box27970_9_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram29_run (by decide +kernel)

def box27970_9_gram27 : Tree 12 := .split 4 0x43b891b884b1b451 3 11 (-126910126743999) box27970_9_gram28 box27970_9_gram29
private theorem box27970_9_gram27_checked : box27970_9_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram27_run box27970_9_gram27_left_eq box27970_9_gram27_right_eq box27970_9_gram28_checked box27970_9_gram29_checked

def box27970_9_gram25 : Tree 12 := .split 3 0xb083809398b3 1 11 (37783752431790) box27970_9_gram26 box27970_9_gram27
private theorem box27970_9_gram25_checked : box27970_9_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram25_run box27970_9_gram25_left_eq box27970_9_gram25_right_eq box27970_9_gram26_checked box27970_9_gram27_checked

def box27970_9_gram13 : Tree 12 := .split 0 0x0 3 11 (-138420428953119) box27970_9_gram14 box27970_9_gram25
theorem box27970_9_gram13_checked : box27970_9_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram13_run box27970_9_gram13_left_eq box27970_9_gram13_right_eq box27970_9_gram14_checked box27970_9_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
