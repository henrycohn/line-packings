module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

/-! # Gram checks for row 27970 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_8_gram13_run : box27970_8_gram12_left.bind (run row27970Orientation.signs 0 0x0) = box27970_8_gram12_left :=
  run_from_zero row27970Orientation.signs 0 box27970_8_gram12_left

private def box27970_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram12_left 0 0 3 11 (-137782141837352) false).map Grid.toRows)
private def box27970_8_gram13_left : Option (Grid 12) := box27970_8_gram13_leftRows.map Grid.ofRows
private theorem box27970_8_gram13_left_eq : splitChild? row27970Orientation.signs box27970_8_gram12_left 0 0 3 11 (-137782141837352) false = box27970_8_gram13_left := by decide +kernel

private def box27970_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram12_left 0 0 3 11 (-137782141837352) true).map Grid.toRows)
private def box27970_8_gram13_right : Option (Grid 12) := box27970_8_gram13_rightRows.map Grid.ofRows
private theorem box27970_8_gram13_right_eq : splitChild? row27970Orientation.signs box27970_8_gram12_left 0 0 3 11 (-137782141837352) true = box27970_8_gram13_right := by decide +kernel

private def box27970_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram13_left.bind (run row27970Orientation.signs 4 0x8093918398b361b3))).map Grid.toRows)
private def box27970_8_gram14_run0 : Option (Grid 12) := box27970_8_gram14_run0Rows.map Grid.ofRows
private theorem box27970_8_gram14_run0_eq : (box27970_8_gram13_left.bind (run row27970Orientation.signs 4 0x8093918398b361b3)) = box27970_8_gram14_run0 := by decide +kernel

private theorem box27970_8_gram14_run : box27970_8_gram13_left.bind (run row27970Orientation.signs 4 0x8093918398b361b3) = box27970_8_gram14_run0 :=
  box27970_8_gram14_run0_eq

private def box27970_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram14_run0 0 0 1 11 (37000208619493) false).map Grid.toRows)
private def box27970_8_gram14_left : Option (Grid 12) := box27970_8_gram14_leftRows.map Grid.ofRows
private theorem box27970_8_gram14_left_eq : splitChild? row27970Orientation.signs box27970_8_gram14_run0 0 0 1 11 (37000208619493) false = box27970_8_gram14_left := by decide +kernel

private def box27970_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram14_run0 0 0 1 11 (37000208619493) true).map Grid.toRows)
private def box27970_8_gram14_right : Option (Grid 12) := box27970_8_gram14_rightRows.map Grid.ofRows
private theorem box27970_8_gram14_right_eq : splitChild? row27970Orientation.signs box27970_8_gram14_run0 0 0 1 11 (37000208619493) true = box27970_8_gram14_right := by decide +kernel

private def box27970_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram14_left.bind (run row27970Orientation.signs 10 0x71b4b083b78171b4b78171b461b464b1b781b451))).map Grid.toRows)
private def box27970_8_gram15_run0 : Option (Grid 12) := box27970_8_gram15_run0Rows.map Grid.ofRows
private theorem box27970_8_gram15_run0_eq : (box27970_8_gram14_left.bind (run row27970Orientation.signs 10 0x71b4b083b78171b4b78171b461b464b1b781b451)) = box27970_8_gram15_run0 := by decide +kernel

private theorem box27970_8_gram15_run : box27970_8_gram14_left.bind (run row27970Orientation.signs 10 0x71b4b083b78171b4b78171b461b464b1b781b451) = box27970_8_gram15_run0 :=
  box27970_8_gram15_run0_eq

private def box27970_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram15_run0 0 0 3 11 (-149337252581278) false).map Grid.toRows)
private def box27970_8_gram15_left : Option (Grid 12) := box27970_8_gram15_leftRows.map Grid.ofRows
private theorem box27970_8_gram15_left_eq : splitChild? row27970Orientation.signs box27970_8_gram15_run0 0 0 3 11 (-149337252581278) false = box27970_8_gram15_left := by decide +kernel

private def box27970_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram15_run0 0 0 3 11 (-149337252581278) true).map Grid.toRows)
private def box27970_8_gram15_right : Option (Grid 12) := box27970_8_gram15_rightRows.map Grid.ofRows
private theorem box27970_8_gram15_right_eq : splitChild? row27970Orientation.signs box27970_8_gram15_run0 0 0 3 11 (-149337252581278) true = box27970_8_gram15_right := by decide +kernel

private def box27970_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram15_left.bind (run row27970Orientation.signs 3 0x619898b391b3))).map Grid.toRows)
private def box27970_8_gram16_run0 : Option (Grid 12) := box27970_8_gram16_run0Rows.map Grid.ofRows
private theorem box27970_8_gram16_run0_eq : (box27970_8_gram15_left.bind (run row27970Orientation.signs 3 0x619898b391b3)) = box27970_8_gram16_run0 := by decide +kernel

private theorem box27970_8_gram16_run : box27970_8_gram15_left.bind (run row27970Orientation.signs 3 0x619898b391b3) = box27970_8_gram16_run0 :=
  box27970_8_gram16_run0_eq

private def box27970_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram16_run0 0 0 1 11 (29615621508792) false).map Grid.toRows)
private def box27970_8_gram16_left : Option (Grid 12) := box27970_8_gram16_leftRows.map Grid.ofRows
private theorem box27970_8_gram16_left_eq : splitChild? row27970Orientation.signs box27970_8_gram16_run0 0 0 1 11 (29615621508792) false = box27970_8_gram16_left := by decide +kernel

private def box27970_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram16_run0 0 0 1 11 (29615621508792) true).map Grid.toRows)
private def box27970_8_gram16_right : Option (Grid 12) := box27970_8_gram16_rightRows.map Grid.ofRows
private theorem box27970_8_gram16_right_eq : splitChild? row27970Orientation.signs box27970_8_gram16_run0 0 0 1 11 (29615621508792) true = box27970_8_gram16_right := by decide +kernel

private def box27970_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram16_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b3b7819681b451b031))).map Grid.toRows)
private def box27970_8_gram17_run0 : Option (Grid 12) := box27970_8_gram17_run0Rows.map Grid.ofRows
private theorem box27970_8_gram17_run0_eq : (box27970_8_gram16_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b3b7819681b451b031)) = box27970_8_gram17_run0 := by decide +kernel

private theorem box27970_8_gram17_run : box27970_8_gram16_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b3b7819681b451b031) = box27970_8_gram17_run0 :=
  box27970_8_gram17_run0_eq

def box27970_8_gram17 : Tree 12 := .close 12 0x706276b170b1b78160b971b461b481b3b7819681b451b031
private theorem box27970_8_gram17_checked : box27970_8_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram17_run (by decide +kernel)

private def box27970_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram16_right.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78163b943b863b471b461b484b143b19681b451b031))).map Grid.toRows)
private def box27970_8_gram18_run0 : Option (Grid 12) := box27970_8_gram18_run0Rows.map Grid.ofRows
private theorem box27970_8_gram18_run0_eq : (box27970_8_gram16_right.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78163b943b863b471b461b484b143b19681b451b031)) = box27970_8_gram18_run0 := by decide +kernel

private theorem box27970_8_gram18_run : box27970_8_gram16_right.bind (run row27970Orientation.signs 16 0x4063607276b164b170b1b78163b943b863b471b461b484b143b19681b451b031) = box27970_8_gram18_run0 :=
  box27970_8_gram18_run0_eq

def box27970_8_gram18 : Tree 12 := .close 16 0x4063607276b164b170b1b78163b943b863b471b461b484b143b19681b451b031
private theorem box27970_8_gram18_checked : box27970_8_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram18_run (by decide +kernel)

def box27970_8_gram16 : Tree 12 := .split 3 0x619898b391b3 1 11 (29615621508792) box27970_8_gram17 box27970_8_gram18
private theorem box27970_8_gram16_checked : box27970_8_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram16_run box27970_8_gram16_left_eq box27970_8_gram16_right_eq box27970_8_gram17_checked box27970_8_gram18_checked

private def box27970_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram15_right.bind (run row27970Orientation.signs 23 0x60838063607286b176b163b170b1b78161b063b971b4607276b180b170b160b1b7819681619898b391b381b3b031))).map Grid.toRows)
private def box27970_8_gram19_run0 : Option (Grid 12) := box27970_8_gram19_run0Rows.map Grid.ofRows
private theorem box27970_8_gram19_run0_eq : (box27970_8_gram15_right.bind (run row27970Orientation.signs 23 0x60838063607286b176b163b170b1b78161b063b971b4607276b180b170b160b1b7819681619898b391b381b3b031)) = box27970_8_gram19_run0 := by decide +kernel

private theorem box27970_8_gram19_run : box27970_8_gram15_right.bind (run row27970Orientation.signs 23 0x60838063607286b176b163b170b1b78161b063b971b4607276b180b170b160b1b7819681619898b391b381b3b031) = box27970_8_gram19_run0 :=
  box27970_8_gram19_run0_eq

def box27970_8_gram19 : Tree 12 := .close 23 0x60838063607286b176b163b170b1b78161b063b971b4607276b180b170b160b1b7819681619898b391b381b3b031
private theorem box27970_8_gram19_checked : box27970_8_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram19_run (by decide +kernel)

def box27970_8_gram15 : Tree 12 := .split 10 0x71b4b083b78171b4b78171b461b464b1b781b451 3 11 (-149337252581278) box27970_8_gram16 box27970_8_gram19
private theorem box27970_8_gram15_checked : box27970_8_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram15_run box27970_8_gram15_left_eq box27970_8_gram15_right_eq box27970_8_gram16_checked box27970_8_gram19_checked

private def box27970_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram14_right.bind (run row27970Orientation.signs 10 0x71b4b08380b1b083809175b491b3b781b451b031))).map Grid.toRows)
private def box27970_8_gram20_run0 : Option (Grid 12) := box27970_8_gram20_run0Rows.map Grid.ofRows
private theorem box27970_8_gram20_run0_eq : (box27970_8_gram14_right.bind (run row27970Orientation.signs 10 0x71b4b08380b1b083809175b491b3b781b451b031)) = box27970_8_gram20_run0 := by decide +kernel

private theorem box27970_8_gram20_run : box27970_8_gram14_right.bind (run row27970Orientation.signs 10 0x71b4b08380b1b083809175b491b3b781b451b031) = box27970_8_gram20_run0 :=
  box27970_8_gram20_run0_eq

private def box27970_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram20_run0 0 0 3 11 (-149337252581278) false).map Grid.toRows)
private def box27970_8_gram20_left : Option (Grid 12) := box27970_8_gram20_leftRows.map Grid.ofRows
private theorem box27970_8_gram20_left_eq : splitChild? row27970Orientation.signs box27970_8_gram20_run0 0 0 3 11 (-149337252581278) false = box27970_8_gram20_left := by decide +kernel

private def box27970_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram20_run0 0 0 3 11 (-149337252581278) true).map Grid.toRows)
private def box27970_8_gram20_right : Option (Grid 12) := box27970_8_gram20_rightRows.map Grid.ofRows
private theorem box27970_8_gram20_right_eq : splitChild? row27970Orientation.signs box27970_8_gram20_run0 0 0 3 11 (-149337252581278) true = box27970_8_gram20_right := by decide +kernel

private def box27970_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram20_left.bind (run row27970Orientation.signs 32 0xa062a2818271213032a6a893a193a253a05360b2b26153413270a3b973b843b852b6ba7461b3ba9360835273a86375b184b1a791b781978163b971b461b470b497a4a19481939683918350b140b1b78194b0a74063b997b873b896b463b471b498b365b391b3b083a05353b143b180b170b150b140b1b781b03194b0))).map Grid.toRows)
private def box27970_8_gram21_run0 : Option (Grid 12) := box27970_8_gram21_run0Rows.map Grid.ofRows
private theorem box27970_8_gram21_run0_eq : (box27970_8_gram20_left.bind (run row27970Orientation.signs 32 0xa062a2818271213032a6a893a193a253a05360b2b26153413270a3b973b843b852b6ba7461b3ba9360835273a86375b184b1a791b781978163b971b461b470b497a4a19481939683918350b140b1b78194b0a74063b997b873b896b463b471b498b365b391b3b083a05353b143b180b170b150b140b1b781b03194b0)) = box27970_8_gram21_run0 := by decide +kernel

private def box27970_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram21_run0.bind (run row27970Orientation.signs 30 0xa062a2818271213032a6a893a193a253a05360b2b26153413270a3b973b843b852b6ba7461b3ba9360835273a86375b184b1a791b781978163b971b4))).map Grid.toRows)
private def box27970_8_gram21_run32 : Option (Grid 12) := box27970_8_gram21_run32Rows.map Grid.ofRows
private theorem box27970_8_gram21_run32_eq : (box27970_8_gram21_run0.bind (run row27970Orientation.signs 30 0xa062a2818271213032a6a893a193a253a05360b2b26153413270a3b973b843b852b6ba7461b3ba9360835273a86375b184b1a791b781978163b971b4)) = box27970_8_gram21_run32 := by decide +kernel

private theorem box27970_8_gram21_run : box27970_8_gram20_left.bind (run row27970Orientation.signs 62 0xa062a2818271213032a6a893a193a253a05360b2b26153413270a3b973b843b852b6ba7461b3ba9360835273a86375b184b1a791b781978163b971b461b470b497a4a19481939683918350b140b1b78194b0a74063b997b873b896b463b471b498b365b391b3b083a05353b143b180b170b150b140b1b781b03194b0) = box27970_8_gram21_run32 :=
  run_from_eq row27970Orientation.signs 32 30 0xa062a2818271213032a6a893a193a253a05360b2b26153413270a3b973b843b852b6ba7461b3ba9360835273a86375b184b1a791b781978163b971b461b470b497a4a19481939683918350b140b1b78194b0a74063b997b873b896b463b471b498b365b391b3b083a05353b143b180b170b150b140b1b781b03194b0 box27970_8_gram21_run0_eq (box27970_8_gram21_run32_eq)

def box27970_8_gram21 : Tree 12 := .close 62 0xa062a2818271213032a6a893a193a253a05360b2b26153413270a3b973b843b852b6ba7461b3ba9360835273a86375b184b1a791b781978163b971b461b470b497a4a19481939683918350b140b1b78194b0a74063b997b873b896b463b471b498b365b391b3b083a05353b143b180b170b150b140b1b781b03194b0
private theorem box27970_8_gram21_checked : box27970_8_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram21_run (by decide +kernel)

private def box27970_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram20_right.bind (run row27970Orientation.signs 11 0x63b971b49683b08380b1b78163b9619863b498b343b1))).map Grid.toRows)
private def box27970_8_gram22_run0 : Option (Grid 12) := box27970_8_gram22_run0Rows.map Grid.ofRows
private theorem box27970_8_gram22_run0_eq : (box27970_8_gram20_right.bind (run row27970Orientation.signs 11 0x63b971b49683b08380b1b78163b9619863b498b343b1)) = box27970_8_gram22_run0 := by decide +kernel

private theorem box27970_8_gram22_run : box27970_8_gram20_right.bind (run row27970Orientation.signs 11 0x63b971b49683b08380b1b78163b9619863b498b343b1) = box27970_8_gram22_run0 :=
  box27970_8_gram22_run0_eq

private def box27970_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram22_run0 0 0 1 11 (44384795730193) false).map Grid.toRows)
private def box27970_8_gram22_left : Option (Grid 12) := box27970_8_gram22_leftRows.map Grid.ofRows
private theorem box27970_8_gram22_left_eq : splitChild? row27970Orientation.signs box27970_8_gram22_run0 0 0 1 11 (44384795730193) false = box27970_8_gram22_left := by decide +kernel

private def box27970_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram22_run0 0 0 1 11 (44384795730193) true).map Grid.toRows)
private def box27970_8_gram22_right : Option (Grid 12) := box27970_8_gram22_rightRows.map Grid.ofRows
private theorem box27970_8_gram22_right_eq : splitChild? row27970Orientation.signs box27970_8_gram22_run0 0 0 1 11 (44384795730193) true = box27970_8_gram22_right := by decide +kernel

private def box27970_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram22_left.bind (run row27970Orientation.signs 10 0x706276b170b1b78160b971b461b481b3b451b031))).map Grid.toRows)
private def box27970_8_gram23_run0 : Option (Grid 12) := box27970_8_gram23_run0Rows.map Grid.ofRows
private theorem box27970_8_gram23_run0_eq : (box27970_8_gram22_left.bind (run row27970Orientation.signs 10 0x706276b170b1b78160b971b461b481b3b451b031)) = box27970_8_gram23_run0 := by decide +kernel

private theorem box27970_8_gram23_run : box27970_8_gram22_left.bind (run row27970Orientation.signs 10 0x706276b170b1b78160b971b461b481b3b451b031) = box27970_8_gram23_run0 :=
  box27970_8_gram23_run0_eq

def box27970_8_gram23 : Tree 12 := .close 10 0x706276b170b1b78160b971b461b481b3b451b031
private theorem box27970_8_gram23_checked : box27970_8_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram23_run (by decide +kernel)

private def box27970_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram22_right.bind (run row27970Orientation.signs 32 0x40a9a0b690b6ba749683b0839083608380636072706276b140b1b78194b0a74060b9a09563b471b461b470b461b3b083908364b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram24_run0 : Option (Grid 12) := box27970_8_gram24_run0Rows.map Grid.ofRows
private theorem box27970_8_gram24_run0_eq : (box27970_8_gram22_right.bind (run row27970Orientation.signs 32 0x40a9a0b690b6ba749683b0839083608380636072706276b140b1b78194b0a74060b9a09563b471b461b470b461b3b083908364b143b180b150b140b1b781b451b031)) = box27970_8_gram24_run0 := by decide +kernel

private def box27970_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram24_run0.bind (run row27970Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box27970_8_gram24_run32 : Option (Grid 12) := box27970_8_gram24_run32Rows.map Grid.ofRows
private theorem box27970_8_gram24_run32_eq : (box27970_8_gram24_run0.bind (run row27970Orientation.signs 1 0x40a9)) = box27970_8_gram24_run32 := by decide +kernel

private theorem box27970_8_gram24_run : box27970_8_gram22_right.bind (run row27970Orientation.signs 33 0x40a9a0b690b6ba749683b0839083608380636072706276b140b1b78194b0a74060b9a09563b471b461b470b461b3b083908364b143b180b150b140b1b781b451b031) = box27970_8_gram24_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x40a9a0b690b6ba749683b0839083608380636072706276b140b1b78194b0a74060b9a09563b471b461b470b461b3b083908364b143b180b150b140b1b781b451b031 box27970_8_gram24_run0_eq (box27970_8_gram24_run32_eq)

def box27970_8_gram24 : Tree 12 := .close 33 0x40a9a0b690b6ba749683b0839083608380636072706276b140b1b78194b0a74060b9a09563b471b461b470b461b3b083908364b143b180b150b140b1b781b451b031
private theorem box27970_8_gram24_checked : box27970_8_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram24_run (by decide +kernel)

def box27970_8_gram22 : Tree 12 := .split 11 0x63b971b49683b08380b1b78163b9619863b498b343b1 1 11 (44384795730193) box27970_8_gram23 box27970_8_gram24
private theorem box27970_8_gram22_checked : box27970_8_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram22_run box27970_8_gram22_left_eq box27970_8_gram22_right_eq box27970_8_gram23_checked box27970_8_gram24_checked

def box27970_8_gram20 : Tree 12 := .split 10 0x71b4b08380b1b083809175b491b3b781b451b031 3 11 (-149337252581278) box27970_8_gram21 box27970_8_gram22
private theorem box27970_8_gram20_checked : box27970_8_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram20_run box27970_8_gram20_left_eq box27970_8_gram20_right_eq box27970_8_gram21_checked box27970_8_gram22_checked

def box27970_8_gram14 : Tree 12 := .split 4 0x8093918398b361b3 1 11 (37000208619493) box27970_8_gram15 box27970_8_gram20
private theorem box27970_8_gram14_checked : box27970_8_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram14_run box27970_8_gram14_left_eq box27970_8_gram14_right_eq box27970_8_gram15_checked box27970_8_gram20_checked

private def box27970_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_8_gram25_run0 : Option (Grid 12) := box27970_8_gram25_run0Rows.map Grid.ofRows
private theorem box27970_8_gram25_run0_eq : (box27970_8_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_8_gram25_run0 := by decide +kernel

private theorem box27970_8_gram25_run : box27970_8_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_8_gram25_run0 :=
  box27970_8_gram25_run0_eq

private def box27970_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram25_run0 0 0 1 11 (37000208619493) false).map Grid.toRows)
private def box27970_8_gram25_left : Option (Grid 12) := box27970_8_gram25_leftRows.map Grid.ofRows
private theorem box27970_8_gram25_left_eq : splitChild? row27970Orientation.signs box27970_8_gram25_run0 0 0 1 11 (37000208619493) false = box27970_8_gram25_left := by decide +kernel

private def box27970_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram25_run0 0 0 1 11 (37000208619493) true).map Grid.toRows)
private def box27970_8_gram25_right : Option (Grid 12) := box27970_8_gram25_rightRows.map Grid.ofRows
private theorem box27970_8_gram25_right_eq : splitChild? row27970Orientation.signs box27970_8_gram25_run0 0 0 1 11 (37000208619493) true = box27970_8_gram25_right := by decide +kernel

private def box27970_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram25_left.bind (run row27970Orientation.signs 32 0x631063b960b960988063607263b180b170b1b7819681768161b071b4607276b170b1b78161b091b871b48193607276b170b1b78171b461b491b361b3b78163b991b896b471b481b3b781b451b031))).map Grid.toRows)
private def box27970_8_gram26_run0 : Option (Grid 12) := box27970_8_gram26_run0Rows.map Grid.ofRows
private theorem box27970_8_gram26_run0_eq : (box27970_8_gram25_left.bind (run row27970Orientation.signs 32 0x631063b960b960988063607263b180b170b1b7819681768161b071b4607276b170b1b78161b091b871b48193607276b170b1b78171b461b491b361b3b78163b991b896b471b481b3b781b451b031)) = box27970_8_gram26_run0 := by decide +kernel

private def box27970_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram26_run0.bind (run row27970Orientation.signs 7 0x631063b960b960988063607263b1))).map Grid.toRows)
private def box27970_8_gram26_run32 : Option (Grid 12) := box27970_8_gram26_run32Rows.map Grid.ofRows
private theorem box27970_8_gram26_run32_eq : (box27970_8_gram26_run0.bind (run row27970Orientation.signs 7 0x631063b960b960988063607263b1)) = box27970_8_gram26_run32 := by decide +kernel

private theorem box27970_8_gram26_run : box27970_8_gram25_left.bind (run row27970Orientation.signs 39 0x631063b960b960988063607263b180b170b1b7819681768161b071b4607276b170b1b78161b091b871b48193607276b170b1b78171b461b491b361b3b78163b991b896b471b481b3b781b451b031) = box27970_8_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x631063b960b960988063607263b180b170b1b7819681768161b071b4607276b170b1b78161b091b871b48193607276b170b1b78171b461b491b361b3b78163b991b896b471b481b3b781b451b031 box27970_8_gram26_run0_eq (box27970_8_gram26_run32_eq)

def box27970_8_gram26 : Tree 12 := .close 39 0x631063b960b960988063607263b180b170b1b7819681768161b071b4607276b170b1b78161b091b871b48193607276b170b1b78171b461b491b361b3b78163b991b896b471b481b3b781b451b031
private theorem box27970_8_gram26_checked : box27970_8_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram26_run (by decide +kernel)

private def box27970_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram25_right.bind (run row27970Orientation.signs 16 0x71b440b1b78171b461b4b04343b1b78143b891b871b481b384b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram27_run0 : Option (Grid 12) := box27970_8_gram27_run0Rows.map Grid.ofRows
private theorem box27970_8_gram27_run0_eq : (box27970_8_gram25_right.bind (run row27970Orientation.signs 16 0x71b440b1b78171b461b4b04343b1b78143b891b871b481b384b1b781b451b031)) = box27970_8_gram27_run0 := by decide +kernel

private theorem box27970_8_gram27_run : box27970_8_gram25_right.bind (run row27970Orientation.signs 16 0x71b440b1b78171b461b4b04343b1b78143b891b871b481b384b1b781b451b031) = box27970_8_gram27_run0 :=
  box27970_8_gram27_run0_eq

private def box27970_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram27_run0 0 0 3 11 (-126227031093426) false).map Grid.toRows)
private def box27970_8_gram27_left : Option (Grid 12) := box27970_8_gram27_leftRows.map Grid.ofRows
private theorem box27970_8_gram27_left_eq : splitChild? row27970Orientation.signs box27970_8_gram27_run0 0 0 3 11 (-126227031093426) false = box27970_8_gram27_left := by decide +kernel

private def box27970_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram27_run0 0 0 3 11 (-126227031093426) true).map Grid.toRows)
private def box27970_8_gram27_right : Option (Grid 12) := box27970_8_gram27_rightRows.map Grid.ofRows
private theorem box27970_8_gram27_right_eq : splitChild? row27970Orientation.signs box27970_8_gram27_run0 0 0 3 11 (-126227031093426) true = box27970_8_gram27_right := by decide +kernel

private def box27970_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram27_left.bind (run row27970Orientation.signs 22 0x706276b1b781603161b0631063b9619871b48193607276b170b1b781968171b498b391b381b361b3b781b031))).map Grid.toRows)
private def box27970_8_gram28_run0 : Option (Grid 12) := box27970_8_gram28_run0Rows.map Grid.ofRows
private theorem box27970_8_gram28_run0_eq : (box27970_8_gram27_left.bind (run row27970Orientation.signs 22 0x706276b1b781603161b0631063b9619871b48193607276b170b1b781968171b498b391b381b361b3b781b031)) = box27970_8_gram28_run0 := by decide +kernel

private theorem box27970_8_gram28_run : box27970_8_gram27_left.bind (run row27970Orientation.signs 22 0x706276b1b781603161b0631063b9619871b48193607276b170b1b781968171b498b391b381b361b3b781b031) = box27970_8_gram28_run0 :=
  box27970_8_gram28_run0_eq

def box27970_8_gram28 : Tree 12 := .close 22 0x706276b1b781603161b0631063b9619871b48193607276b170b1b781968171b498b391b381b361b3b781b031
private theorem box27970_8_gram28_checked : box27970_8_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram28_run (by decide +kernel)

private def box27970_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram27_right.bind (run row27970Orientation.signs 24 0x94a0a0b6a095a093ba43607276b170b160b1b7819031a3b9619871b498b394b391b381b361b3ba4343b150b1b781b031))).map Grid.toRows)
private def box27970_8_gram29_run0 : Option (Grid 12) := box27970_8_gram29_run0Rows.map Grid.ofRows
private theorem box27970_8_gram29_run0_eq : (box27970_8_gram27_right.bind (run row27970Orientation.signs 24 0x94a0a0b6a095a093ba43607276b170b160b1b7819031a3b9619871b498b394b391b381b361b3ba4343b150b1b781b031)) = box27970_8_gram29_run0 := by decide +kernel

private theorem box27970_8_gram29_run : box27970_8_gram27_right.bind (run row27970Orientation.signs 24 0x94a0a0b6a095a093ba43607276b170b160b1b7819031a3b9619871b498b394b391b381b361b3ba4343b150b1b781b031) = box27970_8_gram29_run0 :=
  box27970_8_gram29_run0_eq

def box27970_8_gram29 : Tree 12 := .close 24 0x94a0a0b6a095a093ba43607276b170b160b1b7819031a3b9619871b498b394b391b381b361b3ba4343b150b1b781b031
private theorem box27970_8_gram29_checked : box27970_8_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram29_run (by decide +kernel)

def box27970_8_gram27 : Tree 12 := .split 16 0x71b440b1b78171b461b4b04343b1b78143b891b871b481b384b1b781b451b031 3 11 (-126227031093426) box27970_8_gram28 box27970_8_gram29
private theorem box27970_8_gram27_checked : box27970_8_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram27_run box27970_8_gram27_left_eq box27970_8_gram27_right_eq box27970_8_gram28_checked box27970_8_gram29_checked

def box27970_8_gram25 : Tree 12 := .split 3 0xb083809398b3 1 11 (37000208619493) box27970_8_gram26 box27970_8_gram27
private theorem box27970_8_gram25_checked : box27970_8_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram25_run box27970_8_gram25_left_eq box27970_8_gram25_right_eq box27970_8_gram26_checked box27970_8_gram27_checked

def box27970_8_gram13 : Tree 12 := .split 0 0x0 3 11 (-137782141837352) box27970_8_gram14 box27970_8_gram25
theorem box27970_8_gram13_checked : box27970_8_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram13_run box27970_8_gram13_left_eq box27970_8_gram13_right_eq box27970_8_gram14_checked box27970_8_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
