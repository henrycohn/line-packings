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
private def box27970_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram1_right.bind (run row27970Orientation.signs 12 0x43b8b451b154b451b341b154b451b154b451b154b781b451))).map Grid.toRows)
private def box27970_9_gram45_run0 : Option (Grid 12) := box27970_9_gram45_run0Rows.map Grid.ofRows
private theorem box27970_9_gram45_run0_eq : (box27970_9_gram1_right.bind (run row27970Orientation.signs 12 0x43b8b451b154b451b341b154b451b154b451b154b781b451)) = box27970_9_gram45_run0 := by decide +kernel

private theorem box27970_9_gram45_run : box27970_9_gram1_right.bind (run row27970Orientation.signs 12 0x43b8b451b154b451b341b154b451b154b451b154b781b451) = box27970_9_gram45_run0 :=
  box27970_9_gram45_run0_eq

private def box27970_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram45_run0 0 0 1 11 (103360993645942) false).map Grid.toRows)
private def box27970_9_gram45_left : Option (Grid 12) := box27970_9_gram45_leftRows.map Grid.ofRows
private theorem box27970_9_gram45_left_eq : splitChild? row27970Orientation.signs box27970_9_gram45_run0 0 0 1 11 (103360993645942) false = box27970_9_gram45_left := by decide +kernel

private def box27970_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram45_run0 0 0 1 11 (103360993645942) true).map Grid.toRows)
private def box27970_9_gram45_right : Option (Grid 12) := box27970_9_gram45_rightRows.map Grid.ofRows
private theorem box27970_9_gram45_right_eq : splitChild? row27970Orientation.signs box27970_9_gram45_run0 0 0 1 11 (103360993645942) true = box27970_9_gram45_right := by decide +kernel

private def box27970_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram45_left.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b083908352738463b78182717541b3415341403142b063b973b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b150b1b451b341b031))).map Grid.toRows)
private def box27970_9_gram46_run0 : Option (Grid 12) := box27970_9_gram46_run0Rows.map Grid.ofRows
private theorem box27970_9_gram46_run0_eq : (box27970_9_gram45_left.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b083908352738463b78182717541b3415341403142b063b973b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b150b1b451b341b031)) = box27970_9_gram46_run0 := by decide +kernel

private def box27970_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram46_run0.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b08390835273))).map Grid.toRows)
private def box27970_9_gram46_run32 : Option (Grid 12) := box27970_9_gram46_run32Rows.map Grid.ofRows
private theorem box27970_9_gram46_run32_eq : (box27970_9_gram46_run0.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b08390835273)) = box27970_9_gram46_run32 := by decide +kernel

private def box27970_9_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram46_run32.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b3))).map Grid.toRows)
private def box27970_9_gram46_run64 : Option (Grid 12) := box27970_9_gram46_run64Rows.map Grid.ofRows
private theorem box27970_9_gram46_run64_eq : (box27970_9_gram46_run32.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b3)) = box27970_9_gram46_run64 := by decide +kernel

private def box27970_9_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram46_run64.bind (run row27970Orientation.signs 8 0x40a990a4a062a281a8718271a74194b0))).map Grid.toRows)
private def box27970_9_gram46_run96 : Option (Grid 12) := box27970_9_gram46_run96Rows.map Grid.ofRows
private theorem box27970_9_gram46_run96_eq : (box27970_9_gram46_run64.bind (run row27970Orientation.signs 8 0x40a990a4a062a281a8718271a74194b0)) = box27970_9_gram46_run96 := by decide +kernel

private theorem box27970_9_gram46_run : box27970_9_gram45_left.bind (run row27970Orientation.signs 104 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b083908352738463b78182717541b3415341403142b063b973b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b150b1b451b341b031) = box27970_9_gram46_run96 :=
  run_from_eq row27970Orientation.signs 32 72 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b083908352738463b78182717541b3415341403142b063b973b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b150b1b451b341b031 box27970_9_gram46_run0_eq (run_from_eq row27970Orientation.signs 32 40 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b08390835273 box27970_9_gram46_run32_eq (run_from_eq row27970Orientation.signs 32 8 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b3 box27970_9_gram46_run64_eq (box27970_9_gram46_run96_eq)))

def box27970_9_gram46 : Tree 12 := .close 104 0x40a990a4a062a281a8718271a74194b094a02190a8b960a992a6a095a1b4a2539253a06250b19281ba90ba40321060b990835273a25360b2a062219060b973b852b692a6a39592b480b4a194b27498b365b39683b08390835273a8638463a253a05360b2b7817541b3415341403194b063b973b843b852b6a39571b480b4b27498b365b364b391b39683b083908352738463b78182717541b3415341403142b063b973b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b150b1b451b341b031
private theorem box27970_9_gram46_checked : box27970_9_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram46_run (by decide +kernel)

private def box27970_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram45_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_9_gram47_run0 : Option (Grid 12) := box27970_9_gram47_run0Rows.map Grid.ofRows
private theorem box27970_9_gram47_run0_eq : (box27970_9_gram45_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_9_gram47_run0 := by decide +kernel

private theorem box27970_9_gram47_run : box27970_9_gram45_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_9_gram47_run0 :=
  box27970_9_gram47_run0_eq

def box27970_9_gram47 : Tree 12 := .close 1 0xb031
private theorem box27970_9_gram47_checked : box27970_9_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram47_run (by decide +kernel)

def box27970_9_gram45 : Tree 12 := .split 12 0x43b8b451b154b451b341b154b451b154b451b154b781b451 1 11 (103360993645942) box27970_9_gram46 box27970_9_gram47
theorem box27970_9_gram45_checked : box27970_9_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram45_run box27970_9_gram45_left_eq box27970_9_gram45_right_eq box27970_9_gram46_checked box27970_9_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
