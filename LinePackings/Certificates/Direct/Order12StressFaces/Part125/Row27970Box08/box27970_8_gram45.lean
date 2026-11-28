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
private def box27970_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram1_right.bind (run row27970Orientation.signs 17 0x43b8b451b34143b8b154b451b341b154b451b154b451b154b451b154b451b154b451))).map Grid.toRows)
private def box27970_8_gram45_run0 : Option (Grid 12) := box27970_8_gram45_run0Rows.map Grid.ofRows
private theorem box27970_8_gram45_run0_eq : (box27970_8_gram1_right.bind (run row27970Orientation.signs 17 0x43b8b451b34143b8b154b451b341b154b451b154b451b154b451b154b451b154b451)) = box27970_8_gram45_run0 := by decide +kernel

private theorem box27970_8_gram45_run : box27970_8_gram1_right.bind (run row27970Orientation.signs 17 0x43b8b451b34143b8b154b451b341b154b451b154b451b154b451b154b451b154b451) = box27970_8_gram45_run0 :=
  box27970_8_gram45_run0_eq

private def box27970_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram45_run0 0 0 1 11 (102336627742521) false).map Grid.toRows)
private def box27970_8_gram45_left : Option (Grid 12) := box27970_8_gram45_leftRows.map Grid.ofRows
private theorem box27970_8_gram45_left_eq : splitChild? row27970Orientation.signs box27970_8_gram45_run0 0 0 1 11 (102336627742521) false = box27970_8_gram45_left := by decide +kernel

private def box27970_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram45_run0 0 0 1 11 (102336627742521) true).map Grid.toRows)
private def box27970_8_gram45_right : Option (Grid 12) := box27970_8_gram45_rightRows.map Grid.ofRows
private theorem box27970_8_gram45_right_eq : splitChild? row27970Orientation.signs box27970_8_gram45_run0 0 0 1 11 (102336627742521) true = box27970_8_gram45_right := by decide +kernel

private def box27970_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram45_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b08390835273b7817541b341534142b063b997b873b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b1b781b451b341b031))).map Grid.toRows)
private def box27970_8_gram46_run0 : Option (Grid 12) := box27970_8_gram46_run0Rows.map Grid.ofRows
private theorem box27970_8_gram46_run0_eq : (box27970_8_gram45_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b08390835273b7817541b341534142b063b997b873b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b1b781b451b341b031)) = box27970_8_gram46_run0 := by decide +kernel

private def box27970_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram46_run0.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b083))).map Grid.toRows)
private def box27970_8_gram46_run32 : Option (Grid 12) := box27970_8_gram46_run32Rows.map Grid.ofRows
private theorem box27970_8_gram46_run32_eq : (box27970_8_gram46_run0.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b083)) = box27970_8_gram46_run32 := by decide +kernel

private def box27970_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram46_run32.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a062))).map Grid.toRows)
private def box27970_8_gram46_run64 : Option (Grid 12) := box27970_8_gram46_run64Rows.map Grid.ofRows
private theorem box27970_8_gram46_run64_eq : (box27970_8_gram46_run32.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a062)) = box27970_8_gram46_run64 := by decide +kernel

private def box27970_8_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram46_run64.bind (run row27970Orientation.signs 11 0x90a4a062a281827194a0219060a99253a05360b2a062))).map Grid.toRows)
private def box27970_8_gram46_run96 : Option (Grid 12) := box27970_8_gram46_run96Rows.map Grid.ofRows
private theorem box27970_8_gram46_run96_eq : (box27970_8_gram46_run64.bind (run row27970Orientation.signs 11 0x90a4a062a281827194a0219060a99253a05360b2a062)) = box27970_8_gram46_run96 := by decide +kernel

private theorem box27970_8_gram46_run : box27970_8_gram45_left.bind (run row27970Orientation.signs 107 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b08390835273b7817541b341534142b063b997b873b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b1b781b451b341b031) = box27970_8_gram46_run96 :=
  run_from_eq row27970Orientation.signs 32 75 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b08390835273b7817541b341534142b063b997b873b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b1b781b451b341b031 box27970_8_gram46_run0_eq (run_from_eq row27970Orientation.signs 32 43 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b083 box27970_8_gram46_run32_eq (run_from_eq row27970Orientation.signs 32 11 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a062 box27970_8_gram46_run64_eq (box27970_8_gram46_run96_eq)))

def box27970_8_gram46 : Tree 12 := .close 107 0x90a4a062a281827194a0219060a99253a05360b2a062a2b1a8919281a8718271ba9021909230a3b9b2a692a6a1b4a253a062a7919781ba513210a1b4ba902190ba4060b992a696839183b0839083a863a253a053a06252b6a39592b480b4a19498b365b391b352738463a25360b264b150b17541b3415341403194b063b960b973b843b852b6a39571b4b27465b361b3ba939683b08390835273b7817541b341534142b063b997b873b843b871b480b498b39683b781b741b341b041403163b943b875b463b471b498b384b143b1b781b451b341b031
private theorem box27970_8_gram46_checked : box27970_8_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram46_run (by decide +kernel)

private def box27970_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram45_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_8_gram47_run0 : Option (Grid 12) := box27970_8_gram47_run0Rows.map Grid.ofRows
private theorem box27970_8_gram47_run0_eq : (box27970_8_gram45_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_8_gram47_run0 := by decide +kernel

private theorem box27970_8_gram47_run : box27970_8_gram45_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_8_gram47_run0 :=
  box27970_8_gram47_run0_eq

def box27970_8_gram47 : Tree 12 := .close 1 0xb031
private theorem box27970_8_gram47_checked : box27970_8_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram47_run (by decide +kernel)

def box27970_8_gram45 : Tree 12 := .split 17 0x43b8b451b34143b8b154b451b341b154b451b154b451b154b451b154b451b154b451 1 11 (102336627742521) box27970_8_gram46 box27970_8_gram47
theorem box27970_8_gram45_checked : box27970_8_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram45_run box27970_8_gram45_left_eq box27970_8_gram45_right_eq box27970_8_gram46_checked box27970_8_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
