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
private theorem box27970_10_gram73_run : box27970_10_gram72_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram72_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram72_left

private def box27970_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram72_left 0 0 1 11 (91244018958479) false).map Grid.toRows)
private def box27970_10_gram73_left : Option (Grid 12) := box27970_10_gram73_leftRows.map Grid.ofRows
private theorem box27970_10_gram73_left_eq : splitChild? row27970Orientation.signs box27970_10_gram72_left 0 0 1 11 (91244018958479) false = box27970_10_gram73_left := by decide +kernel

private def box27970_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram72_left 0 0 1 11 (91244018958479) true).map Grid.toRows)
private def box27970_10_gram73_right : Option (Grid 12) := box27970_10_gram73_rightRows.map Grid.ofRows
private theorem box27970_10_gram73_right_eq : splitChild? row27970Orientation.signs box27970_10_gram72_left 0 0 1 11 (91244018958479) true = box27970_10_gram73_right := by decide +kernel

private def box27970_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram73_left.bind (run row27970Orientation.signs 3 0x43b8b781b451))).map Grid.toRows)
private def box27970_10_gram74_run0 : Option (Grid 12) := box27970_10_gram74_run0Rows.map Grid.ofRows
private theorem box27970_10_gram74_run0_eq : (box27970_10_gram73_left.bind (run row27970Orientation.signs 3 0x43b8b781b451)) = box27970_10_gram74_run0 := by decide +kernel

private theorem box27970_10_gram74_run : box27970_10_gram73_left.bind (run row27970Orientation.signs 3 0x43b8b781b451) = box27970_10_gram74_run0 :=
  box27970_10_gram74_run0_eq

private def box27970_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram74_run0 0 0 3 11 (-104663326036355) false).map Grid.toRows)
private def box27970_10_gram74_left : Option (Grid 12) := box27970_10_gram74_leftRows.map Grid.ofRows
private theorem box27970_10_gram74_left_eq : splitChild? row27970Orientation.signs box27970_10_gram74_run0 0 0 3 11 (-104663326036355) false = box27970_10_gram74_left := by decide +kernel

private def box27970_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram74_run0 0 0 3 11 (-104663326036355) true).map Grid.toRows)
private def box27970_10_gram74_right : Option (Grid 12) := box27970_10_gram74_rightRows.map Grid.ofRows
private theorem box27970_10_gram74_right_eq : splitChild? row27970Orientation.signs box27970_10_gram74_run0 0 0 3 11 (-104663326036355) true = box27970_10_gram74_right := by decide +kernel

private def box27970_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram74_left.bind (run row27970Orientation.signs 5 0xb274b083809198b391b3))).map Grid.toRows)
private def box27970_10_gram75_run0 : Option (Grid 12) := box27970_10_gram75_run0Rows.map Grid.ofRows
private theorem box27970_10_gram75_run0_eq : (box27970_10_gram74_left.bind (run row27970Orientation.signs 5 0xb274b083809198b391b3)) = box27970_10_gram75_run0 := by decide +kernel

private theorem box27970_10_gram75_run : box27970_10_gram74_left.bind (run row27970Orientation.signs 5 0xb274b083809198b391b3) = box27970_10_gram75_run0 :=
  box27970_10_gram75_run0_eq

private def box27970_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram75_run0 0 0 1 11 (80104302276107) false).map Grid.toRows)
private def box27970_10_gram75_left : Option (Grid 12) := box27970_10_gram75_leftRows.map Grid.ofRows
private theorem box27970_10_gram75_left_eq : splitChild? row27970Orientation.signs box27970_10_gram75_run0 0 0 1 11 (80104302276107) false = box27970_10_gram75_left := by decide +kernel

private def box27970_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram75_run0 0 0 1 11 (80104302276107) true).map Grid.toRows)
private def box27970_10_gram75_right : Option (Grid 12) := box27970_10_gram75_rightRows.map Grid.ofRows
private theorem box27970_10_gram75_right_eq : splitChild? row27970Orientation.signs box27970_10_gram75_run0 0 0 1 11 (80104302276107) true = box27970_10_gram75_right := by decide +kernel

private def box27970_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram75_left.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53a253a05321b0321060b9a395b274527495b39683908353b152b1b781534142b021b063b996b475b463b471b480b4b27481b384b143b142b150b140b1b451b031))).map Grid.toRows)
private def box27970_10_gram76_run0 : Option (Grid 12) := box27970_10_gram76_run0Rows.map Grid.ofRows
private theorem box27970_10_gram76_run0_eq : (box27970_10_gram75_left.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53a253a05321b0321060b9a395b274527495b39683908353b152b1b781534142b021b063b996b475b463b471b480b4b27481b384b143b142b150b140b1b451b031)) = box27970_10_gram76_run0 := by decide +kernel

private def box27970_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram76_run0.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53))).map Grid.toRows)
private def box27970_10_gram76_run32 : Option (Grid 12) := box27970_10_gram76_run32Rows.map Grid.ofRows
private theorem box27970_10_gram76_run32_eq : (box27970_10_gram76_run0.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53)) = box27970_10_gram76_run32 := by decide +kernel

private def box27970_10_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram76_run32.bind (run row27970Orientation.signs 7 0x32b8b2a632a5a295527482b152b1))).map Grid.toRows)
private def box27970_10_gram76_run64 : Option (Grid 12) := box27970_10_gram76_run64Rows.map Grid.ofRows
private theorem box27970_10_gram76_run64_eq : (box27970_10_gram76_run32.bind (run row27970Orientation.signs 7 0x32b8b2a632a5a295527482b152b1)) = box27970_10_gram76_run64 := by decide +kernel

private theorem box27970_10_gram76_run : box27970_10_gram75_left.bind (run row27970Orientation.signs 71 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53a253a05321b0321060b9a395b274527495b39683908353b152b1b781534142b021b063b996b475b463b471b480b4b27481b384b143b142b150b140b1b451b031) = box27970_10_gram76_run64 :=
  run_from_eq row27970Orientation.signs 32 39 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53a253a05321b0321060b9a395b274527495b39683908353b152b1b781534142b021b063b996b475b463b471b480b4b27481b384b143b142b150b140b1b451b031 box27970_10_gram76_run0_eq (run_from_eq row27970Orientation.signs 32 7 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53 box27970_10_gram76_run32_eq (box27970_10_gram76_run64_eq))

def box27970_10_gram76 : Tree 12 := .close 71 0x32b8b2a632a5a295527482b152b142b19281827142b021b0ba90ba40a3b9b2a692a5a253a06252b121b05290ba403210b2a692a65274a2539253a06252b1928152b042b021b092303210b2a6ba53a253a05321b0321060b9a395b274527495b39683908353b152b1b781534142b021b063b996b475b463b471b480b4b27481b384b143b142b150b140b1b451b031
private theorem box27970_10_gram76_checked : box27970_10_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram76_run (by decide +kernel)

private def box27970_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram75_right.bind (run row27970Orientation.signs 32 0x92b75273a25397b873b8b2745273b781754171b4b78152b665b342b063b9a39571b480b4a19495b3968350b1b781b741534163b994b873b843b896b475b465b463b481b471b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram77_run0 : Option (Grid 12) := box27970_10_gram77_run0Rows.map Grid.ofRows
private theorem box27970_10_gram77_run0_eq : (box27970_10_gram75_right.bind (run row27970Orientation.signs 32 0x92b75273a25397b873b8b2745273b781754171b4b78152b665b342b063b9a39571b480b4a19495b3968350b1b781b741534163b994b873b843b896b475b465b463b481b471b484b143b1b781b451b031)) = box27970_10_gram77_run0 := by decide +kernel

private def box27970_10_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram77_run0.bind (run row27970Orientation.signs 8 0x92b75273a25397b873b8b2745273b781))).map Grid.toRows)
private def box27970_10_gram77_run32 : Option (Grid 12) := box27970_10_gram77_run32Rows.map Grid.ofRows
private theorem box27970_10_gram77_run32_eq : (box27970_10_gram77_run0.bind (run row27970Orientation.signs 8 0x92b75273a25397b873b8b2745273b781)) = box27970_10_gram77_run32 := by decide +kernel

private theorem box27970_10_gram77_run : box27970_10_gram75_right.bind (run row27970Orientation.signs 40 0x92b75273a25397b873b8b2745273b781754171b4b78152b665b342b063b9a39571b480b4a19495b3968350b1b781b741534163b994b873b843b896b475b465b463b481b471b484b143b1b781b451b031) = box27970_10_gram77_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x92b75273a25397b873b8b2745273b781754171b4b78152b665b342b063b9a39571b480b4a19495b3968350b1b781b741534163b994b873b843b896b475b465b463b481b471b484b143b1b781b451b031 box27970_10_gram77_run0_eq (box27970_10_gram77_run32_eq)

private def box27970_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram77_run32 0 0 3 11 (-110396012262934) false).map Grid.toRows)
private def box27970_10_gram77_left : Option (Grid 12) := box27970_10_gram77_leftRows.map Grid.ofRows
private theorem box27970_10_gram77_left_eq : splitChild? row27970Orientation.signs box27970_10_gram77_run32 0 0 3 11 (-110396012262934) false = box27970_10_gram77_left := by decide +kernel

private def box27970_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram77_run32 0 0 3 11 (-110396012262934) true).map Grid.toRows)
private def box27970_10_gram77_right : Option (Grid 12) := box27970_10_gram77_rightRows.map Grid.ofRows
private theorem box27970_10_gram77_right_eq : splitChild? row27970Orientation.signs box27970_10_gram77_run32 0 0 3 11 (-110396012262934) true = box27970_10_gram77_right := by decide +kernel

private def box27970_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram77_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b094a02190a8b960b992a6a895a195a095a18496b395b385b3a893859391839083ba53a2539253b053a0625341403143b852b6a39563b498b395b365b391b380b3605360b243b150b1b031))).map Grid.toRows)
private def box27970_10_gram78_run0 : Option (Grid 12) := box27970_10_gram78_run0Rows.map Grid.ofRows
private theorem box27970_10_gram78_run0_eq : (box27970_10_gram77_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b094a02190a8b960b992a6a895a195a095a18496b395b385b3a893859391839083ba53a2539253b053a0625341403143b852b6a39563b498b395b365b391b380b3605360b243b150b1b031)) = box27970_10_gram78_run0 := by decide +kernel

private def box27970_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram78_run0.bind (run row27970Orientation.signs 10 0x90a4a062a281827194b094a02190a8b960b992a6))).map Grid.toRows)
private def box27970_10_gram78_run32 : Option (Grid 12) := box27970_10_gram78_run32Rows.map Grid.ofRows
private theorem box27970_10_gram78_run32_eq : (box27970_10_gram78_run0.bind (run row27970Orientation.signs 10 0x90a4a062a281827194b094a02190a8b960b992a6)) = box27970_10_gram78_run32 := by decide +kernel

private theorem box27970_10_gram78_run : box27970_10_gram77_left.bind (run row27970Orientation.signs 42 0x90a4a062a281827194b094a02190a8b960b992a6a895a195a095a18496b395b385b3a893859391839083ba53a2539253b053a0625341403143b852b6a39563b498b395b365b391b380b3605360b243b150b1b031) = box27970_10_gram78_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0x90a4a062a281827194b094a02190a8b960b992a6a895a195a095a18496b395b385b3a893859391839083ba53a2539253b053a0625341403143b852b6a39563b498b395b365b391b380b3605360b243b150b1b031 box27970_10_gram78_run0_eq (box27970_10_gram78_run32_eq)

def box27970_10_gram78 : Tree 12 := .close 42 0x90a4a062a281827194b094a02190a8b960b992a6a895a195a095a18496b395b385b3a893859391839083ba53a2539253b053a0625341403143b852b6a39563b498b395b365b391b380b3605360b243b150b1b031
private theorem box27970_10_gram78_checked : box27970_10_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram78_run (by decide +kernel)

private def box27970_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram77_right.bind (run row27970Orientation.signs 32 0x541050a940a99083a06294b0a2b094a0ba9060b9b2a6a09580b4ba53a25360b2a06250b140b1b03160b952b6b2a6a39595b365b396839083ba53a253b05360b25341803163b952b6b2a6a39598b395b365b381b380b3ba53b05343b1))).map Grid.toRows)
private def box27970_10_gram79_run0 : Option (Grid 12) := box27970_10_gram79_run0Rows.map Grid.ofRows
private theorem box27970_10_gram79_run0_eq : (box27970_10_gram77_right.bind (run row27970Orientation.signs 32 0x541050a940a99083a06294b0a2b094a0ba9060b9b2a6a09580b4ba53a25360b2a06250b140b1b03160b952b6b2a6a39595b365b396839083ba53a253b05360b25341803163b952b6b2a6a39598b395b365b381b380b3ba53b05343b1)) = box27970_10_gram79_run0 := by decide +kernel

private def box27970_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram79_run0.bind (run row27970Orientation.signs 14 0x541050a940a99083a06294b0a2b094a0ba9060b9b2a6a09580b4ba53))).map Grid.toRows)
private def box27970_10_gram79_run32 : Option (Grid 12) := box27970_10_gram79_run32Rows.map Grid.ofRows
private theorem box27970_10_gram79_run32_eq : (box27970_10_gram79_run0.bind (run row27970Orientation.signs 14 0x541050a940a99083a06294b0a2b094a0ba9060b9b2a6a09580b4ba53)) = box27970_10_gram79_run32 := by decide +kernel

private theorem box27970_10_gram79_run : box27970_10_gram77_right.bind (run row27970Orientation.signs 46 0x541050a940a99083a06294b0a2b094a0ba9060b9b2a6a09580b4ba53a25360b2a06250b140b1b03160b952b6b2a6a39595b365b396839083ba53a253b05360b25341803163b952b6b2a6a39598b395b365b381b380b3ba53b05343b1) = box27970_10_gram79_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x541050a940a99083a06294b0a2b094a0ba9060b9b2a6a09580b4ba53a25360b2a06250b140b1b03160b952b6b2a6a39595b365b396839083ba53a253b05360b25341803163b952b6b2a6a39598b395b365b381b380b3ba53b05343b1 box27970_10_gram79_run0_eq (box27970_10_gram79_run32_eq)

def box27970_10_gram79 : Tree 12 := .close 46 0x541050a940a99083a06294b0a2b094a0ba9060b9b2a6a09580b4ba53a25360b2a06250b140b1b03160b952b6b2a6a39595b365b396839083ba53a253b05360b25341803163b952b6b2a6a39598b395b365b381b380b3ba53b05343b1
private theorem box27970_10_gram79_checked : box27970_10_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram79_run (by decide +kernel)

def box27970_10_gram77 : Tree 12 := .split 40 0x92b75273a25397b873b8b2745273b781754171b4b78152b665b342b063b9a39571b480b4a19495b3968350b1b781b741534163b994b873b843b896b475b465b463b481b471b484b143b1b781b451b031 3 11 (-110396012262934) box27970_10_gram78 box27970_10_gram79
private theorem box27970_10_gram77_checked : box27970_10_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram75_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram77_run box27970_10_gram77_left_eq box27970_10_gram77_right_eq box27970_10_gram78_checked box27970_10_gram79_checked

def box27970_10_gram75 : Tree 12 := .split 5 0xb274b083809198b391b3 1 11 (80104302276107) box27970_10_gram76 box27970_10_gram77
private theorem box27970_10_gram75_checked : box27970_10_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram74_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram75_run box27970_10_gram75_left_eq box27970_10_gram75_right_eq box27970_10_gram76_checked box27970_10_gram77_checked

private def box27970_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram74_right.bind (run row27970Orientation.signs 3 0x98b3b04343b1))).map Grid.toRows)
private def box27970_10_gram80_run0 : Option (Grid 12) := box27970_10_gram80_run0Rows.map Grid.ofRows
private theorem box27970_10_gram80_run0_eq : (box27970_10_gram74_right.bind (run row27970Orientation.signs 3 0x98b3b04343b1)) = box27970_10_gram80_run0 := by decide +kernel

private theorem box27970_10_gram80_run : box27970_10_gram74_right.bind (run row27970Orientation.signs 3 0x98b3b04343b1) = box27970_10_gram80_run0 :=
  box27970_10_gram80_run0_eq

private def box27970_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram80_run0 0 0 1 11 (80104302276107) false).map Grid.toRows)
private def box27970_10_gram80_left : Option (Grid 12) := box27970_10_gram80_leftRows.map Grid.ofRows
private theorem box27970_10_gram80_left_eq : splitChild? row27970Orientation.signs box27970_10_gram80_run0 0 0 1 11 (80104302276107) false = box27970_10_gram80_left := by decide +kernel

private def box27970_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram80_run0 0 0 1 11 (80104302276107) true).map Grid.toRows)
private def box27970_10_gram80_right : Option (Grid 12) := box27970_10_gram80_rightRows.map Grid.ofRows
private theorem box27970_10_gram80_right_eq : splitChild? row27970Orientation.signs box27970_10_gram80_run0 0 0 1 11 (80104302276107) true = box27970_10_gram80_right := by decide +kernel

private def box27970_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram80_left.bind (run row27970Orientation.signs 26 0xb0a4a0b2ba62b281a281827121b0a8b9b2a6ba53a253a053ba43a14352b0a395b27495b381b353b143b152b150b140b1b451b031))).map Grid.toRows)
private def box27970_10_gram81_run0 : Option (Grid 12) := box27970_10_gram81_run0Rows.map Grid.ofRows
private theorem box27970_10_gram81_run0_eq : (box27970_10_gram80_left.bind (run row27970Orientation.signs 26 0xb0a4a0b2ba62b281a281827121b0a8b9b2a6ba53a253a053ba43a14352b0a395b27495b381b353b143b152b150b140b1b451b031)) = box27970_10_gram81_run0 := by decide +kernel

private theorem box27970_10_gram81_run : box27970_10_gram80_left.bind (run row27970Orientation.signs 26 0xb0a4a0b2ba62b281a281827121b0a8b9b2a6ba53a253a053ba43a14352b0a395b27495b381b353b143b152b150b140b1b451b031) = box27970_10_gram81_run0 :=
  box27970_10_gram81_run0_eq

def box27970_10_gram81 : Tree 12 := .close 26 0xb0a4a0b2ba62b281a281827121b0a8b9b2a6ba53a253a053ba43a14352b0a395b27495b381b353b143b152b150b140b1b451b031
private theorem box27970_10_gram81_checked : box27970_10_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram81_run (by decide +kernel)

private def box27970_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram80_right.bind (run row27970Orientation.signs 32 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b152b021b0321063b9b2a6a39595b3ba53a253905352b1534152b021b091b8a39596b475b465b463b4b27495b394b391b381b353b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram82_run0 : Option (Grid 12) := box27970_10_gram82_run0Rows.map Grid.ofRows
private theorem box27970_10_gram82_run0_eq : (box27970_10_gram80_right.bind (run row27970Orientation.signs 32 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b152b021b0321063b9b2a6a39595b3ba53a253905352b1534152b021b091b8a39596b475b465b463b4b27495b394b391b381b353b143b150b140b1b781b451b031)) = box27970_10_gram82_run0 := by decide +kernel

private def box27970_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram82_run0.bind (run row27970Orientation.signs 32 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b1))).map Grid.toRows)
private def box27970_10_gram82_run32 : Option (Grid 12) := box27970_10_gram82_run32Rows.map Grid.ofRows
private theorem box27970_10_gram82_run32_eq : (box27970_10_gram82_run0.bind (run row27970Orientation.signs 32 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b1)) = box27970_10_gram82_run32 := by decide +kernel

private def box27970_10_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram82_run32.bind (run row27970Orientation.signs 2 0x42a9a2b6))).map Grid.toRows)
private def box27970_10_gram82_run64 : Option (Grid 12) := box27970_10_gram82_run64Rows.map Grid.ofRows
private theorem box27970_10_gram82_run64_eq : (box27970_10_gram82_run32.bind (run row27970Orientation.signs 2 0x42a9a2b6)) = box27970_10_gram82_run64 := by decide +kernel

private theorem box27970_10_gram82_run : box27970_10_gram80_right.bind (run row27970Orientation.signs 66 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b152b021b0321063b9b2a6a39595b3ba53a253905352b1534152b021b091b8a39596b475b465b463b4b27495b394b391b381b353b143b150b140b1b781b451b031) = box27970_10_gram82_run64 :=
  run_from_eq row27970Orientation.signs 32 34 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b152b021b0321063b9b2a6a39595b3ba53a253905352b1534152b021b091b8a39596b475b465b463b4b27495b394b391b381b353b143b150b140b1b781b451b031 box27970_10_gram82_run0_eq (run_from_eq row27970Orientation.signs 32 2 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b1 box27970_10_gram82_run32_eq (box27970_10_gram82_run64_eq))

def box27970_10_gram82 : Tree 12 := .close 66 0x42a9a2b692a5a295527452b142b1b2819281827194a0ba402130321032b9b2a692a55274a253a06252b142b19281827142b021b03210b2a692a6ba53a253a053605352b152b021b0321063b9b2a6a39595b3ba53a253905352b1534152b021b091b8a39596b475b465b463b4b27495b394b391b381b353b143b150b140b1b781b451b031
private theorem box27970_10_gram82_checked : box27970_10_gram82.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram82_run (by decide +kernel)

def box27970_10_gram80 : Tree 12 := .split 3 0x98b3b04343b1 1 11 (80104302276107) box27970_10_gram81 box27970_10_gram82
private theorem box27970_10_gram80_checked : box27970_10_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram80_run box27970_10_gram80_left_eq box27970_10_gram80_right_eq box27970_10_gram81_checked box27970_10_gram82_checked

def box27970_10_gram74 : Tree 12 := .split 3 0x43b8b781b451 3 11 (-104663326036355) box27970_10_gram75 box27970_10_gram80
private theorem box27970_10_gram74_checked : box27970_10_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram74_run box27970_10_gram74_left_eq box27970_10_gram74_right_eq box27970_10_gram75_checked box27970_10_gram80_checked

private def box27970_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram73_right.bind (run row27970Orientation.signs 4 0x75b471b4b781b451))).map Grid.toRows)
private def box27970_10_gram83_run0 : Option (Grid 12) := box27970_10_gram83_run0Rows.map Grid.ofRows
private theorem box27970_10_gram83_run0_eq : (box27970_10_gram73_right.bind (run row27970Orientation.signs 4 0x75b471b4b781b451)) = box27970_10_gram83_run0 := by decide +kernel

private theorem box27970_10_gram83_run : box27970_10_gram73_right.bind (run row27970Orientation.signs 4 0x75b471b4b781b451) = box27970_10_gram83_run0 :=
  box27970_10_gram83_run0_eq

private def box27970_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram83_run0 0 0 3 11 (-104663326036355) false).map Grid.toRows)
private def box27970_10_gram83_left : Option (Grid 12) := box27970_10_gram83_leftRows.map Grid.ofRows
private theorem box27970_10_gram83_left_eq : splitChild? row27970Orientation.signs box27970_10_gram83_run0 0 0 3 11 (-104663326036355) false = box27970_10_gram83_left := by decide +kernel

private def box27970_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram83_run0 0 0 3 11 (-104663326036355) true).map Grid.toRows)
private def box27970_10_gram83_right : Option (Grid 12) := box27970_10_gram83_rightRows.map Grid.ofRows
private theorem box27970_10_gram83_right_eq : splitChild? row27970Orientation.signs box27970_10_gram83_run0 0 0 3 11 (-104663326036355) true = box27970_10_gram83_right := by decide +kernel

private def box27970_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram83_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a295527332b1928182715290219097b892a6b15496b3ba53a2539253327063b973b892b7a395705495b3968391839083527350b18091b78175415341b0415041b031403163b997b873b843b863b481b471b498b352b391b384b143b1b781b741))).map Grid.toRows)
private def box27970_10_gram84_run0 : Option (Grid 12) := box27970_10_gram84_run0Rows.map Grid.ofRows
private theorem box27970_10_gram84_run0_eq : (box27970_10_gram83_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a295527332b1928182715290219097b892a6b15496b3ba53a2539253327063b973b892b7a395705495b3968391839083527350b18091b78175415341b0415041b031403163b997b873b843b863b481b471b498b352b391b384b143b1b781b741)) = box27970_10_gram84_run0 := by decide +kernel

private def box27970_10_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram84_run0.bind (run row27970Orientation.signs 21 0x321032b92197b2a692a5a295527332b1928182715290219097b892a6b15496b3ba53a2539253327063b9))).map Grid.toRows)
private def box27970_10_gram84_run32 : Option (Grid 12) := box27970_10_gram84_run32Rows.map Grid.ofRows
private theorem box27970_10_gram84_run32_eq : (box27970_10_gram84_run0.bind (run row27970Orientation.signs 21 0x321032b92197b2a692a5a295527332b1928182715290219097b892a6b15496b3ba53a2539253327063b9)) = box27970_10_gram84_run32 := by decide +kernel

private theorem box27970_10_gram84_run : box27970_10_gram83_left.bind (run row27970Orientation.signs 53 0x321032b92197b2a692a5a295527332b1928182715290219097b892a6b15496b3ba53a2539253327063b973b892b7a395705495b3968391839083527350b18091b78175415341b0415041b031403163b997b873b843b863b481b471b498b352b391b384b143b1b781b741) = box27970_10_gram84_run32 :=
  run_from_eq row27970Orientation.signs 32 21 0x321032b92197b2a692a5a295527332b1928182715290219097b892a6b15496b3ba53a2539253327063b973b892b7a395705495b3968391839083527350b18091b78175415341b0415041b031403163b997b873b843b863b481b471b498b352b391b384b143b1b781b741 box27970_10_gram84_run0_eq (box27970_10_gram84_run32_eq)

def box27970_10_gram84 : Tree 12 := .close 53 0x321032b92197b2a692a5a295527332b1928182715290219097b892a6b15496b3ba53a2539253327063b973b892b7a395705495b3968391839083527350b18091b78175415341b0415041b031403163b997b873b843b863b481b471b498b352b391b384b143b1b781b741
private theorem box27970_10_gram84_checked : box27970_10_gram84.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram83_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram84_run (by decide +kernel)

private def box27970_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram83_right.bind (run row27970Orientation.signs 7 0xa893a193b78171b498b391b3b781))).map Grid.toRows)
private def box27970_10_gram85_run0 : Option (Grid 12) := box27970_10_gram85_run0Rows.map Grid.ofRows
private theorem box27970_10_gram85_run0_eq : (box27970_10_gram83_right.bind (run row27970Orientation.signs 7 0xa893a193b78171b498b391b3b781)) = box27970_10_gram85_run0 := by decide +kernel

private theorem box27970_10_gram85_run : box27970_10_gram83_right.bind (run row27970Orientation.signs 7 0xa893a193b78171b498b391b3b781) = box27970_10_gram85_run0 :=
  box27970_10_gram85_run0_eq

private def box27970_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram85_run0 0 0 1 11 (102282453845284) false).map Grid.toRows)
private def box27970_10_gram85_left : Option (Grid 12) := box27970_10_gram85_leftRows.map Grid.ofRows
private theorem box27970_10_gram85_left_eq : splitChild? row27970Orientation.signs box27970_10_gram85_run0 0 0 1 11 (102282453845284) false = box27970_10_gram85_left := by decide +kernel

private def box27970_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram85_run0 0 0 1 11 (102282453845284) true).map Grid.toRows)
private def box27970_10_gram85_right : Option (Grid 12) := box27970_10_gram85_rightRows.map Grid.ofRows
private theorem box27970_10_gram85_right_eq : splitChild? row27970Orientation.signs box27970_10_gram85_run0 0 0 1 11 (102282453845284) true = box27970_10_gram85_right := by decide +kernel

private def box27970_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram85_left.bind (run row27970Orientation.signs 32 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287a895a39596b465b471b480b470b4705495b385b39183b05350b1b7818271b74175415341b041403197b894b843b885b463b481b471b484b143b1b451b741b031))).map Grid.toRows)
private def box27970_10_gram86_run0 : Option (Grid 12) := box27970_10_gram86_run0Rows.map Grid.ofRows
private theorem box27970_10_gram86_run0_eq : (box27970_10_gram85_left.bind (run row27970Orientation.signs 32 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287a895a39596b465b471b480b470b4705495b385b39183b05350b1b7818271b74175415341b041403197b894b843b885b463b481b471b484b143b1b451b741b031)) = box27970_10_gram86_run0 := by decide +kernel

private def box27970_10_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram86_run0.bind (run row27970Orientation.signs 32 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287))).map Grid.toRows)
private def box27970_10_gram86_run32 : Option (Grid 12) := box27970_10_gram86_run32Rows.map Grid.ofRows
private theorem box27970_10_gram86_run32_eq : (box27970_10_gram86_run0.bind (run row27970Orientation.signs 32 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287)) = box27970_10_gram86_run32 := by decide +kernel

private def box27970_10_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram86_run32.bind (run row27970Orientation.signs 32 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba74))).map Grid.toRows)
private def box27970_10_gram86_run64 : Option (Grid 12) := box27970_10_gram86_run64Rows.map Grid.ofRows
private theorem box27970_10_gram86_run64_eq : (box27970_10_gram86_run32.bind (run row27970Orientation.signs 32 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba74)) = box27970_10_gram86_run64 := by decide +kernel

private def box27970_10_gram86_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram86_run64.bind (run row27970Orientation.signs 2 0x60b260a2))).map Grid.toRows)
private def box27970_10_gram86_run96 : Option (Grid 12) := box27970_10_gram86_run96Rows.map Grid.ofRows
private theorem box27970_10_gram86_run96_eq : (box27970_10_gram86_run64.bind (run row27970Orientation.signs 2 0x60b260a2)) = box27970_10_gram86_run96 := by decide +kernel

private theorem box27970_10_gram86_run : box27970_10_gram85_left.bind (run row27970Orientation.signs 98 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287a895a39596b465b471b480b470b4705495b385b39183b05350b1b7818271b74175415341b041403197b894b843b885b463b481b471b484b143b1b451b741b031) = box27970_10_gram86_run96 :=
  run_from_eq row27970Orientation.signs 32 66 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287a895a39596b465b471b480b470b4705495b385b39183b05350b1b7818271b74175415341b041403197b894b843b885b463b481b471b484b143b1b451b741b031 box27970_10_gram86_run0_eq (run_from_eq row27970Orientation.signs 32 34 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287 box27970_10_gram86_run32_eq (run_from_eq row27970Orientation.signs 32 2 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba74 box27970_10_gram86_run64_eq (box27970_10_gram86_run96_eq)))

def box27970_10_gram86 : Tree 12 := .close 98 0x60b260a2b092a092a062a281b27192718271a82121303210a8b932b92197b2a692a571b4a1845273a253a89192718271ba9052902130321097b873b892a632a5a184ba745273a253a06250b1a891a791b78152902190327073b892a671b470b4a1847054ba9390835273a2539253b053a053605350b1b781327063b997b873b892b75287a895a39596b465b471b480b470b4705495b385b39183b05350b1b7818271b74175415341b041403197b894b843b885b463b481b471b484b143b1b451b741b031
private theorem box27970_10_gram86_checked : box27970_10_gram86.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram85_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram86_run (by decide +kernel)

private def box27970_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram85_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_10_gram87_run0 : Option (Grid 12) := box27970_10_gram87_run0Rows.map Grid.ofRows
private theorem box27970_10_gram87_run0_eq : (box27970_10_gram85_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_10_gram87_run0 := by decide +kernel

private theorem box27970_10_gram87_run : box27970_10_gram85_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_10_gram87_run0 :=
  box27970_10_gram87_run0_eq

def box27970_10_gram87 : Tree 12 := .close 1 0x41b5
private theorem box27970_10_gram87_checked : box27970_10_gram87.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram87_run (by decide +kernel)

def box27970_10_gram85 : Tree 12 := .split 7 0xa893a193b78171b498b391b3b781 1 11 (102282453845284) box27970_10_gram86 box27970_10_gram87
private theorem box27970_10_gram85_checked : box27970_10_gram85.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram85_run box27970_10_gram85_left_eq box27970_10_gram85_right_eq box27970_10_gram86_checked box27970_10_gram87_checked

def box27970_10_gram83 : Tree 12 := .split 4 0x75b471b4b781b451 3 11 (-104663326036355) box27970_10_gram84 box27970_10_gram85
private theorem box27970_10_gram83_checked : box27970_10_gram83.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram83_run box27970_10_gram83_left_eq box27970_10_gram83_right_eq box27970_10_gram84_checked box27970_10_gram85_checked

def box27970_10_gram73 : Tree 12 := .split 0 0x0 1 11 (91244018958479) box27970_10_gram74 box27970_10_gram83
theorem box27970_10_gram73_checked : box27970_10_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram73_run box27970_10_gram73_left_eq box27970_10_gram73_right_eq box27970_10_gram74_checked box27970_10_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
