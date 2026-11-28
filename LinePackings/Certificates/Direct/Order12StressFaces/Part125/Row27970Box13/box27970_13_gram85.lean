module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_13_gram85_run : box27970_13_gram84_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram84_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram84_left

private def box27970_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram84_left 0 0 1 11 (92276533657368) false).map Grid.toRows)
private def box27970_13_gram85_left : Option (Grid 12) := box27970_13_gram85_leftRows.map Grid.ofRows
private theorem box27970_13_gram85_left_eq : splitChild? row27970Orientation.signs box27970_13_gram84_left 0 0 1 11 (92276533657368) false = box27970_13_gram85_left := by decide +kernel

private def box27970_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram84_left 0 0 1 11 (92276533657368) true).map Grid.toRows)
private def box27970_13_gram85_right : Option (Grid 12) := box27970_13_gram85_rightRows.map Grid.ofRows
private theorem box27970_13_gram85_right_eq : splitChild? row27970Orientation.signs box27970_13_gram84_left 0 0 1 11 (92276533657368) true = box27970_13_gram85_right := by decide +kernel

private def box27970_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram85_left.bind (run row27970Orientation.signs 5 0x43b8b274b781b451b031))).map Grid.toRows)
private def box27970_13_gram86_run0 : Option (Grid 12) := box27970_13_gram86_run0Rows.map Grid.ofRows
private theorem box27970_13_gram86_run0_eq : (box27970_13_gram85_left.bind (run row27970Orientation.signs 5 0x43b8b274b781b451b031)) = box27970_13_gram86_run0 := by decide +kernel

private theorem box27970_13_gram86_run : box27970_13_gram85_left.bind (run row27970Orientation.signs 5 0x43b8b274b781b451b031) = box27970_13_gram86_run0 :=
  box27970_13_gram86_run0_eq

private def box27970_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram86_run0 0 0 3 11 (-106991283110624) false).map Grid.toRows)
private def box27970_13_gram86_left : Option (Grid 12) := box27970_13_gram86_leftRows.map Grid.ofRows
private theorem box27970_13_gram86_left_eq : splitChild? row27970Orientation.signs box27970_13_gram86_run0 0 0 3 11 (-106991283110624) false = box27970_13_gram86_left := by decide +kernel

private def box27970_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram86_run0 0 0 3 11 (-106991283110624) true).map Grid.toRows)
private def box27970_13_gram86_right : Option (Grid 12) := box27970_13_gram86_rightRows.map Grid.ofRows
private theorem box27970_13_gram86_right_eq : splitChild? row27970Orientation.signs box27970_13_gram86_run0 0 0 3 11 (-106991283110624) true = box27970_13_gram86_right := by decide +kernel

private def box27970_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram86_left.bind (run row27970Orientation.signs 7 0xa893a093b083809163b998b391b3))).map Grid.toRows)
private def box27970_13_gram87_run0 : Option (Grid 12) := box27970_13_gram87_run0Rows.map Grid.ofRows
private theorem box27970_13_gram87_run0_eq : (box27970_13_gram86_left.bind (run row27970Orientation.signs 7 0xa893a093b083809163b998b391b3)) = box27970_13_gram87_run0 := by decide +kernel

private theorem box27970_13_gram87_run : box27970_13_gram86_left.bind (run row27970Orientation.signs 7 0xa893a093b083809163b998b391b3) = box27970_13_gram87_run0 :=
  box27970_13_gram87_run0_eq

private def box27970_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram87_run0 0 0 1 11 (81510826731528) false).map Grid.toRows)
private def box27970_13_gram87_left : Option (Grid 12) := box27970_13_gram87_leftRows.map Grid.ofRows
private theorem box27970_13_gram87_left_eq : splitChild? row27970Orientation.signs box27970_13_gram87_run0 0 0 1 11 (81510826731528) false = box27970_13_gram87_left := by decide +kernel

private def box27970_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram87_run0 0 0 1 11 (81510826731528) true).map Grid.toRows)
private def box27970_13_gram87_right : Option (Grid 12) := box27970_13_gram87_rightRows.map Grid.ofRows
private theorem box27970_13_gram87_right_eq : splitChild? row27970Orientation.signs box27970_13_gram87_run0 0 0 1 11 (81510826731528) true = box27970_13_gram87_right := by decide +kernel

private def box27970_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram87_left.bind (run row27970Orientation.signs 25 0x61b4b27464b1b78175b471b461b3b781827142b063b9a39571b480b495b39683b7815341403163b471b484b143b1b451b031))).map Grid.toRows)
private def box27970_13_gram88_run0 : Option (Grid 12) := box27970_13_gram88_run0Rows.map Grid.ofRows
private theorem box27970_13_gram88_run0_eq : (box27970_13_gram87_left.bind (run row27970Orientation.signs 25 0x61b4b27464b1b78175b471b461b3b781827142b063b9a39571b480b495b39683b7815341403163b471b484b143b1b451b031)) = box27970_13_gram88_run0 := by decide +kernel

private theorem box27970_13_gram88_run : box27970_13_gram87_left.bind (run row27970Orientation.signs 25 0x61b4b27464b1b78175b471b461b3b781827142b063b9a39571b480b495b39683b7815341403163b471b484b143b1b451b031) = box27970_13_gram88_run0 :=
  box27970_13_gram88_run0_eq

private def box27970_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram88_run0 0 0 3 11 (-112656211039788) false).map Grid.toRows)
private def box27970_13_gram88_left : Option (Grid 12) := box27970_13_gram88_leftRows.map Grid.ofRows
private theorem box27970_13_gram88_left_eq : splitChild? row27970Orientation.signs box27970_13_gram88_run0 0 0 3 11 (-112656211039788) false = box27970_13_gram88_left := by decide +kernel

private def box27970_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram88_run0 0 0 3 11 (-112656211039788) true).map Grid.toRows)
private def box27970_13_gram88_right : Option (Grid 12) := box27970_13_gram88_rightRows.map Grid.ofRows
private theorem box27970_13_gram88_right_eq : splitChild? row27970Orientation.signs box27970_13_gram88_run0 0 0 3 11 (-112656211039788) true = box27970_13_gram88_right := by decide +kernel

private def box27970_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram88_left.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a253978194b063b9528752b6a395a09595b385b365b3859396839183b0839083b7815341403163b997b863b498b395b391b381b380b3a053a143b04360b243b150b1b031))).map Grid.toRows)
private def box27970_13_gram89_run0 : Option (Grid 12) := box27970_13_gram89_run0Rows.map Grid.ofRows
private theorem box27970_13_gram89_run0_eq : (box27970_13_gram88_left.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a253978194b063b9528752b6a395a09595b385b365b3859396839183b0839083b7815341403163b997b863b498b395b391b381b380b3a053a143b04360b243b150b1b031)) = box27970_13_gram89_run0 := by decide +kernel

private def box27970_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram89_run0.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a2539781))).map Grid.toRows)
private def box27970_13_gram89_run32 : Option (Grid 12) := box27970_13_gram89_run32Rows.map Grid.ofRows
private theorem box27970_13_gram89_run32_eq : (box27970_13_gram89_run0.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a2539781)) = box27970_13_gram89_run32 := by decide +kernel

private def box27970_13_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram89_run32.bind (run row27970Orientation.signs 16 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b29281))).map Grid.toRows)
private def box27970_13_gram89_run64 : Option (Grid 12) := box27970_13_gram89_run64Rows.map Grid.ofRows
private theorem box27970_13_gram89_run64_eq : (box27970_13_gram89_run32.bind (run row27970Orientation.signs 16 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b29281)) = box27970_13_gram89_run64 := by decide +kernel

private theorem box27970_13_gram89_run : box27970_13_gram88_left.bind (run row27970Orientation.signs 80 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a253978194b063b9528752b6a395a09595b385b365b3859396839183b0839083b7815341403163b997b863b498b395b391b381b380b3a053a143b04360b243b150b1b031) = box27970_13_gram89_run64 :=
  run_from_eq row27970Orientation.signs 32 48 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a253978194b063b9528752b6a395a09595b385b365b3859396839183b0839083b7815341403163b997b863b498b395b391b381b380b3a053a143b04360b243b150b1b031 box27970_13_gram89_run0_eq (run_from_eq row27970Orientation.signs 32 16 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a2539781 box27970_13_gram89_run32_eq (box27970_13_gram89_run64_eq))

def box27970_13_gram89 : Tree 12 := .close 80 0xb0a4b094a062a2b194a0ba9060a9a062a2818271219092a6a1b4a25360b292818271b261ba902190321092a661b4a1845274a2539253a06264b182b142b19281b261219060b992b7528752b692a6a89596b365b361b38593a863ba53a253978194b063b9528752b6a395a09595b385b365b3859396839183b0839083b7815341403163b997b863b498b395b391b381b380b3a053a143b04360b243b150b1b031
private theorem box27970_13_gram89_checked : box27970_13_gram89.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram89_run (by decide +kernel)

private def box27970_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram88_right.bind (run row27970Orientation.signs 32 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a184527491b3a893859396839083a25360b252b1b26152b042b021b063b991b8a895a39592b498b395b385b394b381b361b380b38593ba43a14353b143b150b140b1b031))).map Grid.toRows)
private def box27970_13_gram90_run0 : Option (Grid 12) := box27970_13_gram90_run0Rows.map Grid.ofRows
private theorem box27970_13_gram90_run0_eq : (box27970_13_gram88_right.bind (run row27970Orientation.signs 32 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a184527491b3a893859396839083a25360b252b1b26152b042b021b063b991b8a895a39592b498b395b385b394b381b361b380b38593ba43a14353b143b150b140b1b031)) = box27970_13_gram90_run0 := by decide +kernel

private def box27970_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram90_run0.bind (run row27970Orientation.signs 32 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a1845274))).map Grid.toRows)
private def box27970_13_gram90_run32 : Option (Grid 12) := box27970_13_gram90_run32Rows.map Grid.ofRows
private theorem box27970_13_gram90_run32_eq : (box27970_13_gram90_run0.bind (run row27970Orientation.signs 32 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a1845274)) = box27970_13_gram90_run32 := by decide +kernel

private def box27970_13_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram90_run32.bind (run row27970Orientation.signs 5 0x42a8a2b6a85252b1a891))).map Grid.toRows)
private def box27970_13_gram90_run64 : Option (Grid 12) := box27970_13_gram90_run64Rows.map Grid.ofRows
private theorem box27970_13_gram90_run64_eq : (box27970_13_gram90_run32.bind (run row27970Orientation.signs 5 0x42a8a2b6a85252b1a891)) = box27970_13_gram90_run64 := by decide +kernel

private theorem box27970_13_gram90_run : box27970_13_gram88_right.bind (run row27970Orientation.signs 69 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a184527491b3a893859396839083a25360b252b1b26152b042b021b063b991b8a895a39592b498b395b385b394b381b361b380b38593ba43a14353b143b150b140b1b031) = box27970_13_gram90_run64 :=
  run_from_eq row27970Orientation.signs 32 37 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a184527491b3a893859396839083a25360b252b1b26152b042b021b063b991b8a895a39592b498b395b385b394b381b361b380b38593ba43a14353b143b150b140b1b031 box27970_13_gram90_run0_eq (run_from_eq row27970Orientation.signs 32 5 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a1845274 box27970_13_gram90_run32_eq (box27970_13_gram90_run64_eq))

def box27970_13_gram90 : Tree 12 := .close 69 0x42a8a2b6a85252b1a891b281a281827142b021b0b29082905290ba40b2a692a5a18481939083a253a06252b1a8918091a2819281827121b05290321060b9b2a692a6a895a095a184527491b3a893859396839083a25360b252b1b26152b042b021b063b991b8a895a39592b498b395b385b394b381b361b380b38593ba43a14353b143b150b140b1b031
private theorem box27970_13_gram90_checked : box27970_13_gram90.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram90_run (by decide +kernel)

def box27970_13_gram88 : Tree 12 := .split 25 0x61b4b27464b1b78175b471b461b3b781827142b063b9a39571b480b495b39683b7815341403163b471b484b143b1b451b031 3 11 (-112656211039788) box27970_13_gram89 box27970_13_gram90
private theorem box27970_13_gram88_checked : box27970_13_gram88.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram88_run box27970_13_gram88_left_eq box27970_13_gram88_right_eq box27970_13_gram89_checked box27970_13_gram90_checked

private def box27970_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram87_right.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271754142b063b997b8a395a09575b471b495b3968391839083a053a14350b1b781b7415341b0415041403143b863b481b471b480b491b384b143b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram91_run0 : Option (Grid 12) := box27970_13_gram91_run0Rows.map Grid.ofRows
private theorem box27970_13_gram91_run0_eq : (box27970_13_gram87_right.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271754142b063b997b8a395a09575b471b495b3968391839083a053a14350b1b781b7415341b0415041403143b863b481b471b480b491b384b143b1b781b451b031)) = box27970_13_gram91_run0 := by decide +kernel

private def box27970_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram91_run0.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271))).map Grid.toRows)
private def box27970_13_gram91_run32 : Option (Grid 12) := box27970_13_gram91_run32Rows.map Grid.ofRows
private theorem box27970_13_gram91_run32_eq : (box27970_13_gram91_run0.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271)) = box27970_13_gram91_run32 := by decide +kernel

private def box27970_13_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram91_run32.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6))).map Grid.toRows)
private def box27970_13_gram91_run64 : Option (Grid 12) := box27970_13_gram91_run64Rows.map Grid.ofRows
private theorem box27970_13_gram91_run64_eq : (box27970_13_gram91_run32.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6)) = box27970_13_gram91_run64 := by decide +kernel

private def box27970_13_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram91_run64.bind (run row27970Orientation.signs 14 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9))).map Grid.toRows)
private def box27970_13_gram91_run96 : Option (Grid 12) := box27970_13_gram91_run96Rows.map Grid.ofRows
private theorem box27970_13_gram91_run96_eq : (box27970_13_gram91_run64.bind (run row27970Orientation.signs 14 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9)) = box27970_13_gram91_run96 := by decide +kernel

private theorem box27970_13_gram91_run : box27970_13_gram87_right.bind (run row27970Orientation.signs 110 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271754142b063b997b8a395a09575b471b495b3968391839083a053a14350b1b781b7415341b0415041403143b863b481b471b480b491b384b143b1b781b451b031) = box27970_13_gram91_run96 :=
  run_from_eq row27970Orientation.signs 32 78 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271754142b063b997b8a395a09575b471b495b3968391839083a053a14350b1b781b7415341b0415041403143b863b481b471b480b491b384b143b1b781b451b031 box27970_13_gram91_run0_eq (run_from_eq row27970Orientation.signs 32 46 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271 box27970_13_gram91_run32_eq (run_from_eq row27970Orientation.signs 32 14 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6 box27970_13_gram91_run64_eq (box27970_13_gram91_run96_eq)))

def box27970_13_gram91 : Tree 12 := .close 110 0xa062a2b1b2a1a031ba90a350ba40a1302130a3103210a3b932b960a9b2a692a5a295a1b4527460b2a062a2b142b192719721ba9052902190ba4060a997b8b2a692a5a1b4a25360b2a06292818271b261ba9052902190ba40321092a6a253605360b2a062b26152902190528792a665b461b4a184a2539253605360b264b1754192b7528752b6a89565b471b4b27496b365b364b361b38593b7818271754142b063b997b8a395a09575b471b495b3968391839083a053a14350b1b781b7415341b0415041403143b863b481b471b480b491b384b143b1b781b451b031
private theorem box27970_13_gram91_checked : box27970_13_gram91.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram91_run (by decide +kernel)

def box27970_13_gram87 : Tree 12 := .split 7 0xa893a093b083809163b998b391b3 1 11 (81510826731528) box27970_13_gram88 box27970_13_gram91
private theorem box27970_13_gram87_checked : box27970_13_gram87.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram87_run box27970_13_gram87_left_eq box27970_13_gram87_right_eq box27970_13_gram88_checked box27970_13_gram91_checked

private def box27970_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram86_right.bind (run row27970Orientation.signs 3 0x98b3b04343b1))).map Grid.toRows)
private def box27970_13_gram92_run0 : Option (Grid 12) := box27970_13_gram92_run0Rows.map Grid.ofRows
private theorem box27970_13_gram92_run0_eq : (box27970_13_gram86_right.bind (run row27970Orientation.signs 3 0x98b3b04343b1)) = box27970_13_gram92_run0 := by decide +kernel

private theorem box27970_13_gram92_run : box27970_13_gram86_right.bind (run row27970Orientation.signs 3 0x98b3b04343b1) = box27970_13_gram92_run0 :=
  box27970_13_gram92_run0_eq

private def box27970_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram92_run0 0 0 1 11 (81510826731528) false).map Grid.toRows)
private def box27970_13_gram92_left : Option (Grid 12) := box27970_13_gram92_leftRows.map Grid.ofRows
private theorem box27970_13_gram92_left_eq : splitChild? row27970Orientation.signs box27970_13_gram92_run0 0 0 1 11 (81510826731528) false = box27970_13_gram92_left := by decide +kernel

private def box27970_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram92_run0 0 0 1 11 (81510826731528) true).map Grid.toRows)
private def box27970_13_gram92_right : Option (Grid 12) := box27970_13_gram92_rightRows.map Grid.ofRows
private theorem box27970_13_gram92_right_eq : splitChild? row27970Orientation.signs box27970_13_gram92_run0 0 0 1 11 (81510826731528) true = box27970_13_gram92_right := by decide +kernel

private def box27970_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram92_left.bind (run row27970Orientation.signs 32 0xb0a4ba93a053a0b2ba62a062a35252b1b28182712130321032b952a9a2b6b2a692a55274a25352b142b1b2819281827121b03210b2a692a675b4ba938193a25352b152b021b03210a3b9b2a691b3a253ba4352b152b021b091b892b6a395b27495b381b353b143b142b150b140b1b451b031))).map Grid.toRows)
private def box27970_13_gram93_run0 : Option (Grid 12) := box27970_13_gram93_run0Rows.map Grid.ofRows
private theorem box27970_13_gram93_run0_eq : (box27970_13_gram92_left.bind (run row27970Orientation.signs 32 0xb0a4ba93a053a0b2ba62a062a35252b1b28182712130321032b952a9a2b6b2a692a55274a25352b142b1b2819281827121b03210b2a692a675b4ba938193a25352b152b021b03210a3b9b2a691b3a253ba4352b152b021b091b892b6a395b27495b381b353b143b142b150b140b1b451b031)) = box27970_13_gram93_run0 := by decide +kernel

private def box27970_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram93_run0.bind (run row27970Orientation.signs 25 0xb0a4ba93a053a0b2ba62a062a35252b1b28182712130321032b952a9a2b6b2a692a55274a25352b142b1b2819281827121b0))).map Grid.toRows)
private def box27970_13_gram93_run32 : Option (Grid 12) := box27970_13_gram93_run32Rows.map Grid.ofRows
private theorem box27970_13_gram93_run32_eq : (box27970_13_gram93_run0.bind (run row27970Orientation.signs 25 0xb0a4ba93a053a0b2ba62a062a35252b1b28182712130321032b952a9a2b6b2a692a55274a25352b142b1b2819281827121b0)) = box27970_13_gram93_run32 := by decide +kernel

private theorem box27970_13_gram93_run : box27970_13_gram92_left.bind (run row27970Orientation.signs 57 0xb0a4ba93a053a0b2ba62a062a35252b1b28182712130321032b952a9a2b6b2a692a55274a25352b142b1b2819281827121b03210b2a692a675b4ba938193a25352b152b021b03210a3b9b2a691b3a253ba4352b152b021b091b892b6a395b27495b381b353b143b142b150b140b1b451b031) = box27970_13_gram93_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0xb0a4ba93a053a0b2ba62a062a35252b1b28182712130321032b952a9a2b6b2a692a55274a25352b142b1b2819281827121b03210b2a692a675b4ba938193a25352b152b021b03210a3b9b2a691b3a253ba4352b152b021b091b892b6a395b27495b381b353b143b142b150b140b1b451b031 box27970_13_gram93_run0_eq (box27970_13_gram93_run32_eq)

def box27970_13_gram93 : Tree 12 := .close 57 0xb0a4ba93a053a0b2ba62a062a35252b1b28182712130321032b952a9a2b6b2a692a55274a25352b142b1b2819281827121b03210b2a692a675b4ba938193a25352b152b021b03210a3b9b2a691b3a253ba4352b152b021b091b892b6a395b27495b381b353b143b142b150b140b1b451b031
private theorem box27970_13_gram93_checked : box27970_13_gram93.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram93_run (by decide +kernel)

private def box27970_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram92_right.bind (run row27970Orientation.signs 32 0x527452b1754142b021b092b471b4b274a8939083b78142b0a39571b480b4a194b27495b340b1b781b7415341b03142b094b885b475b481b471b491b3b04384b143b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram94_run0 : Option (Grid 12) := box27970_13_gram94_run0Rows.map Grid.ofRows
private theorem box27970_13_gram94_run0_eq : (box27970_13_gram92_right.bind (run row27970Orientation.signs 32 0x527452b1754142b021b092b471b4b274a8939083b78142b0a39571b480b4a194b27495b340b1b781b7415341b03142b094b885b475b481b471b491b3b04384b143b1b781b451b031)) = box27970_13_gram94_run0 := by decide +kernel

private def box27970_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram94_run0.bind (run row27970Orientation.signs 4 0x527452b1754142b0))).map Grid.toRows)
private def box27970_13_gram94_run32 : Option (Grid 12) := box27970_13_gram94_run32Rows.map Grid.ofRows
private theorem box27970_13_gram94_run32_eq : (box27970_13_gram94_run0.bind (run row27970Orientation.signs 4 0x527452b1754142b0)) = box27970_13_gram94_run32 := by decide +kernel

private theorem box27970_13_gram94_run : box27970_13_gram92_right.bind (run row27970Orientation.signs 36 0x527452b1754142b021b092b471b4b274a8939083b78142b0a39571b480b4a194b27495b340b1b781b7415341b03142b094b885b475b481b471b491b3b04384b143b1b781b451b031) = box27970_13_gram94_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x527452b1754142b021b092b471b4b274a8939083b78142b0a39571b480b4a194b27495b340b1b781b7415341b03142b094b885b475b481b471b491b3b04384b143b1b781b451b031 box27970_13_gram94_run0_eq (box27970_13_gram94_run32_eq)

private def box27970_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram94_run32 0 0 3 11 (-101326355181460) false).map Grid.toRows)
private def box27970_13_gram94_left : Option (Grid 12) := box27970_13_gram94_leftRows.map Grid.ofRows
private theorem box27970_13_gram94_left_eq : splitChild? row27970Orientation.signs box27970_13_gram94_run32 0 0 3 11 (-101326355181460) false = box27970_13_gram94_left := by decide +kernel

private def box27970_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram94_run32 0 0 3 11 (-101326355181460) true).map Grid.toRows)
private def box27970_13_gram94_right : Option (Grid 12) := box27970_13_gram94_rightRows.map Grid.ofRows
private theorem box27970_13_gram94_right_eq : splitChild? row27970Orientation.signs box27970_13_gram94_run32 0 0 3 11 (-101326355181460) true = box27970_13_gram94_right := by decide +kernel

private def box27970_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram94_left.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a295527442b1927152902190ba409720b2a692a5ba93ba53a253a06252b19281827142b05290219060b992a6a395a09595b3968391839083a2539253a06252b1534121b063b960b997b8a39596b463b498b395b391b381b380b3a25360b243b170b150b1b0313210))).map Grid.toRows)
private def box27970_13_gram95_run0 : Option (Grid 12) := box27970_13_gram95_run0Rows.map Grid.ofRows
private theorem box27970_13_gram95_run0_eq : (box27970_13_gram94_left.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a295527442b1927152902190ba409720b2a692a5ba93ba53a253a06252b19281827142b05290219060b992a6a395a09595b3968391839083a2539253a06252b1534121b063b960b997b8a39596b463b498b395b391b381b380b3a25360b243b170b150b1b0313210)) = box27970_13_gram95_run0 := by decide +kernel

private def box27970_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram95_run0.bind (run row27970Orientation.signs 25 0x312032b92197b2a692a5a295527442b1927152902190ba409720b2a692a5ba93ba53a253a06252b19281827142b052902190))).map Grid.toRows)
private def box27970_13_gram95_run32 : Option (Grid 12) := box27970_13_gram95_run32Rows.map Grid.ofRows
private theorem box27970_13_gram95_run32_eq : (box27970_13_gram95_run0.bind (run row27970Orientation.signs 25 0x312032b92197b2a692a5a295527442b1927152902190ba409720b2a692a5ba93ba53a253a06252b19281827142b052902190)) = box27970_13_gram95_run32 := by decide +kernel

private theorem box27970_13_gram95_run : box27970_13_gram94_left.bind (run row27970Orientation.signs 57 0x312032b92197b2a692a5a295527442b1927152902190ba409720b2a692a5ba93ba53a253a06252b19281827142b05290219060b992a6a395a09595b3968391839083a2539253a06252b1534121b063b960b997b8a39596b463b498b395b391b381b380b3a25360b243b170b150b1b0313210) = box27970_13_gram95_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0x312032b92197b2a692a5a295527442b1927152902190ba409720b2a692a5ba93ba53a253a06252b19281827142b05290219060b992a6a395a09595b3968391839083a2539253a06252b1534121b063b960b997b8a39596b463b498b395b391b381b380b3a25360b243b170b150b1b0313210 box27970_13_gram95_run0_eq (box27970_13_gram95_run32_eq)

def box27970_13_gram95 : Tree 12 := .close 57 0x312032b92197b2a692a5a295527442b1927152902190ba409720b2a692a5ba93ba53a253a06252b19281827142b05290219060b992a6a395a09595b3968391839083a2539253a06252b1534121b063b960b997b8a39596b463b498b395b391b381b380b3a25360b243b170b150b1b0313210
private theorem box27970_13_gram95_checked : box27970_13_gram95.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram95_run (by decide +kernel)

private def box27970_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram94_right.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083ba53a253a053a06252b1b781a2818271534121b0a8b960b991b8b2a6a895a39596b480b4a18498b395b385b394b381b3a253ba4353b143b150b140b1b0313210))).map Grid.toRows)
private def box27970_13_gram96_run0 : Option (Grid 12) := box27970_13_gram96_run0Rows.map Grid.ofRows
private theorem box27970_13_gram96_run0_eq : (box27970_13_gram94_right.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083ba53a253a053a06252b1b781a2818271534121b0a8b960b991b8b2a6a895a39596b480b4a18498b395b385b394b381b3a253ba4353b143b150b140b1b0313210)) = box27970_13_gram96_run0 := by decide +kernel

private def box27970_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram96_run0.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083))).map Grid.toRows)
private def box27970_13_gram96_run32 : Option (Grid 12) := box27970_13_gram96_run32Rows.map Grid.ofRows
private theorem box27970_13_gram96_run32_eq : (box27970_13_gram96_run0.bind (run row27970Orientation.signs 32 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083)) = box27970_13_gram96_run32 := by decide +kernel

private def box27970_13_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram96_run32.bind (run row27970Orientation.signs 22 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297))).map Grid.toRows)
private def box27970_13_gram96_run64 : Option (Grid 12) := box27970_13_gram96_run64Rows.map Grid.ofRows
private theorem box27970_13_gram96_run64_eq : (box27970_13_gram96_run32.bind (run row27970Orientation.signs 22 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297)) = box27970_13_gram96_run64 := by decide +kernel

private theorem box27970_13_gram96_run : box27970_13_gram94_right.bind (run row27970Orientation.signs 86 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083ba53a253a053a06252b1b781a2818271534121b0a8b960b991b8b2a6a895a39596b480b4a18498b395b385b394b381b3a253ba4353b143b150b140b1b0313210) = box27970_13_gram96_run64 :=
  run_from_eq row27970Orientation.signs 32 54 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083ba53a253a053a06252b1b781a2818271534121b0a8b960b991b8b2a6a895a39596b480b4a18498b395b385b394b381b3a253ba4353b143b150b140b1b0313210 box27970_13_gram96_run0_eq (run_from_eq row27970Orientation.signs 32 22 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083 box27970_13_gram96_run32_eq (box27970_13_gram96_run64_eq))

def box27970_13_gram96 : Tree 12 := .close 86 0x32b8b2a632a5a395a295a574a74252b142b1a791a28192818271a82142b021b0ba90a190ba40a34082b95297b2a692a5a184a274527481939083a053a06252b1a891a7918091a2819281827142b021b0ba90ba40a8b960b997b8b2a692a6a895a395a18495b385b391b39083ba53a253a053a06252b1b781a2818271534121b0a8b960b991b8b2a6a895a39596b480b4a18498b395b385b394b381b3a253ba4353b143b150b140b1b0313210
private theorem box27970_13_gram96_checked : box27970_13_gram96.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram96_run (by decide +kernel)

def box27970_13_gram94 : Tree 12 := .split 36 0x527452b1754142b021b092b471b4b274a8939083b78142b0a39571b480b4a194b27495b340b1b781b7415341b03142b094b885b475b481b471b491b3b04384b143b1b781b451b031 3 11 (-101326355181460) box27970_13_gram95 box27970_13_gram96
private theorem box27970_13_gram94_checked : box27970_13_gram94.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram94_run box27970_13_gram94_left_eq box27970_13_gram94_right_eq box27970_13_gram95_checked box27970_13_gram96_checked

def box27970_13_gram92 : Tree 12 := .split 3 0x98b3b04343b1 1 11 (81510826731528) box27970_13_gram93 box27970_13_gram94
private theorem box27970_13_gram92_checked : box27970_13_gram92.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram92_run box27970_13_gram92_left_eq box27970_13_gram92_right_eq box27970_13_gram93_checked box27970_13_gram94_checked

def box27970_13_gram86 : Tree 12 := .split 5 0x43b8b274b781b451b031 3 11 (-106991283110624) box27970_13_gram87 box27970_13_gram92
private theorem box27970_13_gram86_checked : box27970_13_gram86.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram86_run box27970_13_gram86_left_eq box27970_13_gram86_right_eq box27970_13_gram87_checked box27970_13_gram92_checked

private def box27970_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram85_right.bind (run row27970Orientation.signs 17 0xb78171b4b274a093b781b7415341b041403143b885b475b471b484b143b1b781b451))).map Grid.toRows)
private def box27970_13_gram97_run0 : Option (Grid 12) := box27970_13_gram97_run0Rows.map Grid.ofRows
private theorem box27970_13_gram97_run0_eq : (box27970_13_gram85_right.bind (run row27970Orientation.signs 17 0xb78171b4b274a093b781b7415341b041403143b885b475b471b484b143b1b781b451)) = box27970_13_gram97_run0 := by decide +kernel

private theorem box27970_13_gram97_run : box27970_13_gram85_right.bind (run row27970Orientation.signs 17 0xb78171b4b274a093b781b7415341b041403143b885b475b471b484b143b1b781b451) = box27970_13_gram97_run0 :=
  box27970_13_gram97_run0_eq

private def box27970_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram97_run0 0 0 3 11 (-106575388255110) false).map Grid.toRows)
private def box27970_13_gram97_left : Option (Grid 12) := box27970_13_gram97_leftRows.map Grid.ofRows
private theorem box27970_13_gram97_left_eq : splitChild? row27970Orientation.signs box27970_13_gram97_run0 0 0 3 11 (-106575388255110) false = box27970_13_gram97_left := by decide +kernel

private def box27970_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram97_run0 0 0 3 11 (-106575388255110) true).map Grid.toRows)
private def box27970_13_gram97_right : Option (Grid 12) := box27970_13_gram97_rightRows.map Grid.ofRows
private theorem box27970_13_gram97_right_eq : splitChild? row27970Orientation.signs box27970_13_gram97_run0 0 0 3 11 (-106575388255110) true = box27970_13_gram97_right := by decide +kernel

private def box27970_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram97_left.bind (run row27970Orientation.signs 32 0xa062a29192712190925060b997b8528752b692a6a195a09596b395b385b365b391839083a253b3415341b04150418031403152b0327063b973b843b85287a39596b463b481b4a194705498b395b385b394b391b3804360b243b150b182717541b031))).map Grid.toRows)
private def box27970_13_gram98_run0 : Option (Grid 12) := box27970_13_gram98_run0Rows.map Grid.ofRows
private theorem box27970_13_gram98_run0_eq : (box27970_13_gram97_left.bind (run row27970Orientation.signs 32 0xa062a29192712190925060b997b8528752b692a6a195a09596b395b385b365b391839083a253b3415341b04150418031403152b0327063b973b843b85287a39596b463b481b4a194705498b395b385b394b391b3804360b243b150b182717541b031)) = box27970_13_gram98_run0 := by decide +kernel

private def box27970_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram98_run0.bind (run row27970Orientation.signs 17 0xa062a29192712190925060b997b8528752b692a6a195a09596b395b385b365b39183))).map Grid.toRows)
private def box27970_13_gram98_run32 : Option (Grid 12) := box27970_13_gram98_run32Rows.map Grid.ofRows
private theorem box27970_13_gram98_run32_eq : (box27970_13_gram98_run0.bind (run row27970Orientation.signs 17 0xa062a29192712190925060b997b8528752b692a6a195a09596b395b385b365b39183)) = box27970_13_gram98_run32 := by decide +kernel

private theorem box27970_13_gram98_run : box27970_13_gram97_left.bind (run row27970Orientation.signs 49 0xa062a29192712190925060b997b8528752b692a6a195a09596b395b385b365b391839083a253b3415341b04150418031403152b0327063b973b843b85287a39596b463b481b4a194705498b395b385b394b391b3804360b243b150b182717541b031) = box27970_13_gram98_run32 :=
  run_from_eq row27970Orientation.signs 32 17 0xa062a29192712190925060b997b8528752b692a6a195a09596b395b385b365b391839083a253b3415341b04150418031403152b0327063b973b843b85287a39596b463b481b4a194705498b395b385b394b391b3804360b243b150b182717541b031 box27970_13_gram98_run0_eq (box27970_13_gram98_run32_eq)

def box27970_13_gram98 : Tree 12 := .close 49 0xa062a29192712190925060b997b8528752b692a6a195a09596b395b385b365b391839083a253b3415341b04150418031403152b0327063b973b843b85287a39596b463b481b4a194705498b395b385b394b391b3804360b243b150b182717541b031
private theorem box27970_13_gram98_checked : box27970_13_gram98.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram98_run (by decide +kernel)

private def box27970_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram97_right.bind (run row27970Orientation.signs 11 0xa39595b385b35341b041403173b843b898b391b38271))).map Grid.toRows)
private def box27970_13_gram99_run0 : Option (Grid 12) := box27970_13_gram99_run0Rows.map Grid.ofRows
private theorem box27970_13_gram99_run0_eq : (box27970_13_gram97_right.bind (run row27970Orientation.signs 11 0xa39595b385b35341b041403173b843b898b391b38271)) = box27970_13_gram99_run0 := by decide +kernel

private theorem box27970_13_gram99_run : box27970_13_gram97_right.bind (run row27970Orientation.signs 11 0xa39595b385b35341b041403173b843b898b391b38271) = box27970_13_gram99_run0 :=
  box27970_13_gram99_run0_eq

private def box27970_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram99_run0 0 0 1 11 (103042240583208) false).map Grid.toRows)
private def box27970_13_gram99_left : Option (Grid 12) := box27970_13_gram99_leftRows.map Grid.ofRows
private theorem box27970_13_gram99_left_eq : splitChild? row27970Orientation.signs box27970_13_gram99_run0 0 0 1 11 (103042240583208) false = box27970_13_gram99_left := by decide +kernel

private def box27970_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram99_run0 0 0 1 11 (103042240583208) true).map Grid.toRows)
private def box27970_13_gram99_right : Option (Grid 12) := box27970_13_gram99_rightRows.map Grid.ofRows
private theorem box27970_13_gram99_right_eq : splitChild? row27970Orientation.signs box27970_13_gram99_run0 0 0 1 11 (103042240583208) true = box27970_13_gram99_right := by decide +kernel

private def box27970_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram99_left.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083ba53a25350b1b7818271b74175415341b0418031403142b0327097b894b843b842b7528781b471b480b470b47054b05360b275b184b143b150b1b451b741b031))).map Grid.toRows)
private def box27970_13_gram100_run0 : Option (Grid 12) := box27970_13_gram100_run0Rows.map Grid.ofRows
private theorem box27970_13_gram100_run0_eq : (box27970_13_gram99_left.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083ba53a25350b1b7818271b74175415341b0418031403142b0327097b894b843b842b7528781b471b480b470b47054b05360b275b184b143b150b1b451b741b031)) = box27970_13_gram100_run0 := by decide +kernel

private def box27970_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram100_run0.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083))).map Grid.toRows)
private def box27970_13_gram100_run32 : Option (Grid 12) := box27970_13_gram100_run32Rows.map Grid.ofRows
private theorem box27970_13_gram100_run32_eq : (box27970_13_gram100_run0.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083)) = box27970_13_gram100_run32 := by decide +kernel

private def box27970_13_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram100_run32.bind (run row27970Orientation.signs 3 0x312032b92197))).map Grid.toRows)
private def box27970_13_gram100_run64 : Option (Grid 12) := box27970_13_gram100_run64Rows.map Grid.ofRows
private theorem box27970_13_gram100_run64_eq : (box27970_13_gram100_run32.bind (run row27970Orientation.signs 3 0x312032b92197)) = box27970_13_gram100_run64 := by decide +kernel

private theorem box27970_13_gram100_run : box27970_13_gram99_left.bind (run row27970Orientation.signs 67 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083ba53a25350b1b7818271b74175415341b0418031403142b0327097b894b843b842b7528781b471b480b470b47054b05360b275b184b143b150b1b451b741b031) = box27970_13_gram100_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083ba53a25350b1b7818271b74175415341b0418031403142b0327097b894b843b842b7528781b471b480b470b47054b05360b275b184b143b150b1b451b741b031 box27970_13_gram100_run0_eq (run_from_eq row27970Orientation.signs 32 3 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083 box27970_13_gram100_run32_eq (box27970_13_gram100_run64_eq))

def box27970_13_gram100 : Tree 12 := .close 67 0x312032b92197b2a692a5a2539271ba90529021903250529792a5a253a053a0629271529021903270925060b997b873b892b7528792a6a39596b482b4705495b385b391839083ba53a25350b1b7818271b74175415341b0418031403142b0327097b894b843b842b7528781b471b480b470b47054b05360b275b184b143b150b1b451b741b031
private theorem box27970_13_gram100_checked : box27970_13_gram100.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram100_run (by decide +kernel)

private def box27970_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram99_right.bind (run row27970Orientation.signs 3 0x704343b1b451))).map Grid.toRows)
private def box27970_13_gram101_run0 : Option (Grid 12) := box27970_13_gram101_run0Rows.map Grid.ofRows
private theorem box27970_13_gram101_run0_eq : (box27970_13_gram99_right.bind (run row27970Orientation.signs 3 0x704343b1b451)) = box27970_13_gram101_run0 := by decide +kernel

private theorem box27970_13_gram101_run : box27970_13_gram99_right.bind (run row27970Orientation.signs 3 0x704343b1b451) = box27970_13_gram101_run0 :=
  box27970_13_gram101_run0_eq

def box27970_13_gram101 : Tree 12 := .close 3 0x704343b1b451
private theorem box27970_13_gram101_checked : box27970_13_gram101.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram101_run (by decide +kernel)

def box27970_13_gram99 : Tree 12 := .split 11 0xa39595b385b35341b041403173b843b898b391b38271 1 11 (103042240583208) box27970_13_gram100 box27970_13_gram101
private theorem box27970_13_gram99_checked : box27970_13_gram99.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram99_run box27970_13_gram99_left_eq box27970_13_gram99_right_eq box27970_13_gram100_checked box27970_13_gram101_checked

def box27970_13_gram97 : Tree 12 := .split 17 0xb78171b4b274a093b781b7415341b041403143b885b475b471b484b143b1b781b451 3 11 (-106575388255110) box27970_13_gram98 box27970_13_gram99
private theorem box27970_13_gram97_checked : box27970_13_gram97.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram97_run box27970_13_gram97_left_eq box27970_13_gram97_right_eq box27970_13_gram98_checked box27970_13_gram99_checked

def box27970_13_gram85 : Tree 12 := .split 0 0x0 1 11 (92276533657368) box27970_13_gram86 box27970_13_gram97
theorem box27970_13_gram85_checked : box27970_13_gram85.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram85_run box27970_13_gram85_left_eq box27970_13_gram85_right_eq box27970_13_gram86_checked box27970_13_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
