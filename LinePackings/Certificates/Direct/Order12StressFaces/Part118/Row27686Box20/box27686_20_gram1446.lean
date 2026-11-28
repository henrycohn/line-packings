module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1432_right.bind (run row27686Orientation.signs 3 0xa97443a7a371))).map Grid.toRows)
private def box27686_20_gram1446_run0 : Option (Grid 12) := box27686_20_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1446_run0_eq : (box27686_20_gram1432_right.bind (run row27686Orientation.signs 3 0xa97443a7a371)) = box27686_20_gram1446_run0 := by decide +kernel

private theorem box27686_20_gram1446_run : box27686_20_gram1432_right.bind (run row27686Orientation.signs 3 0xa97443a7a371) = box27686_20_gram1446_run0 :=
  box27686_20_gram1446_run0_eq

private def box27686_20_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1446_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1446_left : Option (Grid 12) := box27686_20_gram1446_leftRows.map Grid.ofRows
private theorem box27686_20_gram1446_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1446_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1446_left := by decide +kernel

private def box27686_20_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1446_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1446_right : Option (Grid 12) := box27686_20_gram1446_rightRows.map Grid.ofRows
private theorem box27686_20_gram1446_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1446_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1446_right := by decide +kernel

private def box27686_20_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1446_left.bind (run row27686Orientation.signs 29 0x61a5a2732173a6536352321052732173321021733210217332102173321021733210217332105371954140312173a07275a15471a37143717031))).map Grid.toRows)
private def box27686_20_gram1447_run0 : Option (Grid 12) := box27686_20_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1447_run0_eq : (box27686_20_gram1446_left.bind (run row27686Orientation.signs 29 0x61a5a2732173a6536352321052732173321021733210217332102173321021733210217332105371954140312173a07275a15471a37143717031)) = box27686_20_gram1447_run0 := by decide +kernel

private theorem box27686_20_gram1447_run : box27686_20_gram1446_left.bind (run row27686Orientation.signs 29 0x61a5a2732173a6536352321052732173321021733210217332102173321021733210217332105371954140312173a07275a15471a37143717031) = box27686_20_gram1447_run0 :=
  box27686_20_gram1447_run0_eq

private def box27686_20_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1447_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1447_left : Option (Grid 12) := box27686_20_gram1447_leftRows.map Grid.ofRows
private theorem box27686_20_gram1447_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1447_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1447_left := by decide +kernel

private def box27686_20_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1447_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1447_right : Option (Grid 12) := box27686_20_gram1447_rightRows.map Grid.ofRows
private theorem box27686_20_gram1447_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1447_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1447_right := by decide +kernel

private def box27686_20_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1447_left.bind (run row27686Orientation.signs 32 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a2738273817380739753954387a196715341973186217621a9409840321061758273817380739143547153714031762184a743a761a587a32173a073765387a175a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_20_gram1448_run0 : Option (Grid 12) := box27686_20_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1448_run0_eq : (box27686_20_gram1447_left.bind (run row27686Orientation.signs 32 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a2738273817380739753954387a196715341973186217621a9409840321061758273817380739143547153714031762184a743a761a587a32173a073765387a175a182a1a471a371a6213210)) = box27686_20_gram1448_run0 := by decide +kernel

private def box27686_20_gram1448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1448_run0.bind (run row27686Orientation.signs 32 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a27382738173807397539543))).map Grid.toRows)
private def box27686_20_gram1448_run32 : Option (Grid 12) := box27686_20_gram1448_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1448_run32_eq : (box27686_20_gram1448_run0.bind (run row27686Orientation.signs 32 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a27382738173807397539543)) = box27686_20_gram1448_run32 := by decide +kernel

private def box27686_20_gram1448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1448_run32.bind (run row27686Orientation.signs 6 0xa963a653a682a38263826372))).map Grid.toRows)
private def box27686_20_gram1448_run64 : Option (Grid 12) := box27686_20_gram1448_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1448_run64_eq : (box27686_20_gram1448_run32.bind (run row27686Orientation.signs 6 0xa963a653a682a38263826372)) = box27686_20_gram1448_run64 := by decide +kernel

private theorem box27686_20_gram1448_run : box27686_20_gram1447_left.bind (run row27686Orientation.signs 70 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a2738273817380739753954387a196715341973186217621a9409840321061758273817380739143547153714031762184a743a761a587a32173a073765387a175a182a1a471a371a6213210) = box27686_20_gram1448_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a2738273817380739753954387a196715341973186217621a9409840321061758273817380739143547153714031762184a743a761a587a32173a073765387a175a182a1a471a371a6213210 box27686_20_gram1448_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a27382738173807397539543 box27686_20_gram1448_run32_eq (box27686_20_gram1448_run64_eq))

def box27686_20_gram1448 : Tree 12 := .close 70 0xa963a653a682a3826382637276818261a621862186b963b996b8b39898b682618621984086b996b884a798b6807387a1967182618621984096b884a798b66175a2738273817380739753954387a196715341973186217621a9409840321061758273817380739143547153714031762184a743a761a587a32173a073765387a175a182a1a471a371a6213210
private theorem box27686_20_gram1448_checked : box27686_20_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1447_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1448_run (by decide +kernel)

private def box27686_20_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1447_right.bind (run row27686Orientation.signs 32 0x61752173762132a0a2732173a073705132a0a273a0735073705132a0a273a073507387a1705132a0a2738173a07350737653537161a587a387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1449_run0 : Option (Grid 12) := box27686_20_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1449_run0_eq : (box27686_20_gram1447_right.bind (run row27686Orientation.signs 32 0x61752173762132a0a2732173a073705132a0a273a0735073705132a0a273a073507387a1705132a0a2738173a07350737653537161a587a387a175a1a471a371)) = box27686_20_gram1449_run0 := by decide +kernel

private theorem box27686_20_gram1449_run : box27686_20_gram1447_right.bind (run row27686Orientation.signs 32 0x61752173762132a0a2732173a073705132a0a273a0735073705132a0a273a073507387a1705132a0a2738173a07350737653537161a587a387a175a1a471a371) = box27686_20_gram1449_run0 :=
  box27686_20_gram1449_run0_eq

private def box27686_20_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1449_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1449_left : Option (Grid 12) := box27686_20_gram1449_leftRows.map Grid.ofRows
private theorem box27686_20_gram1449_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1449_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1449_left := by decide +kernel

private def box27686_20_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1449_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1449_right : Option (Grid 12) := box27686_20_gram1449_rightRows.map Grid.ofRows
private theorem box27686_20_gram1449_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1449_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1449_right := by decide +kernel

private def box27686_20_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1449_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a182a19671973140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a371437170317621))).map Grid.toRows)
private def box27686_20_gram1450_run0 : Option (Grid 12) := box27686_20_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1450_run0_eq : (box27686_20_gram1449_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a182a19671973140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a371437170317621)) = box27686_20_gram1450_run0 := by decide +kernel

private def box27686_20_gram1450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1450_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69671973186217621984086b996b884a798b661758273))).map Grid.toRows)
private def box27686_20_gram1450_run32 : Option (Grid 12) := box27686_20_gram1450_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1450_run32_eq : (box27686_20_gram1450_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69671973186217621984086b996b884a798b661758273)) = box27686_20_gram1450_run32 := by decide +kernel

private theorem box27686_20_gram1450_run : box27686_20_gram1449_left.bind (run row27686Orientation.signs 46 0x86b996b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a182a19671973140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a371437170317621) = box27686_20_gram1450_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a182a19671973140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a371437170317621 box27686_20_gram1450_run0_eq (box27686_20_gram1450_run32_eq)

def box27686_20_gram1450 : Tree 12 := .close 46 0x86b996b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a182a19671973140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a371437170317621
private theorem box27686_20_gram1450_checked : box27686_20_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1449_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1450_run (by decide +kernel)

private def box27686_20_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1449_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a073a3828732967182618621762198a032a086b996b898b66175a273827381732173a073807387a182a19671705197318621762132a0a940984084a7617587a382a380a3a273827381732173a073807350739143a072a3715371437170317621))).map Grid.toRows)
private def box27686_20_gram1451_run0 : Option (Grid 12) := box27686_20_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1451_run0_eq : (box27686_20_gram1449_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a073a3828732967182618621762198a032a086b996b898b66175a273827381732173a073807387a182a19671705197318621762132a0a940984084a7617587a382a380a3a273827381732173a073807350739143a072a3715371437170317621)) = box27686_20_gram1451_run0 := by decide +kernel

private def box27686_20_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1451_run0.bind (run row27686Orientation.signs 22 0x409884a798b687a390a380a3a073a3828732967182618621762198a032a086b996b898b66175a27382738173))).map Grid.toRows)
private def box27686_20_gram1451_run32 : Option (Grid 12) := box27686_20_gram1451_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1451_run32_eq : (box27686_20_gram1451_run0.bind (run row27686Orientation.signs 22 0x409884a798b687a390a380a3a073a3828732967182618621762198a032a086b996b898b66175a27382738173)) = box27686_20_gram1451_run32 := by decide +kernel

private theorem box27686_20_gram1451_run : box27686_20_gram1449_right.bind (run row27686Orientation.signs 54 0x409884a798b687a390a380a3a073a3828732967182618621762198a032a086b996b898b66175a273827381732173a073807387a182a19671705197318621762132a0a940984084a7617587a382a380a3a273827381732173a073807350739143a072a3715371437170317621) = box27686_20_gram1451_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409884a798b687a390a380a3a073a3828732967182618621762198a032a086b996b898b66175a273827381732173a073807387a182a19671705197318621762132a0a940984084a7617587a382a380a3a273827381732173a073807350739143a072a3715371437170317621 box27686_20_gram1451_run0_eq (box27686_20_gram1451_run32_eq)

def box27686_20_gram1451 : Tree 12 := .close 54 0x409884a798b687a390a380a3a073a3828732967182618621762198a032a086b996b898b66175a273827381732173a073807387a182a19671705197318621762132a0a940984084a7617587a382a380a3a273827381732173a073807350739143a072a3715371437170317621
private theorem box27686_20_gram1451_checked : box27686_20_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1449_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1451_run (by decide +kernel)

def box27686_20_gram1449 : Tree 12 := .split 32 0x61752173762132a0a2732173a073705132a0a273a0735073705132a0a273a073507387a1705132a0a2738173a07350737653537161a587a387a175a1a471a371 3 7 (59167126360859) box27686_20_gram1450 box27686_20_gram1451
private theorem box27686_20_gram1449_checked : box27686_20_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1447_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1449_run box27686_20_gram1449_left_eq box27686_20_gram1449_right_eq box27686_20_gram1450_checked box27686_20_gram1451_checked

def box27686_20_gram1447 : Tree 12 := .split 29 0x61a5a2732173a6536352321052732173321021733210217332102173321021733210217332105371954140312173a07275a15471a37143717031 1 10 (127298699148774) box27686_20_gram1448 box27686_20_gram1449
private theorem box27686_20_gram1447_checked : box27686_20_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1446_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1447_run box27686_20_gram1447_left_eq box27686_20_gram1447_right_eq box27686_20_gram1448_checked box27686_20_gram1449_checked

private def box27686_20_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1446_right.bind (run row27686Orientation.signs 26 0x762121303210617576212130321061a52173a65376539143635240312130321043a752732173a07275a15471a371537143717031))).map Grid.toRows)
private def box27686_20_gram1452_run0 : Option (Grid 12) := box27686_20_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1452_run0_eq : (box27686_20_gram1446_right.bind (run row27686Orientation.signs 26 0x762121303210617576212130321061a52173a65376539143635240312130321043a752732173a07275a15471a371537143717031)) = box27686_20_gram1452_run0 := by decide +kernel

private theorem box27686_20_gram1452_run : box27686_20_gram1446_right.bind (run row27686Orientation.signs 26 0x762121303210617576212130321061a52173a65376539143635240312130321043a752732173a07275a15471a371537143717031) = box27686_20_gram1452_run0 :=
  box27686_20_gram1452_run0_eq

private def box27686_20_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1452_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1452_left : Option (Grid 12) := box27686_20_gram1452_leftRows.map Grid.ofRows
private theorem box27686_20_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1452_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1452_left := by decide +kernel

private def box27686_20_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1452_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1452_right : Option (Grid 12) := box27686_20_gram1452_rightRows.map Grid.ofRows
private theorem box27686_20_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1452_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1452_right := by decide +kernel

private def box27686_20_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1452_left.bind (run row27686Orientation.signs 16 0x87a1964064a581736052a6716471617587a35273507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1453_run0 : Option (Grid 12) := box27686_20_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1453_run0_eq : (box27686_20_gram1452_left.bind (run row27686Orientation.signs 16 0x87a1964064a581736052a6716471617587a35273507387a175a154a1a471a371)) = box27686_20_gram1453_run0 := by decide +kernel

private theorem box27686_20_gram1453_run : box27686_20_gram1452_left.bind (run row27686Orientation.signs 16 0x87a1964064a581736052a6716471617587a35273507387a175a154a1a471a371) = box27686_20_gram1453_run0 :=
  box27686_20_gram1453_run0_eq

private def box27686_20_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1453_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1453_left : Option (Grid 12) := box27686_20_gram1453_leftRows.map Grid.ofRows
private theorem box27686_20_gram1453_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1453_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1453_left := by decide +kernel

private def box27686_20_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1453_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1453_right : Option (Grid 12) := box27686_20_gram1453_rightRows.map Grid.ofRows
private theorem box27686_20_gram1453_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1453_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1453_right := by decide +kernel

private def box27686_20_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1453_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a681867163717621a940984096402130321086b996b898b696756475617595748173807397539543a07287a184a164a1867164714031a6217621602198402130321084a743a7957487a3a27381732173a0738073a371537197317031))).map Grid.toRows)
private def box27686_20_gram1454_run0 : Option (Grid 12) := box27686_20_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1454_run0_eq : (box27686_20_gram1453_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a681867163717621a940984096402130321086b996b898b696756475617595748173807397539543a07287a184a164a1867164714031a6217621602198402130321084a743a7957487a3a27381732173a0738073a371537197317031)) = box27686_20_gram1454_run0 := by decide +kernel

private def box27686_20_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1454_run0.bind (run row27686Orientation.signs 17 0x63a996b898b6a681867163717621a940984096402130321086b996b898b696756475))).map Grid.toRows)
private def box27686_20_gram1454_run32 : Option (Grid 12) := box27686_20_gram1454_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1454_run32_eq : (box27686_20_gram1454_run0.bind (run row27686Orientation.signs 17 0x63a996b898b6a681867163717621a940984096402130321086b996b898b696756475)) = box27686_20_gram1454_run32 := by decide +kernel

private theorem box27686_20_gram1454_run : box27686_20_gram1453_left.bind (run row27686Orientation.signs 49 0x63a996b898b6a681867163717621a940984096402130321086b996b898b696756475617595748173807397539543a07287a184a164a1867164714031a6217621602198402130321084a743a7957487a3a27381732173a0738073a371537197317031) = box27686_20_gram1454_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63a996b898b6a681867163717621a940984096402130321086b996b898b696756475617595748173807397539543a07287a184a164a1867164714031a6217621602198402130321084a743a7957487a3a27381732173a0738073a371537197317031 box27686_20_gram1454_run0_eq (box27686_20_gram1454_run32_eq)

def box27686_20_gram1454 : Tree 12 := .close 49 0x63a996b898b6a681867163717621a940984096402130321086b996b898b696756475617595748173807397539543a07287a184a164a1867164714031a6217621602198402130321084a743a7957487a3a27381732173a0738073a371537197317031
private theorem box27686_20_gram1454_checked : box27686_20_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1453_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1454_run (by decide +kernel)

private def box27686_20_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1453_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586716371954197317621984096b898b6967561759574817321738073975395439143867195419731403176219840321084a743a787a321738073a37143717031))).map Grid.toRows)
private def box27686_20_gram1455_run0 : Option (Grid 12) := box27686_20_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1455_run0_eq : (box27686_20_gram1453_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586716371954197317621984096b898b6967561759574817321738073975395439143867195419731403176219840321084a743a787a321738073a37143717031)) = box27686_20_gram1455_run0 := by decide +kernel

private def box27686_20_gram1455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1455_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_20_gram1455_run32 : Option (Grid 12) := box27686_20_gram1455_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1455_run32_eq : (box27686_20_gram1455_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_20_gram1455_run32 := by decide +kernel

private theorem box27686_20_gram1455_run : box27686_20_gram1453_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6967586716371954197317621984096b898b6967561759574817321738073975395439143867195419731403176219840321084a743a787a321738073a37143717031) = box27686_20_gram1455_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6967586716371954197317621984096b898b6967561759574817321738073975395439143867195419731403176219840321084a743a787a321738073a37143717031 box27686_20_gram1455_run0_eq (box27686_20_gram1455_run32_eq)

def box27686_20_gram1455 : Tree 12 := .close 37 0x63b996b8b39898b6967586716371954197317621984096b898b6967561759574817321738073975395439143867195419731403176219840321084a743a787a321738073a37143717031
private theorem box27686_20_gram1455_checked : box27686_20_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1453_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1455_run (by decide +kernel)

def box27686_20_gram1453 : Tree 12 := .split 16 0x87a1964064a581736052a6716471617587a35273507387a175a154a1a471a371 3 7 (59167126360859) box27686_20_gram1454 box27686_20_gram1455
private theorem box27686_20_gram1453_checked : box27686_20_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1452_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1453_run box27686_20_gram1453_left_eq box27686_20_gram1453_right_eq box27686_20_gram1454_checked box27686_20_gram1455_checked

private def box27686_20_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1452_right.bind (run row27686Orientation.signs 15 0x213032a0a051503153715341403143a7a273507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1456_run0 : Option (Grid 12) := box27686_20_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1456_run0_eq : (box27686_20_gram1452_right.bind (run row27686Orientation.signs 15 0x213032a0a051503153715341403143a7a273507387a175a154a1a471a371)) = box27686_20_gram1456_run0 := by decide +kernel

private theorem box27686_20_gram1456_run : box27686_20_gram1452_right.bind (run row27686Orientation.signs 15 0x213032a0a051503153715341403143a7a273507387a175a154a1a471a371) = box27686_20_gram1456_run0 :=
  box27686_20_gram1456_run0_eq

private def box27686_20_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1456_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1456_left : Option (Grid 12) := box27686_20_gram1456_leftRows.map Grid.ofRows
private theorem box27686_20_gram1456_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1456_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1456_left := by decide +kernel

private def box27686_20_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1456_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1456_right : Option (Grid 12) := box27686_20_gram1456_rightRows.map Grid.ofRows
private theorem box27686_20_gram1456_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1456_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1456_right := by decide +kernel

private def box27686_20_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1456_left.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a940984042a7617582a390a3a2738273427381732173807397539543914382a14031762132a0a9402130321084a743a7957487a3a2732173a073a072a371537197317031))).map Grid.toRows)
private def box27686_20_gram1457_run0 : Option (Grid 12) := box27686_20_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1457_run0_eq : (box27686_20_gram1456_left.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a940984042a7617582a390a3a2738273427381732173807397539543914382a14031762132a0a9402130321084a743a7957487a3a2732173a073a072a371537197317031)) = box27686_20_gram1457_run0 := by decide +kernel

private def box27686_20_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1457_run0.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a9409840))).map Grid.toRows)
private def box27686_20_gram1457_run32 : Option (Grid 12) := box27686_20_gram1457_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1457_run32_eq : (box27686_20_gram1457_run0.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a9409840)) = box27686_20_gram1457_run32 := by decide +kernel

private def box27686_20_gram1457_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1457_run32.bind (run row27686Orientation.signs 9 0x326163b996b8b39898b698a29671826186b9))).map Grid.toRows)
private def box27686_20_gram1457_run64 : Option (Grid 12) := box27686_20_gram1457_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1457_run64_eq : (box27686_20_gram1457_run32.bind (run row27686Orientation.signs 9 0x326163b996b8b39898b698a29671826186b9)) = box27686_20_gram1457_run64 := by decide +kernel

private theorem box27686_20_gram1457_run : box27686_20_gram1456_left.bind (run row27686Orientation.signs 73 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a940984042a7617582a390a3a2738273427381732173807397539543914382a14031762132a0a9402130321084a743a7957487a3a2732173a073a072a371537197317031) = box27686_20_gram1457_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a940984042a7617582a390a3a2738273427381732173807397539543914382a14031762132a0a9402130321084a743a7957487a3a2732173a073a072a371537197317031 box27686_20_gram1457_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a9409840 box27686_20_gram1457_run32_eq (box27686_20_gram1457_run64_eq))

def box27686_20_gram1457 : Tree 12 := .close 73 0x326163b996b8b39898b698a29671826186b996b898b661759283967186217621a940984086b996b898b6617592a382a390a3a273817321738073975384a287a19671954197318621762192a032a0a940984042a7617582a390a3a2738273427381732173807397539543914382a14031762132a0a9402130321084a743a7957487a3a2732173a073a072a371537197317031
private theorem box27686_20_gram1457_checked : box27686_20_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1456_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1457_run (by decide +kernel)

private def box27686_20_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1456_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_20_gram1458_run0 : Option (Grid 12) := box27686_20_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1458_run0_eq : (box27686_20_gram1456_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031)) = box27686_20_gram1458_run0 := by decide +kernel

private def box27686_20_gram1458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1458_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596719731))).map Grid.toRows)
private def box27686_20_gram1458_run32 : Option (Grid 12) := box27686_20_gram1458_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1458_run32_eq : (box27686_20_gram1458_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596719731)) = box27686_20_gram1458_run32 := by decide +kernel

private theorem box27686_20_gram1458_run : box27686_20_gram1456_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b663759671973186217621984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031) = box27686_20_gram1458_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b663759671973186217621984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031 box27686_20_gram1458_run0_eq (box27686_20_gram1458_run32_eq)

def box27686_20_gram1458 : Tree 12 := .close 39 0x63b996b8b39898b663759671973186217621984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031
private theorem box27686_20_gram1458_checked : box27686_20_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1456_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1458_run (by decide +kernel)

def box27686_20_gram1456 : Tree 12 := .split 15 0x213032a0a051503153715341403143a7a273507387a175a154a1a471a371 3 7 (59167126360859) box27686_20_gram1457 box27686_20_gram1458
private theorem box27686_20_gram1456_checked : box27686_20_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1452_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1456_run box27686_20_gram1456_left_eq box27686_20_gram1456_right_eq box27686_20_gram1457_checked box27686_20_gram1458_checked

def box27686_20_gram1452 : Tree 12 := .split 26 0x762121303210617576212130321061a52173a65376539143635240312130321043a752732173a07275a15471a371537143717031 1 10 (127298699148774) box27686_20_gram1453 box27686_20_gram1456
private theorem box27686_20_gram1452_checked : box27686_20_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1446_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1452_run box27686_20_gram1452_left_eq box27686_20_gram1452_right_eq box27686_20_gram1453_checked box27686_20_gram1456_checked

def box27686_20_gram1446 : Tree 12 := .split 3 0xa97443a7a371 1 7 (-35859546445317) box27686_20_gram1447 box27686_20_gram1452
theorem box27686_20_gram1446_checked : box27686_20_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1432_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1446_run box27686_20_gram1446_left_eq box27686_20_gram1446_right_eq box27686_20_gram1447_checked box27686_20_gram1452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
