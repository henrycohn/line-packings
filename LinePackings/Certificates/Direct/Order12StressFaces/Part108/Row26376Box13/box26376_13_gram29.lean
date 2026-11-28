module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

/-! # Gram checks for row 26376 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_13_gram29_run : box26376_13_gram28_left.bind (run row26376Orientation.signs 0 0x0) = box26376_13_gram28_left :=
  run_from_zero row26376Orientation.signs 0 box26376_13_gram28_left

private def box26376_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram28_left 0 0 3 11 (-46822927659181) false).map Grid.toRows)
private def box26376_13_gram29_left : Option (Grid 12) := box26376_13_gram29_leftRows.map Grid.ofRows
private theorem box26376_13_gram29_left_eq : splitChild? row26376Orientation.signs box26376_13_gram28_left 0 0 3 11 (-46822927659181) false = box26376_13_gram29_left := by decide +kernel

private def box26376_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram28_left 0 0 3 11 (-46822927659181) true).map Grid.toRows)
private def box26376_13_gram29_right : Option (Grid 12) := box26376_13_gram29_rightRows.map Grid.ofRows
private theorem box26376_13_gram29_right_eq : splitChild? row26376Orientation.signs box26376_13_gram28_left 0 0 3 11 (-46822927659181) true = box26376_13_gram29_right := by decide +kernel

private def box26376_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram29_left.bind (run row26376Orientation.signs 4 0xa0b591b350b1b031))).map Grid.toRows)
private def box26376_13_gram30_run0 : Option (Grid 12) := box26376_13_gram30_run0Rows.map Grid.ofRows
private theorem box26376_13_gram30_run0_eq : (box26376_13_gram29_left.bind (run row26376Orientation.signs 4 0xa0b591b350b1b031)) = box26376_13_gram30_run0 := by decide +kernel

private theorem box26376_13_gram30_run : box26376_13_gram29_left.bind (run row26376Orientation.signs 4 0xa0b591b350b1b031) = box26376_13_gram30_run0 :=
  box26376_13_gram30_run0_eq

private def box26376_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram30_run0 0 0 1 11 (100109964813954) false).map Grid.toRows)
private def box26376_13_gram30_left : Option (Grid 12) := box26376_13_gram30_leftRows.map Grid.ofRows
private theorem box26376_13_gram30_left_eq : splitChild? row26376Orientation.signs box26376_13_gram30_run0 0 0 1 11 (100109964813954) false = box26376_13_gram30_left := by decide +kernel

private def box26376_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram30_run0 0 0 1 11 (100109964813954) true).map Grid.toRows)
private def box26376_13_gram30_right : Option (Grid 12) := box26376_13_gram30_rightRows.map Grid.ofRows
private theorem box26376_13_gram30_right_eq : splitChild? row26376Orientation.signs box26376_13_gram30_run0 0 0 1 11 (100109964813954) true = box26376_13_gram30_right := by decide +kernel

private def box26376_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram30_left.bind (run row26376Orientation.signs 20 0x98b19840a3b898a5ba5385438043a9b1ba819041a39584b391b381b3b953a9b154b153b1ba81b431))).map Grid.toRows)
private def box26376_13_gram31_run0 : Option (Grid 12) := box26376_13_gram31_run0Rows.map Grid.ofRows
private theorem box26376_13_gram31_run0_eq : (box26376_13_gram30_left.bind (run row26376Orientation.signs 20 0x98b19840a3b898a5ba5385438043a9b1ba819041a39584b391b381b3b953a9b154b153b1ba81b431)) = box26376_13_gram31_run0 := by decide +kernel

private theorem box26376_13_gram31_run : box26376_13_gram30_left.bind (run row26376Orientation.signs 20 0x98b19840a3b898a5ba5385438043a9b1ba819041a39584b391b381b3b953a9b154b153b1ba81b431) = box26376_13_gram31_run0 :=
  box26376_13_gram31_run0_eq

private def box26376_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram31_run0 0 0 3 11 (-56393245437608) false).map Grid.toRows)
private def box26376_13_gram31_left : Option (Grid 12) := box26376_13_gram31_leftRows.map Grid.ofRows
private theorem box26376_13_gram31_left_eq : splitChild? row26376Orientation.signs box26376_13_gram31_run0 0 0 3 11 (-56393245437608) false = box26376_13_gram31_left := by decide +kernel

private def box26376_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram31_run0 0 0 3 11 (-56393245437608) true).map Grid.toRows)
private def box26376_13_gram31_right : Option (Grid 12) := box26376_13_gram31_rightRows.map Grid.ofRows
private theorem box26376_13_gram31_right_eq : splitChild? row26376Orientation.signs box26376_13_gram31_run0 0 0 3 11 (-56393245437608) true = box26376_13_gram31_right := by decide +kernel

private def box26376_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram31_left.bind (run row26376Orientation.signs 32 0x9087706287a176a1a65171b07098a1b571a56194609498b3a6b396b3ba839043706276a1603187b971b9b7a975a9a9b8a3b893b8b798a1b5b9a598a5b7a591a571a56194a9b3a6b396b385b3ba83ba53a65385ba75a9a9b8a6b8a3b8a1b5b9a598a5a39563b4a9b398b385b381b3ba83ba53b953854363b153b1b431b031))).map Grid.toRows)
private def box26376_13_gram32_run0 : Option (Grid 12) := box26376_13_gram32_run0Rows.map Grid.ofRows
private theorem box26376_13_gram32_run0_eq : (box26376_13_gram31_left.bind (run row26376Orientation.signs 32 0x9087706287a176a1a65171b07098a1b571a56194609498b3a6b396b3ba839043706276a1603187b971b9b7a975a9a9b8a3b893b8b798a1b5b9a598a5b7a591a571a56194a9b3a6b396b385b3ba83ba53a65385ba75a9a9b8a6b8a3b8a1b5b9a598a5a39563b4a9b398b385b381b3ba83ba53b953854363b153b1b431b031)) = box26376_13_gram32_run0 := by decide +kernel

private def box26376_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram32_run0.bind (run row26376Orientation.signs 31 0x9087706287a176a1a65171b07098a1b571a56194609498b3a6b396b3ba839043706276a1603187b971b9b7a975a9a9b8a3b893b8b798a1b5b9a598a5b7a5))).map Grid.toRows)
private def box26376_13_gram32_run32 : Option (Grid 12) := box26376_13_gram32_run32Rows.map Grid.ofRows
private theorem box26376_13_gram32_run32_eq : (box26376_13_gram32_run0.bind (run row26376Orientation.signs 31 0x9087706287a176a1a65171b07098a1b571a56194609498b3a6b396b3ba839043706276a1603187b971b9b7a975a9a9b8a3b893b8b798a1b5b9a598a5b7a5)) = box26376_13_gram32_run32 := by decide +kernel

private theorem box26376_13_gram32_run : box26376_13_gram31_left.bind (run row26376Orientation.signs 63 0x9087706287a176a1a65171b07098a1b571a56194609498b3a6b396b3ba839043706276a1603187b971b9b7a975a9a9b8a3b893b8b798a1b5b9a598a5b7a591a571a56194a9b3a6b396b385b3ba83ba53a65385ba75a9a9b8a6b8a3b8a1b5b9a598a5a39563b4a9b398b385b381b3ba83ba53b953854363b153b1b431b031) = box26376_13_gram32_run32 :=
  run_from_eq row26376Orientation.signs 32 31 0x9087706287a176a1a65171b07098a1b571a56194609498b3a6b396b3ba839043706276a1603187b971b9b7a975a9a9b8a3b893b8b798a1b5b9a598a5b7a591a571a56194a9b3a6b396b385b3ba83ba53a65385ba75a9a9b8a6b8a3b8a1b5b9a598a5a39563b4a9b398b385b381b3ba83ba53b953854363b153b1b431b031 box26376_13_gram32_run0_eq (box26376_13_gram32_run32_eq)

def box26376_13_gram32 : Tree 12 := .close 63 0x9087706287a176a1a65171b07098a1b571a56194609498b3a6b396b3ba839043706276a1603187b971b9b7a975a9a9b8a3b893b8b798a1b5b9a598a5b7a591a571a56194a9b3a6b396b385b3ba83ba53a65385ba75a9a9b8a6b8a3b8a1b5b9a598a5a39563b4a9b398b385b381b3ba83ba53b953854363b153b1b431b031
private theorem box26376_13_gram32_checked : box26376_13_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram32_run (by decide +kernel)

private def box26376_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram31_right.bind (run row26376Orientation.signs 32 0xa092a972a062a281a0818261a62182909280218092a7a29792b1b261a2618261a651603121b0a9b8a6b892a7a29782b6a1b598a56194a9b398b396b386b385b391b3ba53b953804386b185b1a0b1ba81b261a39593b463b490b484b381b353b1b431b031))).map Grid.toRows)
private def box26376_13_gram33_run0 : Option (Grid 12) := box26376_13_gram33_run0Rows.map Grid.ofRows
private theorem box26376_13_gram33_run0_eq : (box26376_13_gram31_right.bind (run row26376Orientation.signs 32 0xa092a972a062a281a0818261a62182909280218092a7a29792b1b261a2618261a651603121b0a9b8a6b892a7a29782b6a1b598a56194a9b398b396b386b385b391b3ba53b953804386b185b1a0b1ba81b261a39593b463b490b484b381b353b1b431b031)) = box26376_13_gram33_run0 := by decide +kernel

private def box26376_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram33_run0.bind (run row26376Orientation.signs 18 0xa092a972a062a281a0818261a62182909280218092a7a29792b1b261a2618261a6516031))).map Grid.toRows)
private def box26376_13_gram33_run32 : Option (Grid 12) := box26376_13_gram33_run32Rows.map Grid.ofRows
private theorem box26376_13_gram33_run32_eq : (box26376_13_gram33_run0.bind (run row26376Orientation.signs 18 0xa092a972a062a281a0818261a62182909280218092a7a29792b1b261a2618261a6516031)) = box26376_13_gram33_run32 := by decide +kernel

private theorem box26376_13_gram33_run : box26376_13_gram31_right.bind (run row26376Orientation.signs 50 0xa092a972a062a281a0818261a62182909280218092a7a29792b1b261a2618261a651603121b0a9b8a6b892a7a29782b6a1b598a56194a9b398b396b386b385b391b3ba53b953804386b185b1a0b1ba81b261a39593b463b490b484b381b353b1b431b031) = box26376_13_gram33_run32 :=
  run_from_eq row26376Orientation.signs 32 18 0xa092a972a062a281a0818261a62182909280218092a7a29792b1b261a2618261a651603121b0a9b8a6b892a7a29782b6a1b598a56194a9b398b396b386b385b391b3ba53b953804386b185b1a0b1ba81b261a39593b463b490b484b381b353b1b431b031 box26376_13_gram33_run0_eq (box26376_13_gram33_run32_eq)

def box26376_13_gram33 : Tree 12 := .close 50 0xa092a972a062a281a0818261a62182909280218092a7a29792b1b261a2618261a651603121b0a9b8a6b892a7a29782b6a1b598a56194a9b398b396b386b385b391b3ba53b953804386b185b1a0b1ba81b261a39593b463b490b484b381b353b1b431b031
private theorem box26376_13_gram33_checked : box26376_13_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram33_run (by decide +kernel)

def box26376_13_gram31 : Tree 12 := .split 20 0x98b19840a3b898a5ba5385438043a9b1ba819041a39584b391b381b3b953a9b154b153b1ba81b431 3 11 (-56393245437608) box26376_13_gram32 box26376_13_gram33
private theorem box26376_13_gram31_checked : box26376_13_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram31_run box26376_13_gram31_left_eq box26376_13_gram31_right_eq box26376_13_gram32_checked box26376_13_gram33_checked

private def box26376_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram30_right.bind (run row26376Orientation.signs 17 0x98b1985385b385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431))).map Grid.toRows)
private def box26376_13_gram34_run0 : Option (Grid 12) := box26376_13_gram34_run0Rows.map Grid.ofRows
private theorem box26376_13_gram34_run0_eq : (box26376_13_gram30_right.bind (run row26376Orientation.signs 17 0x98b1985385b385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431)) = box26376_13_gram34_run0 := by decide +kernel

private theorem box26376_13_gram34_run : box26376_13_gram30_right.bind (run row26376Orientation.signs 17 0x98b1985385b385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431) = box26376_13_gram34_run0 :=
  box26376_13_gram34_run0_eq

private def box26376_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram34_run0 0 0 3 11 (-56393245437608) false).map Grid.toRows)
private def box26376_13_gram34_left : Option (Grid 12) := box26376_13_gram34_leftRows.map Grid.ofRows
private theorem box26376_13_gram34_left_eq : splitChild? row26376Orientation.signs box26376_13_gram34_run0 0 0 3 11 (-56393245437608) false = box26376_13_gram34_left := by decide +kernel

private def box26376_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram34_run0 0 0 3 11 (-56393245437608) true).map Grid.toRows)
private def box26376_13_gram34_right : Option (Grid 12) := box26376_13_gram34_rightRows.map Grid.ofRows
private theorem box26376_13_gram34_right_eq : splitChild? row26376Orientation.signs box26376_13_gram34_run0 0 0 3 11 (-56393245437608) true = box26376_13_gram34_right := by decide +kernel

private def box26376_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram34_left.bind (run row26376Orientation.signs 32 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9a9b8a3b893b8a1b5b9a5b795a395a9b398b3ba83a483ba53b953804386b175a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031))).map Grid.toRows)
private def box26376_13_gram35_run0 : Option (Grid 12) := box26376_13_gram35_run0Rows.map Grid.ofRows
private theorem box26376_13_gram35_run0_eq : (box26376_13_gram34_left.bind (run row26376Orientation.signs 32 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9a9b8a3b893b8a1b5b9a5b795a395a9b398b3ba83a483ba53b953804386b175a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031)) = box26376_13_gram35_run0 := by decide +kernel

private def box26376_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram35_run0.bind (run row26376Orientation.signs 32 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9))).map Grid.toRows)
private def box26376_13_gram35_run32 : Option (Grid 12) := box26376_13_gram35_run32Rows.map Grid.ofRows
private theorem box26376_13_gram35_run32_eq : (box26376_13_gram35_run0.bind (run row26376Orientation.signs 32 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9)) = box26376_13_gram35_run32 := by decide +kernel

private def box26376_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram35_run32.bind (run row26376Orientation.signs 23 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b97062))).map Grid.toRows)
private def box26376_13_gram35_run64 : Option (Grid 12) := box26376_13_gram35_run64Rows.map Grid.ofRows
private theorem box26376_13_gram35_run64_eq : (box26376_13_gram35_run32.bind (run row26376Orientation.signs 23 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b97062)) = box26376_13_gram35_run64 := by decide +kernel

private theorem box26376_13_gram35_run : box26376_13_gram34_left.bind (run row26376Orientation.signs 87 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9a9b8a3b893b8a1b5b9a5b795a395a9b398b3ba83a483ba53b953804386b175a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031) = box26376_13_gram35_run64 :=
  run_from_eq row26376Orientation.signs 32 55 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9a9b8a3b893b8a1b5b9a5b795a395a9b398b3ba83a483ba53b953804386b175a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031 box26376_13_gram35_run0_eq (run_from_eq row26376Orientation.signs 32 23 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9 box26376_13_gram35_run32_eq (box26376_13_gram35_run64_eq))

def box26376_13_gram35 : Tree 12 := .close 87 0x906496b3607276a17180a6406340709890a790646072706287a176a1a04171807098706287a176a17180a4b9706287a176a171987098609498b396b387a1a6b87198b9a591a598b3ba83904387a1a9b8a3b893b87198a1b5b9a591a571a598b3ba83ba53a653905387b9b7a975a9a9b8a3b893b8a1b5b9a5b795a395a9b398b3ba83a483ba53b953804386b175a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031
private theorem box26376_13_gram35_checked : box26376_13_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram35_run (by decide +kernel)

private def box26376_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram34_right.bind (run row26376Orientation.signs 23 0x91a592a7a297a1b5ba835261a9b8a3b892a7a297ba53a9b898a5a39563b498b385b391b381b3b95353b1b431b031))).map Grid.toRows)
private def box26376_13_gram36_run0 : Option (Grid 12) := box26376_13_gram36_run0Rows.map Grid.ofRows
private theorem box26376_13_gram36_run0_eq : (box26376_13_gram34_right.bind (run row26376Orientation.signs 23 0x91a592a7a297a1b5ba835261a9b8a3b892a7a297ba53a9b898a5a39563b498b385b391b381b3b95353b1b431b031)) = box26376_13_gram36_run0 := by decide +kernel

private theorem box26376_13_gram36_run : box26376_13_gram34_right.bind (run row26376Orientation.signs 23 0x91a592a7a297a1b5ba835261a9b8a3b892a7a297ba53a9b898a5a39563b498b385b391b381b3b95353b1b431b031) = box26376_13_gram36_run0 :=
  box26376_13_gram36_run0_eq

private def box26376_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram36_run0 0 0 1 11 (106360745612983) false).map Grid.toRows)
private def box26376_13_gram36_left : Option (Grid 12) := box26376_13_gram36_leftRows.map Grid.ofRows
private theorem box26376_13_gram36_left_eq : splitChild? row26376Orientation.signs box26376_13_gram36_run0 0 0 1 11 (106360745612983) false = box26376_13_gram36_left := by decide +kernel

private def box26376_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram36_run0 0 0 1 11 (106360745612983) true).map Grid.toRows)
private def box26376_13_gram36_right : Option (Grid 12) := box26376_13_gram36_rightRows.map Grid.ofRows
private theorem box26376_13_gram36_right_eq : splitChild? row26376Orientation.signs box26376_13_gram36_run0 0 0 1 11 (106360745612983) true = box26376_13_gram36_right := by decide +kernel

private def box26376_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram36_left.bind (run row26376Orientation.signs 24 0x321032b921a892a7a2979253a281b2618261823052302130321032b663b481b386b153b150b1b2615261b431b03121b0))).map Grid.toRows)
private def box26376_13_gram37_run0 : Option (Grid 12) := box26376_13_gram37_run0Rows.map Grid.ofRows
private theorem box26376_13_gram37_run0_eq : (box26376_13_gram36_left.bind (run row26376Orientation.signs 24 0x321032b921a892a7a2979253a281b2618261823052302130321032b663b481b386b153b150b1b2615261b431b03121b0)) = box26376_13_gram37_run0 := by decide +kernel

private theorem box26376_13_gram37_run : box26376_13_gram36_left.bind (run row26376Orientation.signs 24 0x321032b921a892a7a2979253a281b2618261823052302130321032b663b481b386b153b150b1b2615261b431b03121b0) = box26376_13_gram37_run0 :=
  box26376_13_gram37_run0_eq

def box26376_13_gram37 : Tree 12 := .close 24 0x321032b921a892a7a2979253a281b2618261823052302130321032b663b481b386b153b150b1b2615261b431b03121b0
private theorem box26376_13_gram37_checked : box26376_13_gram37.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram37_run (by decide +kernel)

private def box26376_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram36_right.bind (run row26376Orientation.signs 32 0x92309320321032b9219892a7a297b95392539053906292b182a1b261a26182615261603121b03250a9b8a6b893b882b632b661b598a596b463b498b386b385b365b381b3b953a653965386b163b153b150b1b261b431b031))).map Grid.toRows)
private def box26376_13_gram38_run0 : Option (Grid 12) := box26376_13_gram38_run0Rows.map Grid.ofRows
private theorem box26376_13_gram38_run0_eq : (box26376_13_gram36_right.bind (run row26376Orientation.signs 32 0x92309320321032b9219892a7a297b95392539053906292b182a1b261a26182615261603121b03250a9b8a6b893b882b632b661b598a596b463b498b386b385b365b381b3b953a653965386b163b153b150b1b261b431b031)) = box26376_13_gram38_run0 := by decide +kernel

private def box26376_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram38_run0.bind (run row26376Orientation.signs 12 0x92309320321032b9219892a7a297b95392539053906292b1))).map Grid.toRows)
private def box26376_13_gram38_run32 : Option (Grid 12) := box26376_13_gram38_run32Rows.map Grid.ofRows
private theorem box26376_13_gram38_run32_eq : (box26376_13_gram38_run0.bind (run row26376Orientation.signs 12 0x92309320321032b9219892a7a297b95392539053906292b1)) = box26376_13_gram38_run32 := by decide +kernel

private theorem box26376_13_gram38_run : box26376_13_gram36_right.bind (run row26376Orientation.signs 44 0x92309320321032b9219892a7a297b95392539053906292b182a1b261a26182615261603121b03250a9b8a6b893b882b632b661b598a596b463b498b386b385b365b381b3b953a653965386b163b153b150b1b261b431b031) = box26376_13_gram38_run32 :=
  run_from_eq row26376Orientation.signs 32 12 0x92309320321032b9219892a7a297b95392539053906292b182a1b261a26182615261603121b03250a9b8a6b893b882b632b661b598a596b463b498b386b385b365b381b3b953a653965386b163b153b150b1b261b431b031 box26376_13_gram38_run0_eq (box26376_13_gram38_run32_eq)

def box26376_13_gram38 : Tree 12 := .close 44 0x92309320321032b9219892a7a297b95392539053906292b182a1b261a26182615261603121b03250a9b8a6b893b882b632b661b598a596b463b498b386b385b365b381b3b953a653965386b163b153b150b1b261b431b031
private theorem box26376_13_gram38_checked : box26376_13_gram38.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram38_run (by decide +kernel)

def box26376_13_gram36 : Tree 12 := .split 23 0x91a592a7a297a1b5ba835261a9b8a3b892a7a297ba53a9b898a5a39563b498b385b391b381b3b95353b1b431b031 1 11 (106360745612983) box26376_13_gram37 box26376_13_gram38
private theorem box26376_13_gram36_checked : box26376_13_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram36_run box26376_13_gram36_left_eq box26376_13_gram36_right_eq box26376_13_gram37_checked box26376_13_gram38_checked

def box26376_13_gram34 : Tree 12 := .split 17 0x98b1985385b385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431 3 11 (-56393245437608) box26376_13_gram35 box26376_13_gram36
private theorem box26376_13_gram34_checked : box26376_13_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram34_run box26376_13_gram34_left_eq box26376_13_gram34_right_eq box26376_13_gram35_checked box26376_13_gram36_checked

def box26376_13_gram30 : Tree 12 := .split 4 0xa0b591b350b1b031 1 11 (100109964813954) box26376_13_gram31 box26376_13_gram34
private theorem box26376_13_gram30_checked : box26376_13_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram30_run box26376_13_gram30_left_eq box26376_13_gram30_right_eq box26376_13_gram31_checked box26376_13_gram34_checked

private def box26376_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram29_right.bind (run row26376Orientation.signs 2 0xa0b5b031))).map Grid.toRows)
private def box26376_13_gram39_run0 : Option (Grid 12) := box26376_13_gram39_run0Rows.map Grid.ofRows
private theorem box26376_13_gram39_run0_eq : (box26376_13_gram29_right.bind (run row26376Orientation.signs 2 0xa0b5b031)) = box26376_13_gram39_run0 := by decide +kernel

private theorem box26376_13_gram39_run : box26376_13_gram29_right.bind (run row26376Orientation.signs 2 0xa0b5b031) = box26376_13_gram39_run0 :=
  box26376_13_gram39_run0_eq

private def box26376_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram39_run0 0 0 1 11 (100109964813954) false).map Grid.toRows)
private def box26376_13_gram39_left : Option (Grid 12) := box26376_13_gram39_leftRows.map Grid.ofRows
private theorem box26376_13_gram39_left_eq : splitChild? row26376Orientation.signs box26376_13_gram39_run0 0 0 1 11 (100109964813954) false = box26376_13_gram39_left := by decide +kernel

private def box26376_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram39_run0 0 0 1 11 (100109964813954) true).map Grid.toRows)
private def box26376_13_gram39_right : Option (Grid 12) := box26376_13_gram39_rightRows.map Grid.ofRows
private theorem box26376_13_gram39_right_eq : splitChild? row26376Orientation.signs box26376_13_gram39_run0 0 0 1 11 (100109964813954) true = box26376_13_gram39_right := by decide +kernel

private def box26376_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram39_left.bind (run row26376Orientation.signs 14 0x92a7619496b3b953a9b1b21093b463b491b353b1ba81b431b03121b0))).map Grid.toRows)
private def box26376_13_gram40_run0 : Option (Grid 12) := box26376_13_gram40_run0Rows.map Grid.ofRows
private theorem box26376_13_gram40_run0_eq : (box26376_13_gram39_left.bind (run row26376Orientation.signs 14 0x92a7619496b3b953a9b1b21093b463b491b353b1ba81b431b03121b0)) = box26376_13_gram40_run0 := by decide +kernel

private theorem box26376_13_gram40_run : box26376_13_gram39_left.bind (run row26376Orientation.signs 14 0x92a7619496b3b953a9b1b21093b463b491b353b1ba81b431b03121b0) = box26376_13_gram40_run0 :=
  box26376_13_gram40_run0_eq

private def box26376_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram40_run0 0 0 3 11 (-37252609880755) false).map Grid.toRows)
private def box26376_13_gram40_left : Option (Grid 12) := box26376_13_gram40_leftRows.map Grid.ofRows
private theorem box26376_13_gram40_left_eq : splitChild? row26376Orientation.signs box26376_13_gram40_run0 0 0 3 11 (-37252609880755) false = box26376_13_gram40_left := by decide +kernel

private def box26376_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram40_run0 0 0 3 11 (-37252609880755) true).map Grid.toRows)
private def box26376_13_gram40_right : Option (Grid 12) := box26376_13_gram40_rightRows.map Grid.ofRows
private theorem box26376_13_gram40_right_eq : splitChild? row26376Orientation.signs box26376_13_gram40_run0 0 0 3 11 (-37252609880755) true = box26376_13_gram40_right := by decide +kernel

private def box26376_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram40_left.bind (run row26376Orientation.signs 18 0x321032b921b992a7a9b1a2b1ba81b2612130321032b663b4619496b381b3b953b43121b0))).map Grid.toRows)
private def box26376_13_gram41_run0 : Option (Grid 12) := box26376_13_gram41_run0Rows.map Grid.ofRows
private theorem box26376_13_gram41_run0_eq : (box26376_13_gram40_left.bind (run row26376Orientation.signs 18 0x321032b921b992a7a9b1a2b1ba81b2612130321032b663b4619496b381b3b953b43121b0)) = box26376_13_gram41_run0 := by decide +kernel

private theorem box26376_13_gram41_run : box26376_13_gram40_left.bind (run row26376Orientation.signs 18 0x321032b921b992a7a9b1a2b1ba81b2612130321032b663b4619496b381b3b953b43121b0) = box26376_13_gram41_run0 :=
  box26376_13_gram41_run0_eq

def box26376_13_gram41 : Tree 12 := .close 18 0x321032b921b992a7a9b1a2b1ba81b2612130321032b663b4619496b381b3b953b43121b0
private theorem box26376_13_gram41_checked : box26376_13_gram41.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram41_run (by decide +kernel)

private def box26376_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram40_right.bind (run row26376Orientation.signs 25 0x321021a8a29782b686b1b26192402140923042302130b210321042b632b663b490b4619496b386b3b95363b1b431b03121b0))).map Grid.toRows)
private def box26376_13_gram42_run0 : Option (Grid 12) := box26376_13_gram42_run0Rows.map Grid.ofRows
private theorem box26376_13_gram42_run0_eq : (box26376_13_gram40_right.bind (run row26376Orientation.signs 25 0x321021a8a29782b686b1b26192402140923042302130b210321042b632b663b490b4619496b386b3b95363b1b431b03121b0)) = box26376_13_gram42_run0 := by decide +kernel

private theorem box26376_13_gram42_run : box26376_13_gram40_right.bind (run row26376Orientation.signs 25 0x321021a8a29782b686b1b26192402140923042302130b210321042b632b663b490b4619496b386b3b95363b1b431b03121b0) = box26376_13_gram42_run0 :=
  box26376_13_gram42_run0_eq

def box26376_13_gram42 : Tree 12 := .close 25 0x321021a8a29782b686b1b26192402140923042302130b210321042b632b663b490b4619496b386b3b95363b1b431b03121b0
private theorem box26376_13_gram42_checked : box26376_13_gram42.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram42_run (by decide +kernel)

def box26376_13_gram40 : Tree 12 := .split 14 0x92a7619496b3b953a9b1b21093b463b491b353b1ba81b431b03121b0 3 11 (-37252609880755) box26376_13_gram41 box26376_13_gram42
private theorem box26376_13_gram40_checked : box26376_13_gram40.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram40_run box26376_13_gram40_left_eq box26376_13_gram40_right_eq box26376_13_gram41_checked box26376_13_gram42_checked

private def box26376_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram39_right.bind (run row26376Orientation.signs 4 0xa6b861b586b1b261))).map Grid.toRows)
private def box26376_13_gram43_run0 : Option (Grid 12) := box26376_13_gram43_run0Rows.map Grid.ofRows
private theorem box26376_13_gram43_run0_eq : (box26376_13_gram39_right.bind (run row26376Orientation.signs 4 0xa6b861b586b1b261)) = box26376_13_gram43_run0 := by decide +kernel

private theorem box26376_13_gram43_run : box26376_13_gram39_right.bind (run row26376Orientation.signs 4 0xa6b861b586b1b261) = box26376_13_gram43_run0 :=
  box26376_13_gram43_run0_eq

private def box26376_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram43_run0 0 0 3 11 (-37252609880755) false).map Grid.toRows)
private def box26376_13_gram43_left : Option (Grid 12) := box26376_13_gram43_leftRows.map Grid.ofRows
private theorem box26376_13_gram43_left_eq : splitChild? row26376Orientation.signs box26376_13_gram43_run0 0 0 3 11 (-37252609880755) false = box26376_13_gram43_left := by decide +kernel

private def box26376_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram43_run0 0 0 3 11 (-37252609880755) true).map Grid.toRows)
private def box26376_13_gram43_right : Option (Grid 12) := box26376_13_gram43_rightRows.map Grid.ofRows
private theorem box26376_13_gram43_right_eq : splitChild? row26376Orientation.signs box26376_13_gram43_run0 0 0 3 11 (-37252609880755) true = box26376_13_gram43_right := by decide +kernel

private def box26376_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram43_left.bind (run row26376Orientation.signs 32 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a62121803210a2979253a9b1826121808261526121803210a1b5ba81a681826121b096b386b365b381438043b261603121b082b663b484b391b3b95363b153b1b431b031))).map Grid.toRows)
private def box26376_13_gram44_run0 : Option (Grid 12) := box26376_13_gram44_run0Rows.map Grid.ofRows
private theorem box26376_13_gram44_run0_eq : (box26376_13_gram43_left.bind (run row26376Orientation.signs 32 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a62121803210a2979253a9b1826121808261526121803210a1b5ba81a681826121b096b386b365b381438043b261603121b082b663b484b391b3b95363b153b1b431b031)) = box26376_13_gram44_run0 := by decide +kernel

private def box26376_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram44_run0.bind (run row26376Orientation.signs 32 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a6212180))).map Grid.toRows)
private def box26376_13_gram44_run32 : Option (Grid 12) := box26376_13_gram44_run32Rows.map Grid.ofRows
private theorem box26376_13_gram44_run32_eq : (box26376_13_gram44_run0.bind (run row26376Orientation.signs 32 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a6212180)) = box26376_13_gram44_run32 := by decide +kernel

private def box26376_13_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram44_run32.bind (run row26376Orientation.signs 3 0x8042803282a1))).map Grid.toRows)
private def box26376_13_gram44_run64 : Option (Grid 12) := box26376_13_gram44_run64Rows.map Grid.ofRows
private theorem box26376_13_gram44_run64_eq : (box26376_13_gram44_run32.bind (run row26376Orientation.signs 3 0x8042803282a1)) = box26376_13_gram44_run64 := by decide +kernel

private theorem box26376_13_gram44_run : box26376_13_gram43_left.bind (run row26376Orientation.signs 67 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a62121803210a2979253a9b1826121808261526121803210a1b5ba81a681826121b096b386b365b381438043b261603121b082b663b484b391b3b95363b153b1b431b031) = box26376_13_gram44_run64 :=
  run_from_eq row26376Orientation.signs 32 35 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a62121803210a2979253a9b1826121808261526121803210a1b5ba81a681826121b096b386b365b381438043b261603121b082b663b484b391b3b95363b153b1b431b031 box26376_13_gram44_run0_eq (run_from_eq row26376Orientation.signs 32 3 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a6212180 box26376_13_gram44_run32_eq (box26376_13_gram44_run64_eq))

def box26376_13_gram44 : Tree 12 := .close 67 0x8042803282a18261423132903240214092304230a29742b63265b293529392539062329092a73265529392539062b261a26152612180321092a79253a26182615261a62121803210a2979253a9b1826121808261526121803210a1b5ba81a681826121b096b386b365b381438043b261603121b082b663b484b391b3b95363b153b1b431b031
private theorem box26376_13_gram44_checked : box26376_13_gram44.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram44_run (by decide +kernel)

private def box26376_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram43_right.bind (run row26376Orientation.signs 11 0xb26121b0b26121b091b3b953814384b353b1b431b031))).map Grid.toRows)
private def box26376_13_gram45_run0 : Option (Grid 12) := box26376_13_gram45_run0Rows.map Grid.ofRows
private theorem box26376_13_gram45_run0_eq : (box26376_13_gram43_right.bind (run row26376Orientation.signs 11 0xb26121b0b26121b091b3b953814384b353b1b431b031)) = box26376_13_gram45_run0 := by decide +kernel

private theorem box26376_13_gram45_run : box26376_13_gram43_right.bind (run row26376Orientation.signs 11 0xb26121b0b26121b091b3b953814384b353b1b431b031) = box26376_13_gram45_run0 :=
  box26376_13_gram45_run0_eq

private def box26376_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram45_run0 0 0 1 11 (106360745612983) false).map Grid.toRows)
private def box26376_13_gram45_left : Option (Grid 12) := box26376_13_gram45_leftRows.map Grid.ofRows
private theorem box26376_13_gram45_left_eq : splitChild? row26376Orientation.signs box26376_13_gram45_run0 0 0 1 11 (106360745612983) false = box26376_13_gram45_left := by decide +kernel

private def box26376_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram45_run0 0 0 1 11 (106360745612983) true).map Grid.toRows)
private def box26376_13_gram45_right : Option (Grid 12) := box26376_13_gram45_rightRows.map Grid.ofRows
private theorem box26376_13_gram45_right_eq : splitChild? row26376Orientation.signs box26376_13_gram45_run0 0 0 1 11 (106360745612983) true = box26376_13_gram45_right := by decide +kernel

private def box26376_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram45_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a1656194a96496b386b365b3a483b953a452a9b1a681b261a62192405240914092305230423021305410b21052103210a29742b632b6a3b593b463b490b492b3a483b953a9b186b153b150b1ba81b261b431b03121b0b2103210))).map Grid.toRows)
private def box26376_13_gram46_run0 : Option (Grid 12) := box26376_13_gram46_run0Rows.map Grid.ofRows
private theorem box26376_13_gram46_run0_eq : (box26376_13_gram45_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a1656194a96496b386b365b3a483b953a452a9b1a681b261a62192405240914092305230423021305410b21052103210a29742b632b6a3b593b463b490b492b3a483b953a9b186b153b150b1ba81b261b431b03121b0b2103210)) = box26376_13_gram46_run0 := by decide +kernel

private def box26376_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram46_run0.bind (run row26376Orientation.signs 16 0x21a8a29782b6a1656194a96496b386b365b3a483b953a452a9b1a681b261a621))).map Grid.toRows)
private def box26376_13_gram46_run32 : Option (Grid 12) := box26376_13_gram46_run32Rows.map Grid.ofRows
private theorem box26376_13_gram46_run32_eq : (box26376_13_gram46_run0.bind (run row26376Orientation.signs 16 0x21a8a29782b6a1656194a96496b386b365b3a483b953a452a9b1a681b261a621)) = box26376_13_gram46_run32 := by decide +kernel

private theorem box26376_13_gram46_run : box26376_13_gram45_left.bind (run row26376Orientation.signs 48 0x21a8a29782b6a1656194a96496b386b365b3a483b953a452a9b1a681b261a62192405240914092305230423021305410b21052103210a29742b632b6a3b593b463b490b492b3a483b953a9b186b153b150b1ba81b261b431b03121b0b2103210) = box26376_13_gram46_run32 :=
  run_from_eq row26376Orientation.signs 32 16 0x21a8a29782b6a1656194a96496b386b365b3a483b953a452a9b1a681b261a62192405240914092305230423021305410b21052103210a29742b632b6a3b593b463b490b492b3a483b953a9b186b153b150b1ba81b261b431b03121b0b2103210 box26376_13_gram46_run0_eq (box26376_13_gram46_run32_eq)

def box26376_13_gram46 : Tree 12 := .close 48 0x21a8a29782b6a1656194a96496b386b365b3a483b953a452a9b1a681b261a62192405240914092305230423021305410b21052103210a29742b632b6a3b593b463b490b492b3a483b953a9b186b153b150b1ba81b261b431b03121b0b2103210
private theorem box26376_13_gram46_checked : box26376_13_gram46.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram46_run (by decide +kernel)

private def box26376_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram45_right.bind (run row26376Orientation.signs 32 0xb06460a2a062a681a281a08121b0a29782b6a165a06586b365b392b3b9538143a9b182a1a681b26182616031a62121b0b2103210a29761b593b463b484b391b380b3a9b186b163b153b192b150b1ba81b261b431b03121b0))).map Grid.toRows)
private def box26376_13_gram47_run0 : Option (Grid 12) := box26376_13_gram47_run0Rows.map Grid.ofRows
private theorem box26376_13_gram47_run0_eq : (box26376_13_gram45_right.bind (run row26376Orientation.signs 32 0xb06460a2a062a681a281a08121b0a29782b6a165a06586b365b392b3b9538143a9b182a1a681b26182616031a62121b0b2103210a29761b593b463b484b391b380b3a9b186b163b153b192b150b1ba81b261b431b03121b0)) = box26376_13_gram47_run0 := by decide +kernel

private def box26376_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram47_run0.bind (run row26376Orientation.signs 12 0xb06460a2a062a681a281a08121b0a29782b6a165a06586b3))).map Grid.toRows)
private def box26376_13_gram47_run32 : Option (Grid 12) := box26376_13_gram47_run32Rows.map Grid.ofRows
private theorem box26376_13_gram47_run32_eq : (box26376_13_gram47_run0.bind (run row26376Orientation.signs 12 0xb06460a2a062a681a281a08121b0a29782b6a165a06586b3)) = box26376_13_gram47_run32 := by decide +kernel

private theorem box26376_13_gram47_run : box26376_13_gram45_right.bind (run row26376Orientation.signs 44 0xb06460a2a062a681a281a08121b0a29782b6a165a06586b365b392b3b9538143a9b182a1a681b26182616031a62121b0b2103210a29761b593b463b484b391b380b3a9b186b163b153b192b150b1ba81b261b431b03121b0) = box26376_13_gram47_run32 :=
  run_from_eq row26376Orientation.signs 32 12 0xb06460a2a062a681a281a08121b0a29782b6a165a06586b365b392b3b9538143a9b182a1a681b26182616031a62121b0b2103210a29761b593b463b484b391b380b3a9b186b163b153b192b150b1ba81b261b431b03121b0 box26376_13_gram47_run0_eq (box26376_13_gram47_run32_eq)

def box26376_13_gram47 : Tree 12 := .close 44 0xb06460a2a062a681a281a08121b0a29782b6a165a06586b365b392b3b9538143a9b182a1a681b26182616031a62121b0b2103210a29761b593b463b484b391b380b3a9b186b163b153b192b150b1ba81b261b431b03121b0
private theorem box26376_13_gram47_checked : box26376_13_gram47.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram47_run (by decide +kernel)

def box26376_13_gram45 : Tree 12 := .split 11 0xb26121b0b26121b091b3b953814384b353b1b431b031 1 11 (106360745612983) box26376_13_gram46 box26376_13_gram47
private theorem box26376_13_gram45_checked : box26376_13_gram45.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram45_run box26376_13_gram45_left_eq box26376_13_gram45_right_eq box26376_13_gram46_checked box26376_13_gram47_checked

def box26376_13_gram43 : Tree 12 := .split 4 0xa6b861b586b1b261 3 11 (-37252609880755) box26376_13_gram44 box26376_13_gram45
private theorem box26376_13_gram43_checked : box26376_13_gram43.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram43_run box26376_13_gram43_left_eq box26376_13_gram43_right_eq box26376_13_gram44_checked box26376_13_gram45_checked

def box26376_13_gram39 : Tree 12 := .split 2 0xa0b5b031 1 11 (100109964813954) box26376_13_gram40 box26376_13_gram43
private theorem box26376_13_gram39_checked : box26376_13_gram39.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram39_run box26376_13_gram39_left_eq box26376_13_gram39_right_eq box26376_13_gram40_checked box26376_13_gram43_checked

def box26376_13_gram29 : Tree 12 := .split 0 0x0 3 11 (-46822927659181) box26376_13_gram30 box26376_13_gram39
theorem box26376_13_gram29_checked : box26376_13_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram29_run box26376_13_gram29_left_eq box26376_13_gram29_right_eq box26376_13_gram30_checked box26376_13_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
