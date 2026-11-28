module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

/-! # Gram checks for row 26376 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_14_gram31_run : box26376_14_gram30_left.bind (run row26376Orientation.signs 0 0x0) = box26376_14_gram30_left :=
  run_from_zero row26376Orientation.signs 0 box26376_14_gram30_left

private def box26376_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram30_left 0 0 3 11 (-47662356200378) false).map Grid.toRows)
private def box26376_14_gram31_left : Option (Grid 12) := box26376_14_gram31_leftRows.map Grid.ofRows
private theorem box26376_14_gram31_left_eq : splitChild? row26376Orientation.signs box26376_14_gram30_left 0 0 3 11 (-47662356200378) false = box26376_14_gram31_left := by decide +kernel

private def box26376_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram30_left 0 0 3 11 (-47662356200378) true).map Grid.toRows)
private def box26376_14_gram31_right : Option (Grid 12) := box26376_14_gram31_rightRows.map Grid.ofRows
private theorem box26376_14_gram31_right_eq : splitChild? row26376Orientation.signs box26376_14_gram30_left 0 0 3 11 (-47662356200378) true = box26376_14_gram31_right := by decide +kernel

private def box26376_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram31_left.bind (run row26376Orientation.signs 1 0x63b1))).map Grid.toRows)
private def box26376_14_gram32_run0 : Option (Grid 12) := box26376_14_gram32_run0Rows.map Grid.ofRows
private theorem box26376_14_gram32_run0_eq : (box26376_14_gram31_left.bind (run row26376Orientation.signs 1 0x63b1)) = box26376_14_gram32_run0 := by decide +kernel

private theorem box26376_14_gram32_run : box26376_14_gram31_left.bind (run row26376Orientation.signs 1 0x63b1) = box26376_14_gram32_run0 :=
  box26376_14_gram32_run0_eq

private def box26376_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram32_run0 0 0 1 11 (100410828492464) false).map Grid.toRows)
private def box26376_14_gram32_left : Option (Grid 12) := box26376_14_gram32_leftRows.map Grid.ofRows
private theorem box26376_14_gram32_left_eq : splitChild? row26376Orientation.signs box26376_14_gram32_run0 0 0 1 11 (100410828492464) false = box26376_14_gram32_left := by decide +kernel

private def box26376_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram32_run0 0 0 1 11 (100410828492464) true).map Grid.toRows)
private def box26376_14_gram32_right : Option (Grid 12) := box26376_14_gram32_rightRows.map Grid.ofRows
private theorem box26376_14_gram32_right_eq : splitChild? row26376Orientation.signs box26376_14_gram32_run0 0 0 1 11 (100410828492464) true = box26376_14_gram32_right := by decide +kernel

private def box26376_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram32_left.bind (run row26376Orientation.signs 11 0x9041a3b8a39563b484b391b3a9b153b1ba81ba51b431))).map Grid.toRows)
private def box26376_14_gram33_run0 : Option (Grid 12) := box26376_14_gram33_run0Rows.map Grid.ofRows
private theorem box26376_14_gram33_run0_eq : (box26376_14_gram32_left.bind (run row26376Orientation.signs 11 0x9041a3b8a39563b484b391b3a9b153b1ba81ba51b431)) = box26376_14_gram33_run0 := by decide +kernel

private theorem box26376_14_gram33_run : box26376_14_gram32_left.bind (run row26376Orientation.signs 11 0x9041a3b8a39563b484b391b3a9b153b1ba81ba51b431) = box26376_14_gram33_run0 :=
  box26376_14_gram33_run0_eq

private def box26376_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram33_run0 0 0 3 11 (-57104353171212) false).map Grid.toRows)
private def box26376_14_gram33_left : Option (Grid 12) := box26376_14_gram33_leftRows.map Grid.ofRows
private theorem box26376_14_gram33_left_eq : splitChild? row26376Orientation.signs box26376_14_gram33_run0 0 0 3 11 (-57104353171212) false = box26376_14_gram33_left := by decide +kernel

private def box26376_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram33_run0 0 0 3 11 (-57104353171212) true).map Grid.toRows)
private def box26376_14_gram33_right : Option (Grid 12) := box26376_14_gram33_rightRows.map Grid.ofRows
private theorem box26376_14_gram33_right_eq : splitChild? row26376Orientation.signs box26376_14_gram33_run0 0 0 3 11 (-57104353171212) true = box26376_14_gram33_right := by decide +kernel

private def box26376_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram33_left.bind (run row26376Orientation.signs 32 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba83904375a9a6b8a3b893b8a1b5b9a598a5a9b398b385b3ba83ba53804398b185b1a3b8a39563b49864a9b396b386b384b381b3ba83ba53b953854354b163b153b1b431))).map Grid.toRows)
private def box26376_14_gram34_run0 : Option (Grid 12) := box26376_14_gram34_run0Rows.map Grid.ofRows
private theorem box26376_14_gram34_run0_eq : (box26376_14_gram33_left.bind (run row26376Orientation.signs 32 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba83904375a9a6b8a3b893b8a1b5b9a598a5a9b398b385b3ba83ba53804398b185b1a3b8a39563b49864a9b396b386b384b381b3ba83ba53b953854354b163b153b1b431)) = box26376_14_gram34_run0 := by decide +kernel

private def box26376_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram34_run0.bind (run row26376Orientation.signs 32 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba839043))).map Grid.toRows)
private def box26376_14_gram34_run32 : Option (Grid 12) := box26376_14_gram34_run32Rows.map Grid.ofRows
private theorem box26376_14_gram34_run32_eq : (box26376_14_gram34_run0.bind (run row26376Orientation.signs 32 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba839043)) = box26376_14_gram34_run32 := by decide +kernel

private def box26376_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram34_run32.bind (run row26376Orientation.signs 3 0x706276a1a671))).map Grid.toRows)
private def box26376_14_gram34_run64 : Option (Grid 12) := box26376_14_gram34_run64Rows.map Grid.ofRows
private theorem box26376_14_gram34_run64_eq : (box26376_14_gram34_run32.bind (run row26376Orientation.signs 3 0x706276a1a671)) = box26376_14_gram34_run64 := by decide +kernel

private theorem box26376_14_gram34_run : box26376_14_gram33_left.bind (run row26376Orientation.signs 67 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba83904375a9a6b8a3b893b8a1b5b9a598a5a9b398b385b3ba83ba53804398b185b1a3b8a39563b49864a9b396b386b384b381b3ba83ba53b953854354b163b153b1b431) = box26376_14_gram34_run64 :=
  run_from_eq row26376Orientation.signs 32 35 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba83904375a9a6b8a3b893b8a1b5b9a598a5a9b398b385b3ba83ba53804398b185b1a3b8a39563b49864a9b396b386b384b381b3ba83ba53b953854354b163b153b1b431 box26376_14_gram34_run0_eq (run_from_eq row26376Orientation.signs 32 3 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba839043 box26376_14_gram34_run32_eq (box26376_14_gram34_run64_eq))

def box26376_14_gram34 : Tree 12 := .close 67 0x706276a1a6717180762071987098a1b5609498b396b3706287a176a1a6519041603187b971b9b7a9a9b893b8b798b9a591a571a5b79561946094a9b398b3a6b396b3ba83904375a9a6b8a3b893b8a1b5b9a598a5a9b398b385b3ba83ba53804398b185b1a3b8a39563b49864a9b396b386b384b381b3ba83ba53b953854354b163b153b1b431
private theorem box26376_14_gram34_checked : box26376_14_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram34_run (by decide +kernel)

private def box26376_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram33_right.bind (run row26376Orientation.signs 32 0xa2818261862182902130321032b921a892a7a297b261a26182619280218092a7a297a6818261a9b8a6b892a782b6a1b598a5619498b396b386b385b3ba53b95381438043a9b198b186b185b1ba81a65121b09840a39593b463b490b4a9b398b384b391b381b380b3ba83b953854354b153b1b431b031))).map Grid.toRows)
private def box26376_14_gram35_run0 : Option (Grid 12) := box26376_14_gram35_run0Rows.map Grid.ofRows
private theorem box26376_14_gram35_run0_eq : (box26376_14_gram33_right.bind (run row26376Orientation.signs 32 0xa2818261862182902130321032b921a892a7a297b261a26182619280218092a7a297a6818261a9b8a6b892a782b6a1b598a5619498b396b386b385b3ba53b95381438043a9b198b186b185b1ba81a65121b09840a39593b463b490b4a9b398b384b391b381b380b3ba83b953854354b153b1b431b031)) = box26376_14_gram35_run0 := by decide +kernel

private def box26376_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram35_run0.bind (run row26376Orientation.signs 27 0xa2818261862182902130321032b921a892a7a297b261a26182619280218092a7a297a6818261a9b8a6b892a782b6a1b598a5619498b3))).map Grid.toRows)
private def box26376_14_gram35_run32 : Option (Grid 12) := box26376_14_gram35_run32Rows.map Grid.ofRows
private theorem box26376_14_gram35_run32_eq : (box26376_14_gram35_run0.bind (run row26376Orientation.signs 27 0xa2818261862182902130321032b921a892a7a297b261a26182619280218092a7a297a6818261a9b8a6b892a782b6a1b598a5619498b3)) = box26376_14_gram35_run32 := by decide +kernel

private theorem box26376_14_gram35_run : box26376_14_gram33_right.bind (run row26376Orientation.signs 59 0xa2818261862182902130321032b921a892a7a297b261a26182619280218092a7a297a6818261a9b8a6b892a782b6a1b598a5619498b396b386b385b3ba53b95381438043a9b198b186b185b1ba81a65121b09840a39593b463b490b4a9b398b384b391b381b380b3ba83b953854354b153b1b431b031) = box26376_14_gram35_run32 :=
  run_from_eq row26376Orientation.signs 32 27 0xa2818261862182902130321032b921a892a7a297b261a26182619280218092a7a297a6818261a9b8a6b892a782b6a1b598a5619498b396b386b385b3ba53b95381438043a9b198b186b185b1ba81a65121b09840a39593b463b490b4a9b398b384b391b381b380b3ba83b953854354b153b1b431b031 box26376_14_gram35_run0_eq (box26376_14_gram35_run32_eq)

def box26376_14_gram35 : Tree 12 := .close 59 0xa2818261862182902130321032b921a892a7a297b261a26182619280218092a7a297a6818261a9b8a6b892a782b6a1b598a5619498b396b386b385b3ba53b95381438043a9b198b186b185b1ba81a65121b09840a39593b463b490b4a9b398b384b391b381b380b3ba83b953854354b153b1b431b031
private theorem box26376_14_gram35_checked : box26376_14_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram35_run (by decide +kernel)

def box26376_14_gram33 : Tree 12 := .split 11 0x9041a3b8a39563b484b391b3a9b153b1ba81ba51b431 3 11 (-57104353171212) box26376_14_gram34 box26376_14_gram35
private theorem box26376_14_gram33_checked : box26376_14_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram33_run box26376_14_gram33_left_eq box26376_14_gram33_right_eq box26376_14_gram34_checked box26376_14_gram35_checked

private def box26376_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram32_right.bind (run row26376Orientation.signs 13 0xa395a9b1ba8181435261a3b861b584b391b3b95353b1ba81b431))).map Grid.toRows)
private def box26376_14_gram36_run0 : Option (Grid 12) := box26376_14_gram36_run0Rows.map Grid.ofRows
private theorem box26376_14_gram36_run0_eq : (box26376_14_gram32_right.bind (run row26376Orientation.signs 13 0xa395a9b1ba8181435261a3b861b584b391b3b95353b1ba81b431)) = box26376_14_gram36_run0 := by decide +kernel

private theorem box26376_14_gram36_run : box26376_14_gram32_right.bind (run row26376Orientation.signs 13 0xa395a9b1ba8181435261a3b861b584b391b3b95353b1ba81b431) = box26376_14_gram36_run0 :=
  box26376_14_gram36_run0_eq

private def box26376_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram36_run0 0 0 3 11 (-57104353171212) false).map Grid.toRows)
private def box26376_14_gram36_left : Option (Grid 12) := box26376_14_gram36_leftRows.map Grid.ofRows
private theorem box26376_14_gram36_left_eq : splitChild? row26376Orientation.signs box26376_14_gram36_run0 0 0 3 11 (-57104353171212) false = box26376_14_gram36_left := by decide +kernel

private def box26376_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram36_run0 0 0 3 11 (-57104353171212) true).map Grid.toRows)
private def box26376_14_gram36_right : Option (Grid 12) := box26376_14_gram36_rightRows.map Grid.ofRows
private theorem box26376_14_gram36_right_eq : splitChild? row26376Orientation.signs box26376_14_gram36_run0 0 0 3 11 (-57104353171212) true = box26376_14_gram36_right := by decide +kernel

private def box26376_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram36_left.bind (run row26376Orientation.signs 32 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b3a4b3ba83a083ba5385b19841804152b085baa3b892a7a395a9b398b384b381b3ba83ba5353b150b1b431b031))).map Grid.toRows)
private def box26376_14_gram37_run0 : Option (Grid 12) := box26376_14_gram37_run0Rows.map Grid.ofRows
private theorem box26376_14_gram37_run0_eq : (box26376_14_gram36_left.bind (run row26376Orientation.signs 32 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b3a4b3ba83a083ba5385b19841804152b085baa3b892a7a395a9b398b384b381b3ba83ba5353b150b1b431b031)) = box26376_14_gram37_run0 := by decide +kernel

private def box26376_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram37_run0.bind (run row26376Orientation.signs 32 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8))).map Grid.toRows)
private def box26376_14_gram37_run32 : Option (Grid 12) := box26376_14_gram37_run32Rows.map Grid.ofRows
private theorem box26376_14_gram37_run32_eq : (box26376_14_gram37_run0.bind (run row26376Orientation.signs 32 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8)) = box26376_14_gram37_run32 := by decide +kernel

private def box26376_14_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram37_run32.bind (run row26376Orientation.signs 1 0x5293))).map Grid.toRows)
private def box26376_14_gram37_run64 : Option (Grid 12) := box26376_14_gram37_run64Rows.map Grid.ofRows
private theorem box26376_14_gram37_run64_eq : (box26376_14_gram37_run32.bind (run row26376Orientation.signs 1 0x5293)) = box26376_14_gram37_run64 := by decide +kernel

private theorem box26376_14_gram37_run : box26376_14_gram36_left.bind (run row26376Orientation.signs 65 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b3a4b3ba83a083ba5385b19841804152b085baa3b892a7a395a9b398b384b381b3ba83ba5353b150b1b431b031) = box26376_14_gram37_run64 :=
  run_from_eq row26376Orientation.signs 32 33 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b3a4b3ba83a083ba5385b19841804152b085baa3b892a7a395a9b398b384b381b3ba83ba5353b150b1b431b031 box26376_14_gram37_run0_eq (run_from_eq row26376Orientation.signs 32 1 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8 box26376_14_gram37_run32_eq (box26376_14_gram37_run64_eq))

private def box26376_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram37_run64 0 0 1 11 (106561990302492) false).map Grid.toRows)
private def box26376_14_gram37_left : Option (Grid 12) := box26376_14_gram37_leftRows.map Grid.ofRows
private theorem box26376_14_gram37_left_eq : splitChild? row26376Orientation.signs box26376_14_gram37_run64 0 0 1 11 (106561990302492) false = box26376_14_gram37_left := by decide +kernel

private def box26376_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram37_run64 0 0 1 11 (106561990302492) true).map Grid.toRows)
private def box26376_14_gram37_right : Option (Grid 12) := box26376_14_gram37_rightRows.map Grid.ofRows
private theorem box26376_14_gram37_right_eq : splitChild? row26376Orientation.signs box26376_14_gram37_run64 0 0 1 11 (106561990302492) true = box26376_14_gram37_right := by decide +kernel

private def box26376_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram37_left.bind (run row26376Orientation.signs 32 0x765276a1718052605230762075a9a9b8709832b6a1b5b9a598a5609498b3a6b396b365b3b2935293ba83ba53905390438043706285b187a176a15261605171b021b03250b7a9a6b893b8b79871987098a1b5b9a598a5a39563b460b485b384b381b380b35293a953a653905386b165b163b153b150b1b431b0313250))).map Grid.toRows)
private def box26376_14_gram38_run0 : Option (Grid 12) := box26376_14_gram38_run0Rows.map Grid.ofRows
private theorem box26376_14_gram38_run0_eq : (box26376_14_gram37_left.bind (run row26376Orientation.signs 32 0x765276a1718052605230762075a9a9b8709832b6a1b5b9a598a5609498b3a6b396b365b3b2935293ba83ba53905390438043706285b187a176a15261605171b021b03250b7a9a6b893b8b79871987098a1b5b9a598a5a39563b460b485b384b381b380b35293a953a653905386b165b163b153b150b1b431b0313250)) = box26376_14_gram38_run0 := by decide +kernel

private def box26376_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram38_run0.bind (run row26376Orientation.signs 30 0x765276a1718052605230762075a9a9b8709832b6a1b5b9a598a5609498b3a6b396b365b3b2935293ba83ba53905390438043706285b187a176a15261))).map Grid.toRows)
private def box26376_14_gram38_run32 : Option (Grid 12) := box26376_14_gram38_run32Rows.map Grid.ofRows
private theorem box26376_14_gram38_run32_eq : (box26376_14_gram38_run0.bind (run row26376Orientation.signs 30 0x765276a1718052605230762075a9a9b8709832b6a1b5b9a598a5609498b3a6b396b365b3b2935293ba83ba53905390438043706285b187a176a15261)) = box26376_14_gram38_run32 := by decide +kernel

private theorem box26376_14_gram38_run : box26376_14_gram37_left.bind (run row26376Orientation.signs 62 0x765276a1718052605230762075a9a9b8709832b6a1b5b9a598a5609498b3a6b396b365b3b2935293ba83ba53905390438043706285b187a176a15261605171b021b03250b7a9a6b893b8b79871987098a1b5b9a598a5a39563b460b485b384b381b380b35293a953a653905386b165b163b153b150b1b431b0313250) = box26376_14_gram38_run32 :=
  run_from_eq row26376Orientation.signs 32 30 0x765276a1718052605230762075a9a9b8709832b6a1b5b9a598a5609498b3a6b396b365b3b2935293ba83ba53905390438043706285b187a176a15261605171b021b03250b7a9a6b893b8b79871987098a1b5b9a598a5a39563b460b485b384b381b380b35293a953a653905386b165b163b153b150b1b431b0313250 box26376_14_gram38_run0_eq (box26376_14_gram38_run32_eq)

def box26376_14_gram38 : Tree 12 := .close 62 0x765276a1718052605230762075a9a9b8709832b6a1b5b9a598a5609498b3a6b396b365b3b2935293ba83ba53905390438043706285b187a176a15261605171b021b03250b7a9a6b893b8b79871987098a1b5b9a598a5a39563b460b485b384b381b380b35293a953a653905386b165b163b153b150b1b431b0313250
private theorem box26376_14_gram38_checked : box26376_14_gram38.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram38_run (by decide +kernel)

private def box26376_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram37_right.bind (run row26376Orientation.signs 32 0x706276a171987098a6b5a1b5609498b396b38093ba83ba53a653905391439043804365b187a193b87198a1b561b598a5a39593b463b485b381b3905385b163b153b150b1b431b031))).map Grid.toRows)
private def box26376_14_gram39_run0 : Option (Grid 12) := box26376_14_gram39_run0Rows.map Grid.ofRows
private theorem box26376_14_gram39_run0_eq : (box26376_14_gram37_right.bind (run row26376Orientation.signs 32 0x706276a171987098a6b5a1b5609498b396b38093ba83ba53a653905391439043804365b187a193b87198a1b561b598a5a39593b463b485b381b3905385b163b153b150b1b431b031)) = box26376_14_gram39_run0 := by decide +kernel

private def box26376_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram39_run0.bind (run row26376Orientation.signs 4 0x706276a171987098))).map Grid.toRows)
private def box26376_14_gram39_run32 : Option (Grid 12) := box26376_14_gram39_run32Rows.map Grid.ofRows
private theorem box26376_14_gram39_run32_eq : (box26376_14_gram39_run0.bind (run row26376Orientation.signs 4 0x706276a171987098)) = box26376_14_gram39_run32 := by decide +kernel

private theorem box26376_14_gram39_run : box26376_14_gram37_right.bind (run row26376Orientation.signs 36 0x706276a171987098a6b5a1b5609498b396b38093ba83ba53a653905391439043804365b187a193b87198a1b561b598a5a39593b463b485b381b3905385b163b153b150b1b431b031) = box26376_14_gram39_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x706276a171987098a6b5a1b5609498b396b38093ba83ba53a653905391439043804365b187a193b87198a1b561b598a5a39593b463b485b381b3905385b163b153b150b1b431b031 box26376_14_gram39_run0_eq (box26376_14_gram39_run32_eq)

def box26376_14_gram39 : Tree 12 := .close 36 0x706276a171987098a6b5a1b5609498b396b38093ba83ba53a653905391439043804365b187a193b87198a1b561b598a5a39593b463b485b381b3905385b163b153b150b1b431b031
private theorem box26376_14_gram39_checked : box26376_14_gram39.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram39_run (by decide +kernel)

def box26376_14_gram37 : Tree 12 := .split 65 0x5293325092a7a297529332505293325092a7a2975293325087b9b7a9a9b8a3b898b35293ba83ba5332a092a7a297b9a591a571a5b795a395a0b1a041a4b975a9a9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b3a4b3ba83a083ba5385b19841804152b085baa3b892a7a395a9b398b384b381b3ba83ba5353b150b1b431b031 1 11 (106561990302492) box26376_14_gram38 box26376_14_gram39
private theorem box26376_14_gram37_checked : box26376_14_gram37.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram37_run box26376_14_gram37_left_eq box26376_14_gram37_right_eq box26376_14_gram38_checked box26376_14_gram39_checked

private def box26376_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram36_right.bind (run row26376Orientation.signs 28 0x92a7a2973210a9b8a3b898a598b3ba5398b185b152b09840a39563b4a9b398b384b381b380b3ba83b9539053854354b153b150b1b431b031))).map Grid.toRows)
private def box26376_14_gram40_run0 : Option (Grid 12) := box26376_14_gram40_run0Rows.map Grid.ofRows
private theorem box26376_14_gram40_run0_eq : (box26376_14_gram36_right.bind (run row26376Orientation.signs 28 0x92a7a2973210a9b8a3b898a598b3ba5398b185b152b09840a39563b4a9b398b384b381b380b3ba83b9539053854354b153b150b1b431b031)) = box26376_14_gram40_run0 := by decide +kernel

private theorem box26376_14_gram40_run : box26376_14_gram36_right.bind (run row26376Orientation.signs 28 0x92a7a2973210a9b8a3b898a598b3ba5398b185b152b09840a39563b4a9b398b384b381b380b3ba83b9539053854354b153b150b1b431b031) = box26376_14_gram40_run0 :=
  box26376_14_gram40_run0_eq

private def box26376_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram40_run0 0 0 1 11 (106561990302492) false).map Grid.toRows)
private def box26376_14_gram40_left : Option (Grid 12) := box26376_14_gram40_leftRows.map Grid.ofRows
private theorem box26376_14_gram40_left_eq : splitChild? row26376Orientation.signs box26376_14_gram40_run0 0 0 1 11 (106561990302492) false = box26376_14_gram40_left := by decide +kernel

private def box26376_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram40_run0 0 0 1 11 (106561990302492) true).map Grid.toRows)
private def box26376_14_gram40_right : Option (Grid 12) := box26376_14_gram40_rightRows.map Grid.ofRows
private theorem box26376_14_gram40_right_eq : splitChild? row26376Orientation.signs box26376_14_gram40_run0 0 0 1 11 (106561990302492) true = box26376_14_gram40_right := by decide +kernel

private def box26376_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram40_left.bind (run row26376Orientation.signs 27 0xa062a0b1a681a2818261a62121b08290a297a0b586b3804386b192b1ba81b261603121b063b484b391b381b3b953a65353b1b431b031))).map Grid.toRows)
private def box26376_14_gram41_run0 : Option (Grid 12) := box26376_14_gram41_run0Rows.map Grid.ofRows
private theorem box26376_14_gram41_run0_eq : (box26376_14_gram40_left.bind (run row26376Orientation.signs 27 0xa062a0b1a681a2818261a62121b08290a297a0b586b3804386b192b1ba81b261603121b063b484b391b381b3b953a65353b1b431b031)) = box26376_14_gram41_run0 := by decide +kernel

private theorem box26376_14_gram41_run : box26376_14_gram40_left.bind (run row26376Orientation.signs 27 0xa062a0b1a681a2818261a62121b08290a297a0b586b3804386b192b1ba81b261603121b063b484b391b381b3b953a65353b1b431b031) = box26376_14_gram41_run0 :=
  box26376_14_gram41_run0_eq

def box26376_14_gram41 : Tree 12 := .close 27 0xa062a0b1a681a2818261a62121b08290a297a0b586b3804386b192b1ba81b261603121b063b484b391b381b3b953a65353b1b431b031
private theorem box26376_14_gram41_checked : box26376_14_gram41.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram41_run (by decide +kernel)

private def box26376_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram40_right.bind (run row26376Orientation.signs 29 0xa062a261a62121b0a6b8a297a0b586b3ba83ba53925386b1b2615261603121b03250a9b861b598a5a39563b485b365b363b153b150b1b431b031))).map Grid.toRows)
private def box26376_14_gram42_run0 : Option (Grid 12) := box26376_14_gram42_run0Rows.map Grid.ofRows
private theorem box26376_14_gram42_run0_eq : (box26376_14_gram40_right.bind (run row26376Orientation.signs 29 0xa062a261a62121b0a6b8a297a0b586b3ba83ba53925386b1b2615261603121b03250a9b861b598a5a39563b485b365b363b153b150b1b431b031)) = box26376_14_gram42_run0 := by decide +kernel

private theorem box26376_14_gram42_run : box26376_14_gram40_right.bind (run row26376Orientation.signs 29 0xa062a261a62121b0a6b8a297a0b586b3ba83ba53925386b1b2615261603121b03250a9b861b598a5a39563b485b365b363b153b150b1b431b031) = box26376_14_gram42_run0 :=
  box26376_14_gram42_run0_eq

def box26376_14_gram42 : Tree 12 := .close 29 0xa062a261a62121b0a6b8a297a0b586b3ba83ba53925386b1b2615261603121b03250a9b861b598a5a39563b485b365b363b153b150b1b431b031
private theorem box26376_14_gram42_checked : box26376_14_gram42.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram42_run (by decide +kernel)

def box26376_14_gram40 : Tree 12 := .split 28 0x92a7a2973210a9b8a3b898a598b3ba5398b185b152b09840a39563b4a9b398b384b381b380b3ba83b9539053854354b153b150b1b431b031 1 11 (106561990302492) box26376_14_gram41 box26376_14_gram42
private theorem box26376_14_gram40_checked : box26376_14_gram40.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram40_run box26376_14_gram40_left_eq box26376_14_gram40_right_eq box26376_14_gram41_checked box26376_14_gram42_checked

def box26376_14_gram36 : Tree 12 := .split 13 0xa395a9b1ba8181435261a3b861b584b391b3b95353b1ba81b431 3 11 (-57104353171212) box26376_14_gram37 box26376_14_gram40
private theorem box26376_14_gram36_checked : box26376_14_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram36_run box26376_14_gram36_left_eq box26376_14_gram36_right_eq box26376_14_gram37_checked box26376_14_gram40_checked

def box26376_14_gram32 : Tree 12 := .split 1 0x63b1 1 11 (100410828492464) box26376_14_gram33 box26376_14_gram36
private theorem box26376_14_gram32_checked : box26376_14_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram32_run box26376_14_gram32_left_eq box26376_14_gram32_right_eq box26376_14_gram33_checked box26376_14_gram36_checked

private theorem box26376_14_gram43_run : box26376_14_gram31_right.bind (run row26376Orientation.signs 0 0x0) = box26376_14_gram31_right :=
  run_from_zero row26376Orientation.signs 0 box26376_14_gram31_right

private def box26376_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram31_right 0 0 1 11 (100410828492464) false).map Grid.toRows)
private def box26376_14_gram43_left : Option (Grid 12) := box26376_14_gram43_leftRows.map Grid.ofRows
private theorem box26376_14_gram43_left_eq : splitChild? row26376Orientation.signs box26376_14_gram31_right 0 0 1 11 (100410828492464) false = box26376_14_gram43_left := by decide +kernel

private def box26376_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram31_right 0 0 1 11 (100410828492464) true).map Grid.toRows)
private def box26376_14_gram43_right : Option (Grid 12) := box26376_14_gram43_rightRows.map Grid.ofRows
private theorem box26376_14_gram43_right_eq : splitChild? row26376Orientation.signs box26376_14_gram31_right 0 0 1 11 (100410828492464) true = box26376_14_gram43_right := by decide +kernel

private def box26376_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram43_left.bind (run row26376Orientation.signs 4 0x321021b0b210b031))).map Grid.toRows)
private def box26376_14_gram44_run0 : Option (Grid 12) := box26376_14_gram44_run0Rows.map Grid.ofRows
private theorem box26376_14_gram44_run0_eq : (box26376_14_gram43_left.bind (run row26376Orientation.signs 4 0x321021b0b210b031)) = box26376_14_gram44_run0 := by decide +kernel

private theorem box26376_14_gram44_run : box26376_14_gram43_left.bind (run row26376Orientation.signs 4 0x321021b0b210b031) = box26376_14_gram44_run0 :=
  box26376_14_gram44_run0_eq

private def box26376_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram44_run0 0 0 3 11 (-38220359229544) false).map Grid.toRows)
private def box26376_14_gram44_left : Option (Grid 12) := box26376_14_gram44_leftRows.map Grid.ofRows
private theorem box26376_14_gram44_left_eq : splitChild? row26376Orientation.signs box26376_14_gram44_run0 0 0 3 11 (-38220359229544) false = box26376_14_gram44_left := by decide +kernel

private def box26376_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram44_run0 0 0 3 11 (-38220359229544) true).map Grid.toRows)
private def box26376_14_gram44_right : Option (Grid 12) := box26376_14_gram44_rightRows.map Grid.ofRows
private theorem box26376_14_gram44_right_eq : splitChild? row26376Orientation.signs box26376_14_gram44_run0 0 0 3 11 (-38220359229544) true = box26376_14_gram44_right := by decide +kernel

private def box26376_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram44_left.bind (run row26376Orientation.signs 32 0xb06460a2a062a0b1a681a081ba61a2616031a62121303210a6b8a297a1b5a0b5619496b386b3b9538043a9b1ba819230213032b693b463b490b484b391b381b353b150b1b431b031))).map Grid.toRows)
private def box26376_14_gram45_run0 : Option (Grid 12) := box26376_14_gram45_run0Rows.map Grid.ofRows
private theorem box26376_14_gram45_run0_eq : (box26376_14_gram44_left.bind (run row26376Orientation.signs 32 0xb06460a2a062a0b1a681a081ba61a2616031a62121303210a6b8a297a1b5a0b5619496b386b3b9538043a9b1ba819230213032b693b463b490b484b391b381b353b150b1b431b031)) = box26376_14_gram45_run0 := by decide +kernel

private def box26376_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram45_run0.bind (run row26376Orientation.signs 4 0xb06460a2a062a0b1))).map Grid.toRows)
private def box26376_14_gram45_run32 : Option (Grid 12) := box26376_14_gram45_run32Rows.map Grid.ofRows
private theorem box26376_14_gram45_run32_eq : (box26376_14_gram45_run0.bind (run row26376Orientation.signs 4 0xb06460a2a062a0b1)) = box26376_14_gram45_run32 := by decide +kernel

private theorem box26376_14_gram45_run : box26376_14_gram44_left.bind (run row26376Orientation.signs 36 0xb06460a2a062a0b1a681a081ba61a2616031a62121303210a6b8a297a1b5a0b5619496b386b3b9538043a9b1ba819230213032b693b463b490b484b391b381b353b150b1b431b031) = box26376_14_gram45_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0xb06460a2a062a0b1a681a081ba61a2616031a62121303210a6b8a297a1b5a0b5619496b386b3b9538043a9b1ba819230213032b693b463b490b484b391b381b353b150b1b431b031 box26376_14_gram45_run0_eq (box26376_14_gram45_run32_eq)

def box26376_14_gram45 : Tree 12 := .close 36 0xb06460a2a062a0b1a681a081ba61a2616031a62121303210a6b8a297a1b5a0b5619496b386b3b9538043a9b1ba819230213032b693b463b490b484b391b381b353b150b1b431b031
private theorem box26376_14_gram45_checked : box26376_14_gram45.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram45_run (by decide +kernel)

private def box26376_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram44_right.bind (run row26376Orientation.signs 32 0xa972a9b1a281ba2182a0b2409240824021404230321092a7a29782b642b632b6a0b586b38043a9b1ba81a081b261914092302130b21032b6a0b563b490b484b391b381b380b350b1b431b031))).map Grid.toRows)
private def box26376_14_gram46_run0 : Option (Grid 12) := box26376_14_gram46_run0Rows.map Grid.ofRows
private theorem box26376_14_gram46_run0_eq : (box26376_14_gram44_right.bind (run row26376Orientation.signs 32 0xa972a9b1a281ba2182a0b2409240824021404230321092a7a29782b642b632b6a0b586b38043a9b1ba81a081b261914092302130b21032b6a0b563b490b484b391b381b380b350b1b431b031)) = box26376_14_gram46_run0 := by decide +kernel

private def box26376_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram46_run0.bind (run row26376Orientation.signs 6 0xa972a9b1a281ba2182a0b240))).map Grid.toRows)
private def box26376_14_gram46_run32 : Option (Grid 12) := box26376_14_gram46_run32Rows.map Grid.ofRows
private theorem box26376_14_gram46_run32_eq : (box26376_14_gram46_run0.bind (run row26376Orientation.signs 6 0xa972a9b1a281ba2182a0b240)) = box26376_14_gram46_run32 := by decide +kernel

private theorem box26376_14_gram46_run : box26376_14_gram44_right.bind (run row26376Orientation.signs 38 0xa972a9b1a281ba2182a0b2409240824021404230321092a7a29782b642b632b6a0b586b38043a9b1ba81a081b261914092302130b21032b6a0b563b490b484b391b381b380b350b1b431b031) = box26376_14_gram46_run32 :=
  run_from_eq row26376Orientation.signs 32 6 0xa972a9b1a281ba2182a0b2409240824021404230321092a7a29782b642b632b6a0b586b38043a9b1ba81a081b261914092302130b21032b6a0b563b490b484b391b381b380b350b1b431b031 box26376_14_gram46_run0_eq (box26376_14_gram46_run32_eq)

def box26376_14_gram46 : Tree 12 := .close 38 0xa972a9b1a281ba2182a0b2409240824021404230321092a7a29782b642b632b6a0b586b38043a9b1ba81a081b261914092302130b21032b6a0b563b490b484b391b381b380b350b1b431b031
private theorem box26376_14_gram46_checked : box26376_14_gram46.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram46_run (by decide +kernel)

def box26376_14_gram44 : Tree 12 := .split 4 0x321021b0b210b031 3 11 (-38220359229544) box26376_14_gram45 box26376_14_gram46
private theorem box26376_14_gram44_checked : box26376_14_gram44.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram44_run box26376_14_gram44_left_eq box26376_14_gram44_right_eq box26376_14_gram45_checked box26376_14_gram46_checked

private def box26376_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram43_right.bind (run row26376Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box26376_14_gram47_run0 : Option (Grid 12) := box26376_14_gram47_run0Rows.map Grid.ofRows
private theorem box26376_14_gram47_run0_eq : (box26376_14_gram43_right.bind (run row26376Orientation.signs 1 0x61b5)) = box26376_14_gram47_run0 := by decide +kernel

private theorem box26376_14_gram47_run : box26376_14_gram43_right.bind (run row26376Orientation.signs 1 0x61b5) = box26376_14_gram47_run0 :=
  box26376_14_gram47_run0_eq

private def box26376_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram47_run0 0 0 3 11 (-38220359229544) false).map Grid.toRows)
private def box26376_14_gram47_left : Option (Grid 12) := box26376_14_gram47_leftRows.map Grid.ofRows
private theorem box26376_14_gram47_left_eq : splitChild? row26376Orientation.signs box26376_14_gram47_run0 0 0 3 11 (-38220359229544) false = box26376_14_gram47_left := by decide +kernel

private def box26376_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram47_run0 0 0 3 11 (-38220359229544) true).map Grid.toRows)
private def box26376_14_gram47_right : Option (Grid 12) := box26376_14_gram47_rightRows.map Grid.ofRows
private theorem box26376_14_gram47_right_eq : splitChild? row26376Orientation.signs box26376_14_gram47_run0 0 0 3 11 (-38220359229544) true = box26376_14_gram47_right := by decide +kernel

private def box26376_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram47_left.bind (run row26376Orientation.signs 32 0xa2979253b26121b03210b26121b0b261526121b0b26121b0b26121b0b26121b082b3b26121b0a9b1b26121b085b1ba81b26121b09840321065b3854381438043b26121b063b490b498b384b354b391b363b153b1b431b031))).map Grid.toRows)
private def box26376_14_gram48_run0 : Option (Grid 12) := box26376_14_gram48_run0Rows.map Grid.ofRows
private theorem box26376_14_gram48_run0_eq : (box26376_14_gram47_left.bind (run row26376Orientation.signs 32 0xa2979253b26121b03210b26121b0b261526121b0b26121b0b26121b0b26121b082b3b26121b0a9b1b26121b085b1ba81b26121b09840321065b3854381438043b26121b063b490b498b384b354b391b363b153b1b431b031)) = box26376_14_gram48_run0 := by decide +kernel

private def box26376_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram48_run0.bind (run row26376Orientation.signs 12 0xa2979253b26121b03210b26121b0b261526121b0b26121b0))).map Grid.toRows)
private def box26376_14_gram48_run32 : Option (Grid 12) := box26376_14_gram48_run32Rows.map Grid.ofRows
private theorem box26376_14_gram48_run32_eq : (box26376_14_gram48_run0.bind (run row26376Orientation.signs 12 0xa2979253b26121b03210b26121b0b261526121b0b26121b0)) = box26376_14_gram48_run32 := by decide +kernel

private theorem box26376_14_gram48_run : box26376_14_gram47_left.bind (run row26376Orientation.signs 44 0xa2979253b26121b03210b26121b0b261526121b0b26121b0b26121b0b26121b082b3b26121b0a9b1b26121b085b1ba81b26121b09840321065b3854381438043b26121b063b490b498b384b354b391b363b153b1b431b031) = box26376_14_gram48_run32 :=
  run_from_eq row26376Orientation.signs 32 12 0xa2979253b26121b03210b26121b0b261526121b0b26121b0b26121b0b26121b082b3b26121b0a9b1b26121b085b1ba81b26121b09840321065b3854381438043b26121b063b490b498b384b354b391b363b153b1b431b031 box26376_14_gram48_run0_eq (box26376_14_gram48_run32_eq)

private def box26376_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram48_run32 0 0 1 11 (106561990302492) false).map Grid.toRows)
private def box26376_14_gram48_left : Option (Grid 12) := box26376_14_gram48_leftRows.map Grid.ofRows
private theorem box26376_14_gram48_left_eq : splitChild? row26376Orientation.signs box26376_14_gram48_run32 0 0 1 11 (106561990302492) false = box26376_14_gram48_left := by decide +kernel

private def box26376_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram48_run32 0 0 1 11 (106561990302492) true).map Grid.toRows)
private def box26376_14_gram48_right : Option (Grid 12) := box26376_14_gram48_rightRows.map Grid.ofRows
private theorem box26376_14_gram48_right_eq : splitChild? row26376Orientation.signs box26376_14_gram48_run32 0 0 1 11 (106561990302492) true = box26376_14_gram48_right := by decide +kernel

private def box26376_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram48_left.bind (run row26376Orientation.signs 32 0x209892a782b698a586b38043a97292b1b2a182a1a281b261826121b082a092a7a29782b6a1b5a0b5a98563b498b385b384b391b3b95392539053a9b198b186b153b152b150b1ba81b261b431b03121b0))).map Grid.toRows)
private def box26376_14_gram49_run0 : Option (Grid 12) := box26376_14_gram49_run0Rows.map Grid.ofRows
private theorem box26376_14_gram49_run0_eq : (box26376_14_gram48_left.bind (run row26376Orientation.signs 32 0x209892a782b698a586b38043a97292b1b2a182a1a281b261826121b082a092a7a29782b6a1b5a0b5a98563b498b385b384b391b3b95392539053a9b198b186b153b152b150b1ba81b261b431b03121b0)) = box26376_14_gram49_run0 := by decide +kernel

private def box26376_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram49_run0.bind (run row26376Orientation.signs 8 0x209892a782b698a586b38043a97292b1))).map Grid.toRows)
private def box26376_14_gram49_run32 : Option (Grid 12) := box26376_14_gram49_run32Rows.map Grid.ofRows
private theorem box26376_14_gram49_run32_eq : (box26376_14_gram49_run0.bind (run row26376Orientation.signs 8 0x209892a782b698a586b38043a97292b1)) = box26376_14_gram49_run32 := by decide +kernel

private theorem box26376_14_gram49_run : box26376_14_gram48_left.bind (run row26376Orientation.signs 40 0x209892a782b698a586b38043a97292b1b2a182a1a281b261826121b082a092a7a29782b6a1b5a0b5a98563b498b385b384b391b3b95392539053a9b198b186b153b152b150b1ba81b261b431b03121b0) = box26376_14_gram49_run32 :=
  run_from_eq row26376Orientation.signs 32 8 0x209892a782b698a586b38043a97292b1b2a182a1a281b261826121b082a092a7a29782b6a1b5a0b5a98563b498b385b384b391b3b95392539053a9b198b186b153b152b150b1ba81b261b431b03121b0 box26376_14_gram49_run0_eq (box26376_14_gram49_run32_eq)

def box26376_14_gram49 : Tree 12 := .close 40 0x209892a782b698a586b38043a97292b1b2a182a1a281b261826121b082a092a7a29782b6a1b5a0b5a98563b498b385b384b391b3b95392539053a9b198b186b153b152b150b1ba81b261b431b03121b0
private theorem box26376_14_gram49_checked : box26376_14_gram49.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram49_run (by decide +kernel)

private def box26376_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram48_right.bind (run row26376Orientation.signs 32 0x935232909230523032b952a892a7a29782b686b3b95392539053a9b152b182a1ba81a281b261826121b0a29732b6a1b561b593b463b490b486b385b391b381b3b9539253a9b186b163b153b152b150b182a1b261b431b03121b03210))).map Grid.toRows)
private def box26376_14_gram50_run0 : Option (Grid 12) := box26376_14_gram50_run0Rows.map Grid.ofRows
private theorem box26376_14_gram50_run0_eq : (box26376_14_gram48_right.bind (run row26376Orientation.signs 32 0x935232909230523032b952a892a7a29782b686b3b95392539053a9b152b182a1ba81a281b261826121b0a29732b6a1b561b593b463b490b486b385b391b381b3b9539253a9b186b163b153b152b150b182a1b261b431b03121b03210)) = box26376_14_gram50_run0 := by decide +kernel

private def box26376_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram50_run0.bind (run row26376Orientation.signs 14 0x935232909230523032b952a892a7a29782b686b3b95392539053a9b1))).map Grid.toRows)
private def box26376_14_gram50_run32 : Option (Grid 12) := box26376_14_gram50_run32Rows.map Grid.ofRows
private theorem box26376_14_gram50_run32_eq : (box26376_14_gram50_run0.bind (run row26376Orientation.signs 14 0x935232909230523032b952a892a7a29782b686b3b95392539053a9b1)) = box26376_14_gram50_run32 := by decide +kernel

private theorem box26376_14_gram50_run : box26376_14_gram48_right.bind (run row26376Orientation.signs 46 0x935232909230523032b952a892a7a29782b686b3b95392539053a9b152b182a1ba81a281b261826121b0a29732b6a1b561b593b463b490b486b385b391b381b3b9539253a9b186b163b153b152b150b182a1b261b431b03121b03210) = box26376_14_gram50_run32 :=
  run_from_eq row26376Orientation.signs 32 14 0x935232909230523032b952a892a7a29782b686b3b95392539053a9b152b182a1ba81a281b261826121b0a29732b6a1b561b593b463b490b486b385b391b381b3b9539253a9b186b163b153b152b150b182a1b261b431b03121b03210 box26376_14_gram50_run0_eq (box26376_14_gram50_run32_eq)

def box26376_14_gram50 : Tree 12 := .close 46 0x935232909230523032b952a892a7a29782b686b3b95392539053a9b152b182a1ba81a281b261826121b0a29732b6a1b561b593b463b490b486b385b391b381b3b9539253a9b186b163b153b152b150b182a1b261b431b03121b03210
private theorem box26376_14_gram50_checked : box26376_14_gram50.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram50_run (by decide +kernel)

def box26376_14_gram48 : Tree 12 := .split 44 0xa2979253b26121b03210b26121b0b261526121b0b26121b0b26121b0b26121b082b3b26121b0a9b1b26121b085b1ba81b26121b09840321065b3854381438043b26121b063b490b498b384b354b391b363b153b1b431b031 1 11 (106561990302492) box26376_14_gram49 box26376_14_gram50
private theorem box26376_14_gram48_checked : box26376_14_gram48.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram48_run box26376_14_gram48_left_eq box26376_14_gram48_right_eq box26376_14_gram49_checked box26376_14_gram50_checked

private def box26376_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram47_right.bind (run row26376Orientation.signs 23 0xb26121b0b26121b0b26121b0b26121b0b26121b0a6b8b26121b065b391b3b953814386b193b463b484b3b431b031))).map Grid.toRows)
private def box26376_14_gram51_run0 : Option (Grid 12) := box26376_14_gram51_run0Rows.map Grid.ofRows
private theorem box26376_14_gram51_run0_eq : (box26376_14_gram47_right.bind (run row26376Orientation.signs 23 0xb26121b0b26121b0b26121b0b26121b0b26121b0a6b8b26121b065b391b3b953814386b193b463b484b3b431b031)) = box26376_14_gram51_run0 := by decide +kernel

private theorem box26376_14_gram51_run : box26376_14_gram47_right.bind (run row26376Orientation.signs 23 0xb26121b0b26121b0b26121b0b26121b0b26121b0a6b8b26121b065b391b3b953814386b193b463b484b3b431b031) = box26376_14_gram51_run0 :=
  box26376_14_gram51_run0_eq

private def box26376_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram51_run0 0 0 1 11 (106561990302492) false).map Grid.toRows)
private def box26376_14_gram51_left : Option (Grid 12) := box26376_14_gram51_leftRows.map Grid.ofRows
private theorem box26376_14_gram51_left_eq : splitChild? row26376Orientation.signs box26376_14_gram51_run0 0 0 1 11 (106561990302492) false = box26376_14_gram51_left := by decide +kernel

private def box26376_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram51_run0 0 0 1 11 (106561990302492) true).map Grid.toRows)
private def box26376_14_gram51_right : Option (Grid 12) := box26376_14_gram51_rightRows.map Grid.ofRows
private theorem box26376_14_gram51_right_eq : splitChild? row26376Orientation.signs box26376_14_gram51_run0 0 0 1 11 (106561990302492) true = box26376_14_gram51_right := by decide +kernel

private def box26376_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram51_left.bind (run row26376Orientation.signs 32 0xa2818240214042303210a29782b642b632b6a16565b3a9b192b182a1a681b2618261a62121b0b210a29763b492b391b380b3b953a9b153b1ba81b261b431b03121b0b2103210))).map Grid.toRows)
private def box26376_14_gram52_run0 : Option (Grid 12) := box26376_14_gram52_run0Rows.map Grid.ofRows
private theorem box26376_14_gram52_run0_eq : (box26376_14_gram51_left.bind (run row26376Orientation.signs 32 0xa2818240214042303210a29782b642b632b6a16565b3a9b192b182a1a681b2618261a62121b0b210a29763b492b391b380b3b953a9b153b1ba81b261b431b03121b0b2103210)) = box26376_14_gram52_run0 := by decide +kernel

private def box26376_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram52_run0.bind (run row26376Orientation.signs 3 0xa28182402140))).map Grid.toRows)
private def box26376_14_gram52_run32 : Option (Grid 12) := box26376_14_gram52_run32Rows.map Grid.ofRows
private theorem box26376_14_gram52_run32_eq : (box26376_14_gram52_run0.bind (run row26376Orientation.signs 3 0xa28182402140)) = box26376_14_gram52_run32 := by decide +kernel

private theorem box26376_14_gram52_run : box26376_14_gram51_left.bind (run row26376Orientation.signs 35 0xa2818240214042303210a29782b642b632b6a16565b3a9b192b182a1a681b2618261a62121b0b210a29763b492b391b380b3b953a9b153b1ba81b261b431b03121b0b2103210) = box26376_14_gram52_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0xa2818240214042303210a29782b642b632b6a16565b3a9b192b182a1a681b2618261a62121b0b210a29763b492b391b380b3b953a9b153b1ba81b261b431b03121b0b2103210 box26376_14_gram52_run0_eq (box26376_14_gram52_run32_eq)

def box26376_14_gram52 : Tree 12 := .close 35 0xa2818240214042303210a29782b642b632b6a16565b3a9b192b182a1a681b2618261a62121b0b210a29763b492b391b380b3b953a9b153b1ba81b261b431b03121b0b2103210
private theorem box26376_14_gram52_checked : box26376_14_gram52.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram52_run (by decide +kernel)

private def box26376_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram51_right.bind (run row26376Orientation.signs 32 0xb26121306120b210321032a821a8a29782b6a3b5a365a16592b3a972a9b192b1ba81a681a281b261a62121b03210a29782b6a16565b392b391b3b953a9b1a681b2616031a62121b0b2103210a297a1b561b593b463b491b3b9539253a9b186b163b153b152b1ba81b2615261b431b03121b03210))).map Grid.toRows)
private def box26376_14_gram53_run0 : Option (Grid 12) := box26376_14_gram53_run0Rows.map Grid.ofRows
private theorem box26376_14_gram53_run0_eq : (box26376_14_gram51_right.bind (run row26376Orientation.signs 32 0xb26121306120b210321032a821a8a29782b6a3b5a365a16592b3a972a9b192b1ba81a681a281b261a62121b03210a29782b6a16565b392b391b3b953a9b1a681b2616031a62121b0b2103210a297a1b561b593b463b491b3b9539253a9b186b163b153b152b1ba81b2615261b431b03121b03210)) = box26376_14_gram53_run0 := by decide +kernel

private def box26376_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram53_run0.bind (run row26376Orientation.signs 26 0xb26121306120b210321032a821a8a29782b6a3b5a365a16592b3a972a9b192b1ba81a681a281b261a62121b03210a29782b6a165))).map Grid.toRows)
private def box26376_14_gram53_run32 : Option (Grid 12) := box26376_14_gram53_run32Rows.map Grid.ofRows
private theorem box26376_14_gram53_run32_eq : (box26376_14_gram53_run0.bind (run row26376Orientation.signs 26 0xb26121306120b210321032a821a8a29782b6a3b5a365a16592b3a972a9b192b1ba81a681a281b261a62121b03210a29782b6a165)) = box26376_14_gram53_run32 := by decide +kernel

private theorem box26376_14_gram53_run : box26376_14_gram51_right.bind (run row26376Orientation.signs 58 0xb26121306120b210321032a821a8a29782b6a3b5a365a16592b3a972a9b192b1ba81a681a281b261a62121b03210a29782b6a16565b392b391b3b953a9b1a681b2616031a62121b0b2103210a297a1b561b593b463b491b3b9539253a9b186b163b153b152b1ba81b2615261b431b03121b03210) = box26376_14_gram53_run32 :=
  run_from_eq row26376Orientation.signs 32 26 0xb26121306120b210321032a821a8a29782b6a3b5a365a16592b3a972a9b192b1ba81a681a281b261a62121b03210a29782b6a16565b392b391b3b953a9b1a681b2616031a62121b0b2103210a297a1b561b593b463b491b3b9539253a9b186b163b153b152b1ba81b2615261b431b03121b03210 box26376_14_gram53_run0_eq (box26376_14_gram53_run32_eq)

def box26376_14_gram53 : Tree 12 := .close 58 0xb26121306120b210321032a821a8a29782b6a3b5a365a16592b3a972a9b192b1ba81a681a281b261a62121b03210a29782b6a16565b392b391b3b953a9b1a681b2616031a62121b0b2103210a297a1b561b593b463b491b3b9539253a9b186b163b153b152b1ba81b2615261b431b03121b03210
private theorem box26376_14_gram53_checked : box26376_14_gram53.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram53_run (by decide +kernel)

def box26376_14_gram51 : Tree 12 := .split 23 0xb26121b0b26121b0b26121b0b26121b0b26121b0a6b8b26121b065b391b3b953814386b193b463b484b3b431b031 1 11 (106561990302492) box26376_14_gram52 box26376_14_gram53
private theorem box26376_14_gram51_checked : box26376_14_gram51.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram51_run box26376_14_gram51_left_eq box26376_14_gram51_right_eq box26376_14_gram52_checked box26376_14_gram53_checked

def box26376_14_gram47 : Tree 12 := .split 1 0x61b5 3 11 (-38220359229544) box26376_14_gram48 box26376_14_gram51
private theorem box26376_14_gram47_checked : box26376_14_gram47.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram47_run box26376_14_gram47_left_eq box26376_14_gram47_right_eq box26376_14_gram48_checked box26376_14_gram51_checked

def box26376_14_gram43 : Tree 12 := .split 0 0x0 1 11 (100410828492464) box26376_14_gram44 box26376_14_gram47
private theorem box26376_14_gram43_checked : box26376_14_gram43.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram43_run box26376_14_gram43_left_eq box26376_14_gram43_right_eq box26376_14_gram44_checked box26376_14_gram47_checked

def box26376_14_gram31 : Tree 12 := .split 0 0x0 3 11 (-47662356200378) box26376_14_gram32 box26376_14_gram43
theorem box26376_14_gram31_checked : box26376_14_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram31_run box26376_14_gram31_left_eq box26376_14_gram31_right_eq box26376_14_gram32_checked box26376_14_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
