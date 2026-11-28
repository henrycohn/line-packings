module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram597_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_11_gram598_run0 : Option (Grid 11) := box17503_11_gram598_run0Rows.map Grid.ofRows
private theorem box17503_11_gram598_run0_eq : (box17503_11_gram597_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285)) = box17503_11_gram598_run0 := by decide +kernel

private theorem box17503_11_gram598_run : box17503_11_gram597_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285) = box17503_11_gram598_run0 :=
  box17503_11_gram598_run0_eq

private def box17503_11_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram598_run0 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram598_left : Option (Grid 11) := box17503_11_gram598_leftRows.map Grid.ofRows
private theorem box17503_11_gram598_left_eq : splitChild? row17503Orientation.signs box17503_11_gram598_run0 0 0 1 8 (54068895662763) false = box17503_11_gram598_left := by decide +kernel

private def box17503_11_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram598_run0 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram598_right : Option (Grid 11) := box17503_11_gram598_rightRows.map Grid.ofRows
private theorem box17503_11_gram598_right_eq : splitChild? row17503Orientation.signs box17503_11_gram598_run0 0 0 1 8 (54068895662763) true = box17503_11_gram598_right := by decide +kernel

private def box17503_11_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram598_left.bind (run row17503Orientation.signs 3 0x708187312180))).map Grid.toRows)
private def box17503_11_gram599_run0 : Option (Grid 11) := box17503_11_gram599_run0Rows.map Grid.ofRows
private theorem box17503_11_gram599_run0_eq : (box17503_11_gram598_left.bind (run row17503Orientation.signs 3 0x708187312180)) = box17503_11_gram599_run0 := by decide +kernel

private theorem box17503_11_gram599_run : box17503_11_gram598_left.bind (run row17503Orientation.signs 3 0x708187312180) = box17503_11_gram599_run0 :=
  box17503_11_gram599_run0_eq

private def box17503_11_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram599_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram599_left : Option (Grid 11) := box17503_11_gram599_leftRows.map Grid.ofRows
private theorem box17503_11_gram599_left_eq : splitChild? row17503Orientation.signs box17503_11_gram599_run0 0 0 1 10 (124518222493661) false = box17503_11_gram599_left := by decide +kernel

private def box17503_11_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram599_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram599_right : Option (Grid 11) := box17503_11_gram599_rightRows.map Grid.ofRows
private theorem box17503_11_gram599_right_eq : splitChild? row17503Orientation.signs box17503_11_gram599_run0 0 0 1 10 (124518222493661) true = box17503_11_gram599_right := by decide +kernel

private def box17503_11_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram599_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_11_gram600_run0 : Option (Grid 11) := box17503_11_gram600_run0Rows.map Grid.ofRows
private theorem box17503_11_gram600_run0_eq : (box17503_11_gram599_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_11_gram600_run0 := by decide +kernel

private theorem box17503_11_gram600_run : box17503_11_gram599_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_11_gram600_run0 :=
  box17503_11_gram600_run0_eq

private def box17503_11_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram600_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram600_left : Option (Grid 11) := box17503_11_gram600_leftRows.map Grid.ofRows
private theorem box17503_11_gram600_left_eq : splitChild? row17503Orientation.signs box17503_11_gram600_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram600_left := by decide +kernel

private def box17503_11_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram600_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram600_right : Option (Grid 11) := box17503_11_gram600_rightRows.map Grid.ofRows
private theorem box17503_11_gram600_right_eq : splitChild? row17503Orientation.signs box17503_11_gram600_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram600_right := by decide +kernel

private def box17503_11_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram600_left.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280218082a5a28582544281408184a04210))).map Grid.toRows)
private def box17503_11_gram601_run0 : Option (Grid 11) := box17503_11_gram601_run0Rows.map Grid.ofRows
private theorem box17503_11_gram601_run0_eq : (box17503_11_gram600_left.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280218082a5a28582544281408184a04210)) = box17503_11_gram601_run0 := by decide +kernel

private def box17503_11_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram601_run0.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280))).map Grid.toRows)
private def box17503_11_gram601_run8 : Option (Grid 11) := box17503_11_gram601_run8Rows.map Grid.ofRows
private theorem box17503_11_gram601_run8_eq : (box17503_11_gram601_run0.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280)) = box17503_11_gram601_run8 := by decide +kernel

private def box17503_11_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram601_run8.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a04280))).map Grid.toRows)
private def box17503_11_gram601_run16 : Option (Grid 11) := box17503_11_gram601_run16Rows.map Grid.ofRows
private theorem box17503_11_gram601_run16_eq : (box17503_11_gram601_run8.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a04280)) = box17503_11_gram601_run16 := by decide +kernel

private def box17503_11_gram601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram601_run16.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5))).map Grid.toRows)
private def box17503_11_gram601_run24 : Option (Grid 11) := box17503_11_gram601_run24Rows.map Grid.ofRows
private theorem box17503_11_gram601_run24_eq : (box17503_11_gram601_run16.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5)) = box17503_11_gram601_run24 := by decide +kernel

private def box17503_11_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram601_run24.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_11_gram601_run32 : Option (Grid 11) := box17503_11_gram601_run32Rows.map Grid.ofRows
private theorem box17503_11_gram601_run32_eq : (box17503_11_gram601_run24.bind (run row17503Orientation.signs 1 0x4296)) = box17503_11_gram601_run32 := by decide +kernel

private theorem box17503_11_gram601_run : box17503_11_gram600_left.bind (run row17503Orientation.signs 33 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280218082a5a28582544281408184a04210) = box17503_11_gram601_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280218082a5a28582544281408184a04210 box17503_11_gram601_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280 box17503_11_gram601_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a04280 box17503_11_gram601_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4296648292a182a1a98042802180642082a5 box17503_11_gram601_run24_eq (box17503_11_gram601_run32_eq))))

def box17503_11_gram601 : Tree 11 := .close 33 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0428082a5a2858254a0814081a04184a04280218082a5a28582544281408184a04210
private theorem box17503_11_gram601_checked : box17503_11_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram600_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram601_run (by decide +kernel)

private def box17503_11_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram600_right.bind (run row17503Orientation.signs 8 0x31a2a38232a021a082a5a28582a3a073a382a3212180321021a882a5a28582a1a081))).map Grid.toRows)
private def box17503_11_gram602_run0 : Option (Grid 11) := box17503_11_gram602_run0Rows.map Grid.ofRows
private theorem box17503_11_gram602_run0_eq : (box17503_11_gram600_right.bind (run row17503Orientation.signs 8 0x31a2a38232a021a082a5a28582a3a073a382a3212180321021a882a5a28582a1a081)) = box17503_11_gram602_run0 := by decide +kernel

private def box17503_11_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram602_run0.bind (run row17503Orientation.signs 8 0x31a2a38232a021a082a5a28582a3a073a382))).map Grid.toRows)
private def box17503_11_gram602_run8 : Option (Grid 11) := box17503_11_gram602_run8Rows.map Grid.ofRows
private theorem box17503_11_gram602_run8_eq : (box17503_11_gram602_run0.bind (run row17503Orientation.signs 8 0x31a2a38232a021a082a5a28582a3a073a382)) = box17503_11_gram602_run8 := by decide +kernel

private def box17503_11_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram602_run8.bind (run row17503Orientation.signs 1 0x31a2))).map Grid.toRows)
private def box17503_11_gram602_run16 : Option (Grid 11) := box17503_11_gram602_run16Rows.map Grid.ofRows
private theorem box17503_11_gram602_run16_eq : (box17503_11_gram602_run8.bind (run row17503Orientation.signs 1 0x31a2)) = box17503_11_gram602_run16 := by decide +kernel

private theorem box17503_11_gram602_run : box17503_11_gram600_right.bind (run row17503Orientation.signs 17 0x31a2a38232a021a082a5a28582a3a073a382a3212180321021a882a5a28582a1a081) = box17503_11_gram602_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x31a2a38232a021a082a5a28582a3a073a382a3212180321021a882a5a28582a1a081 box17503_11_gram602_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x31a2a38232a021a082a5a28582a3a073a382 box17503_11_gram602_run8_eq (box17503_11_gram602_run16_eq))

def box17503_11_gram602 : Tree 11 := .close 17 0x31a2a38232a021a082a5a28582a3a073a382a3212180321021a882a5a28582a1a081
private theorem box17503_11_gram602_checked : box17503_11_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram600_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram602_run (by decide +kernel)

def box17503_11_gram600 : Tree 11 := .split 3 0xa041408184a1 8 10 (-174423483979418) box17503_11_gram601 box17503_11_gram602
private theorem box17503_11_gram600_checked : box17503_11_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram599_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram600_run box17503_11_gram600_left_eq box17503_11_gram600_right_eq box17503_11_gram601_checked box17503_11_gram602_checked

private def box17503_11_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram599_right.bind (run row17503Orientation.signs 7 0xa04190414310408191a484a1a371))).map Grid.toRows)
private def box17503_11_gram603_run0 : Option (Grid 11) := box17503_11_gram603_run0Rows.map Grid.ofRows
private theorem box17503_11_gram603_run0_eq : (box17503_11_gram599_right.bind (run row17503Orientation.signs 7 0xa04190414310408191a484a1a371)) = box17503_11_gram603_run0 := by decide +kernel

private theorem box17503_11_gram603_run : box17503_11_gram599_right.bind (run row17503Orientation.signs 7 0xa04190414310408191a484a1a371) = box17503_11_gram603_run0 :=
  box17503_11_gram603_run0_eq

private def box17503_11_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram603_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram603_left : Option (Grid 11) := box17503_11_gram603_leftRows.map Grid.ofRows
private theorem box17503_11_gram603_left_eq : splitChild? row17503Orientation.signs box17503_11_gram603_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram603_left := by decide +kernel

private def box17503_11_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram603_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram603_right : Option (Grid 11) := box17503_11_gram603_rightRows.map Grid.ofRows
private theorem box17503_11_gram603_right_eq : splitChild? row17503Orientation.signs box17503_11_gram603_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram603_right := by decide +kernel

private def box17503_11_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram603_left.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a08442814081904184a04210a084408184a0))).map Grid.toRows)
private def box17503_11_gram604_run0 : Option (Grid 11) := box17503_11_gram604_run0Rows.map Grid.ofRows
private theorem box17503_11_gram604_run0_eq : (box17503_11_gram603_left.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a08442814081904184a04210a084408184a0)) = box17503_11_gram604_run0 := by decide +kernel

private def box17503_11_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram604_run0.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a084))).map Grid.toRows)
private def box17503_11_gram604_run8 : Option (Grid 11) := box17503_11_gram604_run8Rows.map Grid.ofRows
private theorem box17503_11_gram604_run8_eq : (box17503_11_gram604_run0.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a084)) = box17503_11_gram604_run8 := by decide +kernel

private def box17503_11_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram604_run8.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a285))).map Grid.toRows)
private def box17503_11_gram604_run16 : Option (Grid 11) := box17503_11_gram604_run16Rows.map Grid.ofRows
private theorem box17503_11_gram604_run16_eq : (box17503_11_gram604_run8.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a285)) = box17503_11_gram604_run16 := by decide +kernel

private def box17503_11_gram604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram604_run16.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081))).map Grid.toRows)
private def box17503_11_gram604_run24 : Option (Grid 11) := box17503_11_gram604_run24Rows.map Grid.ofRows
private theorem box17503_11_gram604_run24_eq : (box17503_11_gram604_run16.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081)) = box17503_11_gram604_run24 := by decide +kernel

private def box17503_11_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram604_run24.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420))).map Grid.toRows)
private def box17503_11_gram604_run32 : Option (Grid 11) := box17503_11_gram604_run32Rows.map Grid.ofRows
private theorem box17503_11_gram604_run32_eq : (box17503_11_gram604_run24.bind (run row17503Orientation.signs 8 0x86428671428082408420429682a5a28561946420)) = box17503_11_gram604_run32 := by decide +kernel

private def box17503_11_gram604_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram604_run32.bind (run row17503Orientation.signs 2 0x86428671))).map Grid.toRows)
private def box17503_11_gram604_run40 : Option (Grid 11) := box17503_11_gram604_run40Rows.map Grid.ofRows
private theorem box17503_11_gram604_run40_eq : (box17503_11_gram604_run32.bind (run row17503Orientation.signs 2 0x86428671)) = box17503_11_gram604_run40 := by decide +kernel

private theorem box17503_11_gram604_run : box17503_11_gram603_left.bind (run row17503Orientation.signs 42 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a08442814081904184a04210a084408184a0) = box17503_11_gram604_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a08442814081904184a04210a084408184a0 box17503_11_gram604_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a084 box17503_11_gram604_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a285 box17503_11_gram604_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081 box17503_11_gram604_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x86428671428082408420429682a5a28561946420 box17503_11_gram604_run32_eq (box17503_11_gram604_run40_eq)))))

def box17503_11_gram604 : Tree 11 := .close 42 0x86428671428082408420429682a5a28561946420429682a5a28592a49184608482544081867184a0a9804280612064a982a5a28582544081a041904184a0a9804280a08442814081904184a04210a084408184a0
private theorem box17503_11_gram604_checked : box17503_11_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram603_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram604_run (by decide +kernel)

private def box17503_11_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram603_right.bind (run row17503Orientation.signs 2 0x518353a8))).map Grid.toRows)
private def box17503_11_gram605_run0 : Option (Grid 11) := box17503_11_gram605_run0Rows.map Grid.ofRows
private theorem box17503_11_gram605_run0_eq : (box17503_11_gram603_right.bind (run row17503Orientation.signs 2 0x518353a8)) = box17503_11_gram605_run0 := by decide +kernel

private theorem box17503_11_gram605_run : box17503_11_gram603_right.bind (run row17503Orientation.signs 2 0x518353a8) = box17503_11_gram605_run0 :=
  box17503_11_gram605_run0_eq

private def box17503_11_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram605_run0 0 0 1 8 (29851025819508) false).map Grid.toRows)
private def box17503_11_gram605_left : Option (Grid 11) := box17503_11_gram605_leftRows.map Grid.ofRows
private theorem box17503_11_gram605_left_eq : splitChild? row17503Orientation.signs box17503_11_gram605_run0 0 0 1 8 (29851025819508) false = box17503_11_gram605_left := by decide +kernel

private def box17503_11_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram605_run0 0 0 1 8 (29851025819508) true).map Grid.toRows)
private def box17503_11_gram605_right : Option (Grid 11) := box17503_11_gram605_rightRows.map Grid.ofRows
private theorem box17503_11_gram605_right_eq : splitChild? row17503Orientation.signs box17503_11_gram605_run0 0 0 1 8 (29851025819508) true = box17503_11_gram605_right := by decide +kernel

private def box17503_11_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram605_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2858254428140819271843164802180431042109781728140818671804187318431))).map Grid.toRows)
private def box17503_11_gram606_run0 : Option (Grid 11) := box17503_11_gram606_run0Rows.map Grid.ofRows
private theorem box17503_11_gram606_run0_eq : (box17503_11_gram605_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2858254428140819271843164802180431042109781728140818671804187318431)) = box17503_11_gram606_run0 := by decide +kernel

private def box17503_11_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram606_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28582544281408192718431648021804310))).map Grid.toRows)
private def box17503_11_gram606_run8 : Option (Grid 11) := box17503_11_gram606_run8Rows.map Grid.ofRows
private theorem box17503_11_gram606_run8_eq : (box17503_11_gram606_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28582544281408192718431648021804310)) = box17503_11_gram606_run8 := by decide +kernel

private def box17503_11_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram606_run8.bind (run row17503Orientation.signs 4 0x8420429682a5a285))).map Grid.toRows)
private def box17503_11_gram606_run16 : Option (Grid 11) := box17503_11_gram606_run16Rows.map Grid.ofRows
private theorem box17503_11_gram606_run16_eq : (box17503_11_gram606_run8.bind (run row17503Orientation.signs 4 0x8420429682a5a285)) = box17503_11_gram606_run16 := by decide +kernel

private theorem box17503_11_gram606_run : box17503_11_gram605_left.bind (run row17503Orientation.signs 20 0x8420429682a5a2858254428140819271843164802180431042109781728140818671804187318431) = box17503_11_gram606_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8420429682a5a2858254428140819271843164802180431042109781728140818671804187318431 box17503_11_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8420429682a5a28582544281408192718431648021804310 box17503_11_gram606_run8_eq (box17503_11_gram606_run16_eq))

def box17503_11_gram606 : Tree 11 := .close 20 0x8420429682a5a2858254428140819271843164802180431042109781728140818671804187318431
private theorem box17503_11_gram606_checked : box17503_11_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram605_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram606_run (by decide +kernel)

private def box17503_11_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram605_right.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a0818671a041a98021804210908140818031))).map Grid.toRows)
private def box17503_11_gram607_run0 : Option (Grid 11) := box17503_11_gram607_run0Rows.map Grid.ofRows
private theorem box17503_11_gram607_run0_eq : (box17503_11_gram605_right.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a0818671a041a98021804210908140818031)) = box17503_11_gram607_run0 := by decide +kernel

private def box17503_11_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram607_run0.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a081))).map Grid.toRows)
private def box17503_11_gram607_run8 : Option (Grid 11) := box17503_11_gram607_run8Rows.map Grid.ofRows
private theorem box17503_11_gram607_run8_eq : (box17503_11_gram607_run0.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a081)) = box17503_11_gram607_run8 := by decide +kernel

private def box17503_11_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram607_run8.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a0))).map Grid.toRows)
private def box17503_11_gram607_run16 : Option (Grid 11) := box17503_11_gram607_run16Rows.map Grid.ofRows
private theorem box17503_11_gram607_run16_eq : (box17503_11_gram607_run8.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a0)) = box17503_11_gram607_run16 := by decide +kernel

private def box17503_11_gram607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram607_run16.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a290626052))).map Grid.toRows)
private def box17503_11_gram607_run24 : Option (Grid 11) := box17503_11_gram607_run24Rows.map Grid.ofRows
private theorem box17503_11_gram607_run24_eq : (box17503_11_gram607_run16.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a290626052)) = box17503_11_gram607_run24 := by decide +kernel

private def box17503_11_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram607_run24.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5))).map Grid.toRows)
private def box17503_11_gram607_run32 : Option (Grid 11) := box17503_11_gram607_run32Rows.map Grid.ofRows
private theorem box17503_11_gram607_run32_eq : (box17503_11_gram607_run24.bind (run row17503Orientation.signs 8 0x81648692648261826152867192a082a042802180a94065206420612082a5)) = box17503_11_gram607_run32 := by decide +kernel

private def box17503_11_gram607_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram607_run32.bind (run row17503Orientation.signs 7 0x81648692648261826152867192a0))).map Grid.toRows)
private def box17503_11_gram607_run40 : Option (Grid 11) := box17503_11_gram607_run40Rows.map Grid.ofRows
private theorem box17503_11_gram607_run40_eq : (box17503_11_gram607_run32.bind (run row17503Orientation.signs 7 0x81648692648261826152867192a0)) = box17503_11_gram607_run40 := by decide +kernel

private theorem box17503_11_gram607_run : box17503_11_gram605_right.bind (run row17503Orientation.signs 47 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a0818671a041a98021804210908140818031) = box17503_11_gram607_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a0818671a041a98021804210908140818031 box17503_11_gram607_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a081 box17503_11_gram607_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a0 box17503_11_gram607_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a290626052 box17503_11_gram607_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x81648692648261826152867192a082a042802180a94065206420612082a5 box17503_11_gram607_run32_eq (box17503_11_gram607_run40_eq)))))

def box17503_11_gram607 : Tree 11 := .close 47 0x81648692648261826152867192a082a042802180a94065206420612082a5a2856194608491a290a250a29062605292a182a1a2814081867184a082a042a06420612050a8a285608482544281a0818671a041a98021804210908140818031
private theorem box17503_11_gram607_checked : box17503_11_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram605_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram607_run (by decide +kernel)

def box17503_11_gram605 : Tree 11 := .split 2 0x518353a8 1 8 (29851025819508) box17503_11_gram606 box17503_11_gram607
private theorem box17503_11_gram605_checked : box17503_11_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram603_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram605_run box17503_11_gram605_left_eq box17503_11_gram605_right_eq box17503_11_gram606_checked box17503_11_gram607_checked

def box17503_11_gram603 : Tree 11 := .split 7 0xa04190414310408191a484a1a371 8 10 (-174423483979418) box17503_11_gram604 box17503_11_gram605
private theorem box17503_11_gram603_checked : box17503_11_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram599_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram603_run box17503_11_gram603_left_eq box17503_11_gram603_right_eq box17503_11_gram604_checked box17503_11_gram605_checked

def box17503_11_gram599 : Tree 11 := .split 3 0x708187312180 1 10 (124518222493661) box17503_11_gram600 box17503_11_gram603
private theorem box17503_11_gram599_checked : box17503_11_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram598_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram599_run box17503_11_gram599_left_eq box17503_11_gram599_right_eq box17503_11_gram600_checked box17503_11_gram603_checked

private def box17503_11_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram598_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram608_run0 : Option (Grid 11) := box17503_11_gram608_run0Rows.map Grid.ofRows
private theorem box17503_11_gram608_run0_eq : (box17503_11_gram598_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram608_run0 := by decide +kernel

private theorem box17503_11_gram608_run : box17503_11_gram598_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram608_run0 :=
  box17503_11_gram608_run0_eq

private def box17503_11_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram608_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram608_left : Option (Grid 11) := box17503_11_gram608_leftRows.map Grid.ofRows
private theorem box17503_11_gram608_left_eq : splitChild? row17503Orientation.signs box17503_11_gram608_run0 0 0 1 10 (124518222493661) false = box17503_11_gram608_left := by decide +kernel

private def box17503_11_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram608_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram608_right : Option (Grid 11) := box17503_11_gram608_rightRows.map Grid.ofRows
private theorem box17503_11_gram608_right_eq : splitChild? row17503Orientation.signs box17503_11_gram608_run0 0 0 1 10 (124518222493661) true = box17503_11_gram608_right := by decide +kernel

private def box17503_11_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram608_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_11_gram609_run0 : Option (Grid 11) := box17503_11_gram609_run0Rows.map Grid.ofRows
private theorem box17503_11_gram609_run0_eq : (box17503_11_gram608_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_11_gram609_run0 := by decide +kernel

private theorem box17503_11_gram609_run : box17503_11_gram608_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_11_gram609_run0 :=
  box17503_11_gram609_run0_eq

private def box17503_11_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram609_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram609_left : Option (Grid 11) := box17503_11_gram609_leftRows.map Grid.ofRows
private theorem box17503_11_gram609_left_eq : splitChild? row17503Orientation.signs box17503_11_gram609_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram609_left := by decide +kernel

private def box17503_11_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram609_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram609_right : Option (Grid 11) := box17503_11_gram609_rightRows.map Grid.ofRows
private theorem box17503_11_gram609_right_eq : splitChild? row17503Orientation.signs box17503_11_gram609_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram609_right := by decide +kernel

private def box17503_11_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram609_left.bind (run row17503Orientation.signs 4 0xa0419041408184a0))).map Grid.toRows)
private def box17503_11_gram610_run0 : Option (Grid 11) := box17503_11_gram610_run0Rows.map Grid.ofRows
private theorem box17503_11_gram610_run0_eq : (box17503_11_gram609_left.bind (run row17503Orientation.signs 4 0xa0419041408184a0)) = box17503_11_gram610_run0 := by decide +kernel

private theorem box17503_11_gram610_run : box17503_11_gram609_left.bind (run row17503Orientation.signs 4 0xa0419041408184a0) = box17503_11_gram610_run0 :=
  box17503_11_gram610_run0_eq

private def box17503_11_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram610_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram610_left : Option (Grid 11) := box17503_11_gram610_leftRows.map Grid.ofRows
private theorem box17503_11_gram610_left_eq : splitChild? row17503Orientation.signs box17503_11_gram610_run0 0 0 1 8 (78286765506018) false = box17503_11_gram610_left := by decide +kernel

private def box17503_11_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram610_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram610_right : Option (Grid 11) := box17503_11_gram610_rightRows.map Grid.ofRows
private theorem box17503_11_gram610_right_eq : splitChild? row17503Orientation.signs box17503_11_gram610_run0 0 0 1 8 (78286765506018) true = box17503_11_gram610_right := by decide +kernel

private def box17503_11_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram610_left.bind (run row17503Orientation.signs 8 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041904184a042804210a081408180312180))).map Grid.toRows)
private def box17503_11_gram611_run0 : Option (Grid 11) := box17503_11_gram611_run0Rows.map Grid.ofRows
private theorem box17503_11_gram611_run0_eq : (box17503_11_gram610_left.bind (run row17503Orientation.signs 8 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041904184a042804210a081408180312180)) = box17503_11_gram611_run0 := by decide +kernel

private def box17503_11_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram611_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041))).map Grid.toRows)
private def box17503_11_gram611_run8 : Option (Grid 11) := box17503_11_gram611_run8Rows.map Grid.ofRows
private theorem box17503_11_gram611_run8_eq : (box17503_11_gram611_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041)) = box17503_11_gram611_run8 := by decide +kernel

private def box17503_11_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram611_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2857281824064207296429692a4a98042802180))).map Grid.toRows)
private def box17503_11_gram611_run16 : Option (Grid 11) := box17503_11_gram611_run16Rows.map Grid.ofRows
private theorem box17503_11_gram611_run16_eq : (box17503_11_gram611_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2857281824064207296429692a4a98042802180)) = box17503_11_gram611_run16 := by decide +kernel

private def box17503_11_gram611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram611_run16.bind (run row17503Orientation.signs 5 0x8420427682a5a2857281))).map Grid.toRows)
private def box17503_11_gram611_run24 : Option (Grid 11) := box17503_11_gram611_run24Rows.map Grid.ofRows
private theorem box17503_11_gram611_run24_eq : (box17503_11_gram611_run16.bind (run row17503Orientation.signs 5 0x8420427682a5a2857281)) = box17503_11_gram611_run24 := by decide +kernel

private theorem box17503_11_gram611_run : box17503_11_gram610_left.bind (run row17503Orientation.signs 29 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041904184a042804210a081408180312180) = box17503_11_gram611_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041904184a042804210a081408180312180 box17503_11_gram611_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041 box17503_11_gram611_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8420427682a5a2857281824064207296429692a4a98042802180 box17503_11_gram611_run16_eq (box17503_11_gram611_run24_eq)))

def box17503_11_gram611 : Tree 11 := .close 29 0x8420427682a5a2857281824064207296429692a4a98042802180642082a5a2859084825474a17481a041904184a042804210a081408180312180
private theorem box17503_11_gram611_checked : box17503_11_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram610_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram611_run (by decide +kernel)

private def box17503_11_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram610_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031))).map Grid.toRows)
private def box17503_11_gram612_run0 : Option (Grid 11) := box17503_11_gram612_run0Rows.map Grid.ofRows
private theorem box17503_11_gram612_run0_eq : (box17503_11_gram610_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031)) = box17503_11_gram612_run0 := by decide +kernel

private def box17503_11_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram612_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081))).map Grid.toRows)
private def box17503_11_gram612_run8 : Option (Grid 11) := box17503_11_gram612_run8Rows.map Grid.ofRows
private theorem box17503_11_gram612_run8_eq : (box17503_11_gram612_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081)) = box17503_11_gram612_run8 := by decide +kernel

private def box17503_11_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram612_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28564a9))).map Grid.toRows)
private def box17503_11_gram612_run16 : Option (Grid 11) := box17503_11_gram612_run16Rows.map Grid.ofRows
private theorem box17503_11_gram612_run16_eq : (box17503_11_gram612_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28564a9)) = box17503_11_gram612_run16 := by decide +kernel

private def box17503_11_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram612_run16.bind (run row17503Orientation.signs 4 0x6294926464926482))).map Grid.toRows)
private def box17503_11_gram612_run24 : Option (Grid 11) := box17503_11_gram612_run24Rows.map Grid.ofRows
private theorem box17503_11_gram612_run24_eq : (box17503_11_gram612_run16.bind (run row17503Orientation.signs 4 0x6294926464926482)) = box17503_11_gram612_run24 := by decide +kernel

private theorem box17503_11_gram612_run : box17503_11_gram610_right.bind (run row17503Orientation.signs 28 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031) = box17503_11_gram612_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031 box17503_11_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081 box17503_11_gram612_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x629492646492648292a1428021808240429682a5a28564a9 box17503_11_gram612_run16_eq (box17503_11_gram612_run24_eq)))

def box17503_11_gram612 : Tree 11 := .close 28 0x629492646492648292a1428021808240429682a5a28564a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031
private theorem box17503_11_gram612_checked : box17503_11_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram610_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram612_run (by decide +kernel)

def box17503_11_gram610 : Tree 11 := .split 4 0xa0419041408184a0 1 8 (78286765506018) box17503_11_gram611 box17503_11_gram612
private theorem box17503_11_gram610_checked : box17503_11_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram609_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram610_run box17503_11_gram610_left_eq box17503_11_gram610_right_eq box17503_11_gram611_checked box17503_11_gram612_checked

private def box17503_11_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram609_right.bind (run row17503Orientation.signs 3 0xa041408184a0))).map Grid.toRows)
private def box17503_11_gram613_run0 : Option (Grid 11) := box17503_11_gram613_run0Rows.map Grid.ofRows
private theorem box17503_11_gram613_run0_eq : (box17503_11_gram609_right.bind (run row17503Orientation.signs 3 0xa041408184a0)) = box17503_11_gram613_run0 := by decide +kernel

private theorem box17503_11_gram613_run : box17503_11_gram609_right.bind (run row17503Orientation.signs 3 0xa041408184a0) = box17503_11_gram613_run0 :=
  box17503_11_gram613_run0_eq

private def box17503_11_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram613_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram613_left : Option (Grid 11) := box17503_11_gram613_leftRows.map Grid.ofRows
private theorem box17503_11_gram613_left_eq : splitChild? row17503Orientation.signs box17503_11_gram613_run0 0 0 1 8 (78286765506018) false = box17503_11_gram613_left := by decide +kernel

private def box17503_11_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram613_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram613_right : Option (Grid 11) := box17503_11_gram613_rightRows.map Grid.ofRows
private theorem box17503_11_gram613_right_eq : splitChild? row17503Orientation.signs box17503_11_gram613_run0 0 0 1 8 (78286765506018) true = box17503_11_gram613_right := by decide +kernel

private def box17503_11_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram613_left.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280421050a884a1a0814081803184a02180))).map Grid.toRows)
private def box17503_11_gram614_run0 : Option (Grid 11) := box17503_11_gram614_run0Rows.map Grid.ofRows
private theorem box17503_11_gram614_run0_eq : (box17503_11_gram613_left.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280421050a884a1a0814081803184a02180)) = box17503_11_gram614_run0 := by decide +kernel

private def box17503_11_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram614_run0.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280))).map Grid.toRows)
private def box17503_11_gram614_run8 : Option (Grid 11) := box17503_11_gram614_run8Rows.map Grid.ofRows
private theorem box17503_11_gram614_run8_eq : (box17503_11_gram614_run0.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280)) = box17503_11_gram614_run8 := by decide +kernel

private def box17503_11_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram614_run8.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5))).map Grid.toRows)
private def box17503_11_gram614_run16 : Option (Grid 11) := box17503_11_gram614_run16Rows.map Grid.ofRows
private theorem box17503_11_gram614_run16_eq : (box17503_11_gram614_run8.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5)) = box17503_11_gram614_run16 := by decide +kernel

private def box17503_11_gram614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram614_run16.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a1))).map Grid.toRows)
private def box17503_11_gram614_run24 : Option (Grid 11) := box17503_11_gram614_run24Rows.map Grid.ofRows
private theorem box17503_11_gram614_run24_eq : (box17503_11_gram614_run16.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a1)) = box17503_11_gram614_run24 := by decide +kernel

private def box17503_11_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram614_run24.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5))).map Grid.toRows)
private def box17503_11_gram614_run32 : Option (Grid 11) := box17503_11_gram614_run32Rows.map Grid.ofRows
private theorem box17503_11_gram614_run32_eq : (box17503_11_gram614_run24.bind (run row17503Orientation.signs 8 0x6094908490a26482a0826052408184a082a0a9806420429682a5)) = box17503_11_gram614_run32 := by decide +kernel

private def box17503_11_gram614_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram614_run32.bind (run row17503Orientation.signs 5 0x6094908490a26482a082))).map Grid.toRows)
private def box17503_11_gram614_run40 : Option (Grid 11) := box17503_11_gram614_run40Rows.map Grid.ofRows
private theorem box17503_11_gram614_run40_eq : (box17503_11_gram614_run32.bind (run row17503Orientation.signs 5 0x6094908490a26482a082)) = box17503_11_gram614_run40 := by decide +kernel

private theorem box17503_11_gram614_run : box17503_11_gram613_left.bind (run row17503Orientation.signs 45 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280421050a884a1a0814081803184a02180) = box17503_11_gram614_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280421050a884a1a0814081803184a02180 box17503_11_gram614_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280 box17503_11_gram614_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5 box17503_11_gram614_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a1 box17503_11_gram614_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x6094908490a26482a0826052408184a082a0a9806420429682a5 box17503_11_gram614_run32_eq (box17503_11_gram614_run40_eq)))))

def box17503_11_gram614 : Tree 11 := .close 45 0x6094908490a26482a0826052408184a082a0a9806420429682a5a28590a4608486926582a082508292a182a1a281408184a0a9802180642082a5a2859184908482544081904184a04280421050a884a1a0814081803184a02180
private theorem box17503_11_gram614_checked : box17503_11_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram613_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram614_run (by decide +kernel)

private def box17503_11_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram613_right.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a980428042109184904184a02180a08140818031))).map Grid.toRows)
private def box17503_11_gram615_run0 : Option (Grid 11) := box17503_11_gram615_run0Rows.map Grid.ofRows
private theorem box17503_11_gram615_run0_eq : (box17503_11_gram613_right.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a980428042109184904184a02180a08140818031)) = box17503_11_gram615_run0 := by decide +kernel

private def box17503_11_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram615_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a9804280))).map Grid.toRows)
private def box17503_11_gram615_run8 : Option (Grid 11) := box17503_11_gram615_run8Rows.map Grid.ofRows
private theorem box17503_11_gram615_run8_eq : (box17503_11_gram615_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a9804280)) = box17503_11_gram615_run8 := by decide +kernel

private def box17503_11_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram615_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5))).map Grid.toRows)
private def box17503_11_gram615_run16 : Option (Grid 11) := box17503_11_gram615_run16Rows.map Grid.ofRows
private theorem box17503_11_gram615_run16_eq : (box17503_11_gram615_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5)) = box17503_11_gram615_run16 := by decide +kernel

private def box17503_11_gram615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram615_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296))).map Grid.toRows)
private def box17503_11_gram615_run24 : Option (Grid 11) := box17503_11_gram615_run24Rows.map Grid.ofRows
private theorem box17503_11_gram615_run24_eq : (box17503_11_gram615_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a16480605250a87296)) = box17503_11_gram615_run24 := by decide +kernel

private theorem box17503_11_gram615_run : box17503_11_gram613_right.bind (run row17503Orientation.signs 32 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a980428042109184904184a02180a08140818031) = box17503_11_gram615_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a980428042109184904184a02180a08140818031 box17503_11_gram615_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a9804280 box17503_11_gram615_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5 box17503_11_gram615_run16_eq (box17503_11_gram615_run24_eq)))

def box17503_11_gram615 : Tree 11 := .close 32 0x2176619491a272a16480605250a87296a2858692a08292a182a02180612082a5a28582a0218082a5a2858254a980428042109184904184a02180a08140818031
private theorem box17503_11_gram615_checked : box17503_11_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram613_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram615_run (by decide +kernel)

def box17503_11_gram613 : Tree 11 := .split 3 0xa041408184a0 1 8 (78286765506018) box17503_11_gram614 box17503_11_gram615
private theorem box17503_11_gram613_checked : box17503_11_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram609_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram613_run box17503_11_gram613_left_eq box17503_11_gram613_right_eq box17503_11_gram614_checked box17503_11_gram615_checked

def box17503_11_gram609 : Tree 11 := .split 3 0xa041408184a1 8 10 (-174423483979418) box17503_11_gram610 box17503_11_gram613
private theorem box17503_11_gram609_checked : box17503_11_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram608_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram609_run box17503_11_gram609_left_eq box17503_11_gram609_right_eq box17503_11_gram610_checked box17503_11_gram613_checked

private def box17503_11_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram608_right.bind (run row17503Orientation.signs 2 0x91a484a1))).map Grid.toRows)
private def box17503_11_gram616_run0 : Option (Grid 11) := box17503_11_gram616_run0Rows.map Grid.ofRows
private theorem box17503_11_gram616_run0_eq : (box17503_11_gram608_right.bind (run row17503Orientation.signs 2 0x91a484a1)) = box17503_11_gram616_run0 := by decide +kernel

private theorem box17503_11_gram616_run : box17503_11_gram608_right.bind (run row17503Orientation.signs 2 0x91a484a1) = box17503_11_gram616_run0 :=
  box17503_11_gram616_run0_eq

private def box17503_11_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram616_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram616_left : Option (Grid 11) := box17503_11_gram616_leftRows.map Grid.ofRows
private theorem box17503_11_gram616_left_eq : splitChild? row17503Orientation.signs box17503_11_gram616_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram616_left := by decide +kernel

private def box17503_11_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram616_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram616_right : Option (Grid 11) := box17503_11_gram616_rightRows.map Grid.ofRows
private theorem box17503_11_gram616_right_eq : splitChild? row17503Orientation.signs box17503_11_gram616_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram616_right := by decide +kernel

private def box17503_11_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram616_left.bind (run row17503Orientation.signs 8 0x64a984a0a9809081a041904191a84081))).map Grid.toRows)
private def box17503_11_gram617_run0 : Option (Grid 11) := box17503_11_gram617_run0Rows.map Grid.ofRows
private theorem box17503_11_gram617_run0_eq : (box17503_11_gram616_left.bind (run row17503Orientation.signs 8 0x64a984a0a9809081a041904191a84081)) = box17503_11_gram617_run0 := by decide +kernel

private theorem box17503_11_gram617_run : box17503_11_gram616_left.bind (run row17503Orientation.signs 8 0x64a984a0a9809081a041904191a84081) = box17503_11_gram617_run0 :=
  box17503_11_gram617_run0_eq

private def box17503_11_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram617_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram617_left : Option (Grid 11) := box17503_11_gram617_leftRows.map Grid.ofRows
private theorem box17503_11_gram617_left_eq : splitChild? row17503Orientation.signs box17503_11_gram617_run0 0 0 1 8 (78286765506018) false = box17503_11_gram617_left := by decide +kernel

private def box17503_11_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram617_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram617_right : Option (Grid 11) := box17503_11_gram617_rightRows.map Grid.ofRows
private theorem box17503_11_gram617_right_eq : splitChild? row17503Orientation.signs box17503_11_gram617_run0 0 0 1 8 (78286765506018) true = box17503_11_gram617_right := by decide +kernel

private def box17503_11_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram617_left.bind (run row17503Orientation.signs 8 0x862082a5a285608486929281218082404210429684a192a1408180312180))).map Grid.toRows)
private def box17503_11_gram618_run0 : Option (Grid 11) := box17503_11_gram618_run0Rows.map Grid.ofRows
private theorem box17503_11_gram618_run0_eq : (box17503_11_gram617_left.bind (run row17503Orientation.signs 8 0x862082a5a285608486929281218082404210429684a192a1408180312180)) = box17503_11_gram618_run0 := by decide +kernel

private def box17503_11_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram618_run0.bind (run row17503Orientation.signs 7 0x862082a5a2856084869292812180))).map Grid.toRows)
private def box17503_11_gram618_run8 : Option (Grid 11) := box17503_11_gram618_run8Rows.map Grid.ofRows
private theorem box17503_11_gram618_run8_eq : (box17503_11_gram618_run0.bind (run row17503Orientation.signs 7 0x862082a5a2856084869292812180)) = box17503_11_gram618_run8 := by decide +kernel

private theorem box17503_11_gram618_run : box17503_11_gram617_left.bind (run row17503Orientation.signs 15 0x862082a5a285608486929281218082404210429684a192a1408180312180) = box17503_11_gram618_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x862082a5a285608486929281218082404210429684a192a1408180312180 box17503_11_gram618_run0_eq (box17503_11_gram618_run8_eq)

def box17503_11_gram618 : Tree 11 := .close 15 0x862082a5a285608486929281218082404210429684a192a1408180312180
private theorem box17503_11_gram618_checked : box17503_11_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram617_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram618_run (by decide +kernel)

private def box17503_11_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram617_right.bind (run row17503Orientation.signs 8 0x4296648286714280824064a94296619492a1428142a0a980218087a184a1a081908140818031))).map Grid.toRows)
private def box17503_11_gram619_run0 : Option (Grid 11) := box17503_11_gram619_run0Rows.map Grid.ofRows
private theorem box17503_11_gram619_run0_eq : (box17503_11_gram617_right.bind (run row17503Orientation.signs 8 0x4296648286714280824064a94296619492a1428142a0a980218087a184a1a081908140818031)) = box17503_11_gram619_run0 := by decide +kernel

private def box17503_11_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram619_run0.bind (run row17503Orientation.signs 8 0x4296648286714280824064a94296619492a1428142a0))).map Grid.toRows)
private def box17503_11_gram619_run8 : Option (Grid 11) := box17503_11_gram619_run8Rows.map Grid.ofRows
private theorem box17503_11_gram619_run8_eq : (box17503_11_gram619_run0.bind (run row17503Orientation.signs 8 0x4296648286714280824064a94296619492a1428142a0)) = box17503_11_gram619_run8 := by decide +kernel

private def box17503_11_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram619_run8.bind (run row17503Orientation.signs 3 0x429664828671))).map Grid.toRows)
private def box17503_11_gram619_run16 : Option (Grid 11) := box17503_11_gram619_run16Rows.map Grid.ofRows
private theorem box17503_11_gram619_run16_eq : (box17503_11_gram619_run8.bind (run row17503Orientation.signs 3 0x429664828671)) = box17503_11_gram619_run16 := by decide +kernel

private theorem box17503_11_gram619_run : box17503_11_gram617_right.bind (run row17503Orientation.signs 19 0x4296648286714280824064a94296619492a1428142a0a980218087a184a1a081908140818031) = box17503_11_gram619_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4296648286714280824064a94296619492a1428142a0a980218087a184a1a081908140818031 box17503_11_gram619_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4296648286714280824064a94296619492a1428142a0 box17503_11_gram619_run8_eq (box17503_11_gram619_run16_eq))

def box17503_11_gram619 : Tree 11 := .close 19 0x4296648286714280824064a94296619492a1428142a0a980218087a184a1a081908140818031
private theorem box17503_11_gram619_checked : box17503_11_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram617_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram619_run (by decide +kernel)

def box17503_11_gram617 : Tree 11 := .split 8 0x64a984a0a9809081a041904191a84081 1 8 (78286765506018) box17503_11_gram618 box17503_11_gram619
private theorem box17503_11_gram617_checked : box17503_11_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram616_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram617_run box17503_11_gram617_left_eq box17503_11_gram617_right_eq box17503_11_gram618_checked box17503_11_gram619_checked

private theorem box17503_11_gram620_run : box17503_11_gram616_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram616_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram616_right

private def box17503_11_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram616_right 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram620_left : Option (Grid 11) := box17503_11_gram620_leftRows.map Grid.ofRows
private theorem box17503_11_gram620_left_eq : splitChild? row17503Orientation.signs box17503_11_gram616_right 0 0 1 8 (78286765506018) false = box17503_11_gram620_left := by decide +kernel

private def box17503_11_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram616_right 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram620_right : Option (Grid 11) := box17503_11_gram620_rightRows.map Grid.ofRows
private theorem box17503_11_gram620_right_eq : splitChild? row17503Orientation.signs box17503_11_gram616_right 0 0 1 8 (78286765506018) true = box17503_11_gram620_right := by decide +kernel

private def box17503_11_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram620_left.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081a04190414280421084a1408180312180))).map Grid.toRows)
private def box17503_11_gram621_run0 : Option (Grid 11) := box17503_11_gram621_run0Rows.map Grid.ofRows
private theorem box17503_11_gram621_run0_eq : (box17503_11_gram620_left.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081a04190414280421084a1408180312180)) = box17503_11_gram621_run0 := by decide +kernel

private def box17503_11_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram621_run0.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081))).map Grid.toRows)
private def box17503_11_gram621_run8 : Option (Grid 11) := box17503_11_gram621_run8Rows.map Grid.ofRows
private theorem box17503_11_gram621_run8_eq : (box17503_11_gram621_run0.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081)) = box17503_11_gram621_run8 := by decide +kernel

private def box17503_11_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram621_run8.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a9809580428021803210))).map Grid.toRows)
private def box17503_11_gram621_run16 : Option (Grid 11) := box17503_11_gram621_run16Rows.map Grid.ofRows
private theorem box17503_11_gram621_run16_eq : (box17503_11_gram621_run8.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a9809580428021803210)) = box17503_11_gram621_run16 := by decide +kernel

private def box17503_11_gram621_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram621_run16.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081))).map Grid.toRows)
private def box17503_11_gram621_run24 : Option (Grid 11) := box17503_11_gram621_run24Rows.map Grid.ofRows
private theorem box17503_11_gram621_run24_eq : (box17503_11_gram621_run16.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081)) = box17503_11_gram621_run24 := by decide +kernel

private def box17503_11_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram621_run24.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a8))).map Grid.toRows)
private def box17503_11_gram621_run32 : Option (Grid 11) := box17503_11_gram621_run32Rows.map Grid.ofRows
private theorem box17503_11_gram621_run32_eq : (box17503_11_gram621_run24.bind (run row17503Orientation.signs 8 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a8)) = box17503_11_gram621_run32 := by decide +kernel

private def box17503_11_gram621_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram621_run32.bind (run row17503Orientation.signs 8 0x619491a2618261522180a940824065206420429660845183))).map Grid.toRows)
private def box17503_11_gram621_run40 : Option (Grid 11) := box17503_11_gram621_run40Rows.map Grid.ofRows
private theorem box17503_11_gram621_run40_eq : (box17503_11_gram621_run32.bind (run row17503Orientation.signs 8 0x619491a2618261522180a940824065206420429660845183)) = box17503_11_gram621_run40 := by decide +kernel

private def box17503_11_gram621_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram621_run40.bind (run row17503Orientation.signs 4 0x619491a261826152))).map Grid.toRows)
private def box17503_11_gram621_run48 : Option (Grid 11) := box17503_11_gram621_run48Rows.map Grid.ofRows
private theorem box17503_11_gram621_run48_eq : (box17503_11_gram621_run40.bind (run row17503Orientation.signs 4 0x619491a261826152)) = box17503_11_gram621_run48 := by decide +kernel

private theorem box17503_11_gram621_run : box17503_11_gram620_left.bind (run row17503Orientation.signs 52 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081a04190414280421084a1408180312180) = box17503_11_gram621_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081a04190414280421084a1408180312180 box17503_11_gram621_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081 box17503_11_gram621_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a9809580428021803210 box17503_11_gram621_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081 box17503_11_gram621_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a8 box17503_11_gram621_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x619491a2618261522180a940824065206420429660845183 box17503_11_gram621_run40_eq (box17503_11_gram621_run48_eq))))))

def box17503_11_gram621 : Tree 11 := .close 52 0x619491a2618261522180a94082406520642042966084518390a2869292a182a0a9802180642053a882a5a385a28591a29052605292814081a32184a082a0a980958042802180321053a850a882a5a2858254a08190814081a04190414280421084a1408180312180
private theorem box17503_11_gram621_checked : box17503_11_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram620_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram621_run (by decide +kernel)

private def box17503_11_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram620_right.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a89081a0419041218091a8a08140818031))).map Grid.toRows)
private def box17503_11_gram622_run0 : Option (Grid 11) := box17503_11_gram622_run0Rows.map Grid.ofRows
private theorem box17503_11_gram622_run0_eq : (box17503_11_gram620_right.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a89081a0419041218091a8a08140818031)) = box17503_11_gram622_run0 := by decide +kernel

private def box17503_11_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run0.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a8))).map Grid.toRows)
private def box17503_11_gram622_run8 : Option (Grid 11) := box17503_11_gram622_run8Rows.map Grid.ofRows
private theorem box17503_11_gram622_run8_eq : (box17503_11_gram622_run0.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a8)) = box17503_11_gram622_run8 := by decide +kernel

private def box17503_11_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run8.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a285823121803210))).map Grid.toRows)
private def box17503_11_gram622_run16 : Option (Grid 11) := box17503_11_gram622_run16Rows.map Grid.ofRows
private theorem box17503_11_gram622_run16_eq : (box17503_11_gram622_run8.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a285823121803210)) = box17503_11_gram622_run16 := by decide +kernel

private def box17503_11_gram622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run16.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a082))).map Grid.toRows)
private def box17503_11_gram622_run24 : Option (Grid 11) := box17503_11_gram622_run24Rows.map Grid.ofRows
private theorem box17503_11_gram622_run24_eq : (box17503_11_gram622_run16.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a082)) = box17503_11_gram622_run24 := by decide +kernel

private def box17503_11_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run24.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a2))).map Grid.toRows)
private def box17503_11_gram622_run32 : Option (Grid 11) := box17503_11_gram622_run32Rows.map Grid.ofRows
private theorem box17503_11_gram622_run32_eq : (box17503_11_gram622_run24.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a2)) = box17503_11_gram622_run32 := by decide +kernel

private def box17503_11_gram622_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run32.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a285))).map Grid.toRows)
private def box17503_11_gram622_run40 : Option (Grid 11) := box17503_11_gram622_run40Rows.map Grid.ofRows
private theorem box17503_11_gram622_run40_eq : (box17503_11_gram622_run32.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a285)) = box17503_11_gram622_run40 := by decide +kernel

private def box17503_11_gram622_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run40.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a3))).map Grid.toRows)
private def box17503_11_gram622_run48 : Option (Grid 11) := box17503_11_gram622_run48Rows.map Grid.ofRows
private theorem box17503_11_gram622_run48_eq : (box17503_11_gram622_run40.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a3)) = box17503_11_gram622_run48 := by decide +kernel

private def box17503_11_gram622_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run48.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180))).map Grid.toRows)
private def box17503_11_gram622_run56 : Option (Grid 11) := box17503_11_gram622_run56Rows.map Grid.ofRows
private theorem box17503_11_gram622_run56_eq : (box17503_11_gram622_run48.bind (run row17503Orientation.signs 8 0x4296a28591a2a082905292a1328182312180)) = box17503_11_gram622_run56 := by decide +kernel

private def box17503_11_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_run56.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_11_gram622_run64 : Option (Grid 11) := box17503_11_gram622_run64Rows.map Grid.ofRows
private theorem box17503_11_gram622_run64_eq : (box17503_11_gram622_run56.bind (run row17503Orientation.signs 1 0x4296)) = box17503_11_gram622_run64 := by decide +kernel

private theorem box17503_11_gram622_run : box17503_11_gram620_right.bind (run row17503Orientation.signs 65 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a89081a0419041218091a8a08140818031) = box17503_11_gram622_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a89081a0419041218091a8a08140818031 box17503_11_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a8 box17503_11_gram622_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a285823121803210 box17503_11_gram622_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a082 box17503_11_gram622_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a2 box17503_11_gram622_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a285 box17503_11_gram622_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a3 box17503_11_gram622_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x4296a28591a2a082905292a1328182312180 box17503_11_gram622_run56_eq (box17503_11_gram622_run64_eq))))))))

private def box17503_11_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram622_run64 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram622_left : Option (Grid 11) := box17503_11_gram622_leftRows.map Grid.ofRows
private theorem box17503_11_gram622_left_eq : splitChild? row17503Orientation.signs box17503_11_gram622_run64 0 0 1 10 (136994537865100) false = box17503_11_gram622_left := by decide +kernel

private def box17503_11_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram622_run64 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram622_right : Option (Grid 11) := box17503_11_gram622_rightRows.map Grid.ofRows
private theorem box17503_11_gram622_right_eq : splitChild? row17503Orientation.signs box17503_11_gram622_run64 0 0 1 10 (136994537865100) true = box17503_11_gram622_right := by decide +kernel

private def box17503_11_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_left.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a265926452428095a354a2659284a192a1a321a9804280))).map Grid.toRows)
private def box17503_11_gram623_run0 : Option (Grid 11) := box17503_11_gram623_run0Rows.map Grid.ofRows
private theorem box17503_11_gram623_run0_eq : (box17503_11_gram622_left.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a265926452428095a354a2659284a192a1a321a9804280)) = box17503_11_gram623_run0 := by decide +kernel

private def box17503_11_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram623_run0.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a2659264524280))).map Grid.toRows)
private def box17503_11_gram623_run8 : Option (Grid 11) := box17503_11_gram623_run8Rows.map Grid.ofRows
private theorem box17503_11_gram623_run8_eq : (box17503_11_gram623_run0.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a2659264524280)) = box17503_11_gram623_run8 := by decide +kernel

private def box17503_11_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram623_run8.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a121808240))).map Grid.toRows)
private def box17503_11_gram623_run16 : Option (Grid 11) := box17503_11_gram623_run16Rows.map Grid.ofRows
private theorem box17503_11_gram623_run16_eq : (box17503_11_gram623_run8.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a121808240)) = box17503_11_gram623_run16 := by decide +kernel

private def box17503_11_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram623_run16.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a1726164804280218082404296))).map Grid.toRows)
private def box17503_11_gram623_run24 : Option (Grid 11) := box17503_11_gram623_run24Rows.map Grid.ofRows
private theorem box17503_11_gram623_run24_eq : (box17503_11_gram623_run16.bind (run row17503Orientation.signs 8 0x21766194649264829172976292a172a1726164804280218082404296)) = box17503_11_gram623_run24 := by decide +kernel

private def box17503_11_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram623_run24.bind (run row17503Orientation.signs 6 0x217661946492648291729762))).map Grid.toRows)
private def box17503_11_gram623_run32 : Option (Grid 11) := box17503_11_gram623_run32Rows.map Grid.ofRows
private theorem box17503_11_gram623_run32_eq : (box17503_11_gram623_run24.bind (run row17503Orientation.signs 6 0x217661946492648291729762)) = box17503_11_gram623_run32 := by decide +kernel

private theorem box17503_11_gram623_run : box17503_11_gram622_left.bind (run row17503Orientation.signs 38 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a265926452428095a354a2659284a192a1a321a9804280) = box17503_11_gram623_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a265926452428095a354a2659284a192a1a321a9804280 box17503_11_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a2659264524280 box17503_11_gram623_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a121808240 box17503_11_gram623_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194649264829172976292a172a1726164804280218082404296 box17503_11_gram623_run24_eq (box17503_11_gram623_run32_eq))))

def box17503_11_gram623 : Tree 11 := .close 38 0x21766194649264829172976292a172a172616480428021808240429682a5a28561948692645292a12180824061207296429654a291a265926452428095a354a2659284a192a1a321a9804280
private theorem box17503_11_gram623_checked : box17503_11_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram622_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram623_run (by decide +kernel)

private def box17503_11_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram622_right.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a192a19381a0818231a321a98021803210))).map Grid.toRows)
private def box17503_11_gram624_run0 : Option (Grid 11) := box17503_11_gram624_run0Rows.map Grid.ofRows
private theorem box17503_11_gram624_run0_eq : (box17503_11_gram622_right.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a192a19381a0818231a321a98021803210)) = box17503_11_gram624_run0 := by decide +kernel

private def box17503_11_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram624_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a1))).map Grid.toRows)
private def box17503_11_gram624_run8 : Option (Grid 11) := box17503_11_gram624_run8Rows.map Grid.ofRows
private theorem box17503_11_gram624_run8_eq : (box17503_11_gram624_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a1)) = box17503_11_gram624_run8 := by decide +kernel

private def box17503_11_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram624_run8.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9))).map Grid.toRows)
private def box17503_11_gram624_run16 : Option (Grid 11) := box17503_11_gram624_run16Rows.map Grid.ofRows
private theorem box17503_11_gram624_run16_eq : (box17503_11_gram624_run8.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9)) = box17503_11_gram624_run16 := by decide +kernel

private def box17503_11_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram624_run16.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152))).map Grid.toRows)
private def box17503_11_gram624_run24 : Option (Grid 11) := box17503_11_gram624_run24Rows.map Grid.ofRows
private theorem box17503_11_gram624_run24_eq : (box17503_11_gram624_run16.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152)) = box17503_11_gram624_run24 := by decide +kernel

private def box17503_11_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram624_run24.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a9804280))).map Grid.toRows)
private def box17503_11_gram624_run32 : Option (Grid 11) := box17503_11_gram624_run32Rows.map Grid.ofRows
private theorem box17503_11_gram624_run32_eq : (box17503_11_gram624_run24.bind (run row17503Orientation.signs 8 0xa42121808240842021a9429682a5a28564524081827172618490a9804280)) = box17503_11_gram624_run32 := by decide +kernel

private def box17503_11_gram624_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram624_run32.bind (run row17503Orientation.signs 7 0xa42121808240842021a9429682a5))).map Grid.toRows)
private def box17503_11_gram624_run40 : Option (Grid 11) := box17503_11_gram624_run40Rows.map Grid.ofRows
private theorem box17503_11_gram624_run40_eq : (box17503_11_gram624_run32.bind (run row17503Orientation.signs 7 0xa42121808240842021a9429682a5)) = box17503_11_gram624_run40 := by decide +kernel

private theorem box17503_11_gram624_run : box17503_11_gram622_right.bind (run row17503Orientation.signs 47 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a192a19381a0818231a321a98021803210) = box17503_11_gram624_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a192a19381a0818231a321a98021803210 box17503_11_gram624_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a1 box17503_11_gram624_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9 box17503_11_gram624_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152 box17503_11_gram624_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa42121808240842021a9429682a5a28564524081827172618490a9804280 box17503_11_gram624_run32_eq (box17503_11_gram624_run40_eq)))))

def box17503_11_gram624 : Tree 11 := .close 47 0xa42121808240842021a9429682a5a28564524081827172618490a98042802180729682a5a285619491a265926152905292a190818231a9802180321064a9519882a5a28591a495a3a692659284a192a19381a0818231a321a98021803210
private theorem box17503_11_gram624_checked : box17503_11_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram622_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram624_run (by decide +kernel)

def box17503_11_gram622 : Tree 11 := .split 65 0x4296a28591a2a082905292a1328182312180321064a953a850a882a5a385a28595a38231a3212180321053a882a5a385a28593818231a3212180321082a5a28591a232818231a9802180321082a5a285a08282312180321082a5a2858231218032108231218082a5a28582314210321053a89081a0419041218091a8a08140818031 1 10 (136994537865100) box17503_11_gram623 box17503_11_gram624
private theorem box17503_11_gram622_checked : box17503_11_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram620_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram622_run box17503_11_gram622_left_eq box17503_11_gram622_right_eq box17503_11_gram623_checked box17503_11_gram624_checked

def box17503_11_gram620 : Tree 11 := .split 0 0x0 1 8 (78286765506018) box17503_11_gram621 box17503_11_gram622
private theorem box17503_11_gram620_checked : box17503_11_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram616_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram620_run box17503_11_gram620_left_eq box17503_11_gram620_right_eq box17503_11_gram621_checked box17503_11_gram622_checked

def box17503_11_gram616 : Tree 11 := .split 2 0x91a484a1 8 10 (-174423483979418) box17503_11_gram617 box17503_11_gram620
private theorem box17503_11_gram616_checked : box17503_11_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram608_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram616_run box17503_11_gram616_left_eq box17503_11_gram616_right_eq box17503_11_gram617_checked box17503_11_gram620_checked

def box17503_11_gram608 : Tree 11 := .split 1 0x8031 1 10 (124518222493661) box17503_11_gram609 box17503_11_gram616
private theorem box17503_11_gram608_checked : box17503_11_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram598_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram608_run box17503_11_gram608_left_eq box17503_11_gram608_right_eq box17503_11_gram609_checked box17503_11_gram616_checked

def box17503_11_gram598 : Tree 11 := .split 6 0x82a5a28582a5a28582a5a285 1 8 (54068895662763) box17503_11_gram599 box17503_11_gram608
theorem box17503_11_gram598_checked : box17503_11_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram597_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram598_run box17503_11_gram598_left_eq box17503_11_gram598_right_eq box17503_11_gram599_checked box17503_11_gram608_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
