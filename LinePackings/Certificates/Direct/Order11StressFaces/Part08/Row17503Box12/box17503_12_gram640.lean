module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram639_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_12_gram640_run0 : Option (Grid 11) := box17503_12_gram640_run0Rows.map Grid.ofRows
private theorem box17503_12_gram640_run0_eq : (box17503_12_gram639_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5)) = box17503_12_gram640_run0 := by decide +kernel

private theorem box17503_12_gram640_run : box17503_12_gram639_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5) = box17503_12_gram640_run0 :=
  box17503_12_gram640_run0_eq

private def box17503_12_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram640_run0 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram640_left : Option (Grid 11) := box17503_12_gram640_leftRows.map Grid.ofRows
private theorem box17503_12_gram640_left_eq : splitChild? row17503Orientation.signs box17503_12_gram640_run0 0 0 1 8 (55018027423748) false = box17503_12_gram640_left := by decide +kernel

private def box17503_12_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram640_run0 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram640_right : Option (Grid 11) := box17503_12_gram640_rightRows.map Grid.ofRows
private theorem box17503_12_gram640_right_eq : splitChild? row17503Orientation.signs box17503_12_gram640_run0 0 0 1 8 (55018027423748) true = box17503_12_gram640_right := by decide +kernel

private def box17503_12_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram640_left.bind (run row17503Orientation.signs 3 0x618387312180))).map Grid.toRows)
private def box17503_12_gram641_run0 : Option (Grid 11) := box17503_12_gram641_run0Rows.map Grid.ofRows
private theorem box17503_12_gram641_run0_eq : (box17503_12_gram640_left.bind (run row17503Orientation.signs 3 0x618387312180)) = box17503_12_gram641_run0 := by decide +kernel

private theorem box17503_12_gram641_run : box17503_12_gram640_left.bind (run row17503Orientation.signs 3 0x618387312180) = box17503_12_gram641_run0 :=
  box17503_12_gram641_run0_eq

private def box17503_12_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram641_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
private def box17503_12_gram641_left : Option (Grid 11) := box17503_12_gram641_leftRows.map Grid.ofRows
private theorem box17503_12_gram641_left_eq : splitChild? row17503Orientation.signs box17503_12_gram641_run0 0 0 1 10 (125243122861795) false = box17503_12_gram641_left := by decide +kernel

private def box17503_12_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram641_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
private def box17503_12_gram641_right : Option (Grid 11) := box17503_12_gram641_rightRows.map Grid.ofRows
private theorem box17503_12_gram641_right_eq : splitChild? row17503Orientation.signs box17503_12_gram641_run0 0 0 1 10 (125243122861795) true = box17503_12_gram641_right := by decide +kernel

private def box17503_12_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram641_left.bind (run row17503Orientation.signs 8 0x408184a0a041408184a0a041408184a1))).map Grid.toRows)
private def box17503_12_gram642_run0 : Option (Grid 11) := box17503_12_gram642_run0Rows.map Grid.ofRows
private theorem box17503_12_gram642_run0_eq : (box17503_12_gram641_left.bind (run row17503Orientation.signs 8 0x408184a0a041408184a0a041408184a1)) = box17503_12_gram642_run0 := by decide +kernel

private theorem box17503_12_gram642_run : box17503_12_gram641_left.bind (run row17503Orientation.signs 8 0x408184a0a041408184a0a041408184a1) = box17503_12_gram642_run0 :=
  box17503_12_gram642_run0_eq

private def box17503_12_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram642_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram642_left : Option (Grid 11) := box17503_12_gram642_leftRows.map Grid.ofRows
private theorem box17503_12_gram642_left_eq : splitChild? row17503Orientation.signs box17503_12_gram642_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram642_left := by decide +kernel

private def box17503_12_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram642_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram642_right : Option (Grid 11) := box17503_12_gram642_rightRows.map Grid.ofRows
private theorem box17503_12_gram642_right_eq : splitChild? row17503Orientation.signs box17503_12_gram642_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram642_right := by decide +kernel

private def box17503_12_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram642_left.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041428082a5a28582544281408184a04210))).map Grid.toRows)
private def box17503_12_gram643_run0 : Option (Grid 11) := box17503_12_gram643_run0Rows.map Grid.ofRows
private theorem box17503_12_gram643_run0_eq : (box17503_12_gram642_left.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041428082a5a28582544281408184a04210)) = box17503_12_gram643_run0 := by decide +kernel

private def box17503_12_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram643_run0.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041))).map Grid.toRows)
private def box17503_12_gram643_run8 : Option (Grid 11) := box17503_12_gram643_run8Rows.map Grid.ofRows
private theorem box17503_12_gram643_run8_eq : (box17503_12_gram643_run0.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041)) = box17503_12_gram643_run8 := by decide +kernel

private def box17503_12_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram643_run8.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a140818671))).map Grid.toRows)
private def box17503_12_gram643_run16 : Option (Grid 11) := box17503_12_gram643_run16Rows.map Grid.ofRows
private theorem box17503_12_gram643_run16_eq : (box17503_12_gram643_run8.bind (run row17503Orientation.signs 8 0x4296648292a182a1a98042802180642082a5a285608482a140818671)) = box17503_12_gram643_run16 := by decide +kernel

private def box17503_12_gram643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram643_run16.bind (run row17503Orientation.signs 6 0x4296648292a182a1a9804280))).map Grid.toRows)
private def box17503_12_gram643_run24 : Option (Grid 11) := box17503_12_gram643_run24Rows.map Grid.ofRows
private theorem box17503_12_gram643_run24_eq : (box17503_12_gram643_run16.bind (run row17503Orientation.signs 6 0x4296648292a182a1a9804280)) = box17503_12_gram643_run24 := by decide +kernel

private theorem box17503_12_gram643_run : box17503_12_gram642_left.bind (run row17503Orientation.signs 30 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041428082a5a28582544281408184a04210) = box17503_12_gram643_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041428082a5a28582544281408184a04210 box17503_12_gram643_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041 box17503_12_gram643_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4296648292a182a1a98042802180642082a5a285608482a140818671 box17503_12_gram643_run16_eq (box17503_12_gram643_run24_eq)))

def box17503_12_gram643 : Tree 11 := .close 30 0x4296648292a182a1a98042802180642082a5a285608482a14081867184a042a0218082a5a2858254a081a041428082a5a28582544281408184a04210
private theorem box17503_12_gram643_checked : box17503_12_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram642_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram643_run (by decide +kernel)

private def box17503_12_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram642_right.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a98021808240421082a54081904184a042a0a081))).map Grid.toRows)
private def box17503_12_gram644_run0 : Option (Grid 11) := box17503_12_gram644_run0Rows.map Grid.ofRows
private theorem box17503_12_gram644_run0_eq : (box17503_12_gram642_right.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a98021808240421082a54081904184a042a0a081)) = box17503_12_gram644_run0 := by decide +kernel

private def box17503_12_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram644_run0.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a9802180))).map Grid.toRows)
private def box17503_12_gram644_run8 : Option (Grid 11) := box17503_12_gram644_run8Rows.map Grid.ofRows
private theorem box17503_12_gram644_run8_eq : (box17503_12_gram644_run0.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a9802180)) = box17503_12_gram644_run8 := by decide +kernel

private def box17503_12_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram644_run8.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a285))).map Grid.toRows)
private def box17503_12_gram644_run16 : Option (Grid 11) := box17503_12_gram644_run16Rows.map Grid.ofRows
private theorem box17503_12_gram644_run16_eq : (box17503_12_gram644_run8.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a285)) = box17503_12_gram644_run16 := by decide +kernel

private def box17503_12_gram644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram644_run16.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a1))).map Grid.toRows)
private def box17503_12_gram644_run24 : Option (Grid 11) := box17503_12_gram644_run24Rows.map Grid.ofRows
private theorem box17503_12_gram644_run24_eq : (box17503_12_gram644_run16.bind (run row17503Orientation.signs 8 0x80424281408184a021a08420429682a5a28581a280a26482a08292a1)) = box17503_12_gram644_run24 := by decide +kernel

private def box17503_12_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram644_run24.bind (run row17503Orientation.signs 6 0x80424281408184a021a08420))).map Grid.toRows)
private def box17503_12_gram644_run32 : Option (Grid 11) := box17503_12_gram644_run32Rows.map Grid.ofRows
private theorem box17503_12_gram644_run32_eq : (box17503_12_gram644_run24.bind (run row17503Orientation.signs 6 0x80424281408184a021a08420)) = box17503_12_gram644_run32 := by decide +kernel

private theorem box17503_12_gram644_run : box17503_12_gram642_right.bind (run row17503Orientation.signs 38 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a98021808240421082a54081904184a042a0a081) = box17503_12_gram644_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a98021808240421082a54081904184a042a0a081 box17503_12_gram644_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a9802180 box17503_12_gram644_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a285 box17503_12_gram644_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80424281408184a021a08420429682a5a28581a280a26482a08292a1 box17503_12_gram644_run24_eq (box17503_12_gram644_run32_eq))))

def box17503_12_gram644 : Tree 11 := .close 38 0x80424281408184a021a08420429682a5a28581a280a26482a08292a182a0a98042802180642021a882a5a28591a49084608482a142818671a98021808240421082a54081904184a042a0a081
private theorem box17503_12_gram644_checked : box17503_12_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram642_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram644_run (by decide +kernel)

def box17503_12_gram642 : Tree 11 := .split 8 0x408184a0a041408184a0a041408184a1 8 10 (-174951694146126) box17503_12_gram643 box17503_12_gram644
private theorem box17503_12_gram642_checked : box17503_12_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram641_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram642_run box17503_12_gram642_left_eq box17503_12_gram642_right_eq box17503_12_gram643_checked box17503_12_gram644_checked

private def box17503_12_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram641_right.bind (run row17503Orientation.signs 8 0xa980a04190414310408191a484a1a371))).map Grid.toRows)
private def box17503_12_gram645_run0 : Option (Grid 11) := box17503_12_gram645_run0Rows.map Grid.ofRows
private theorem box17503_12_gram645_run0_eq : (box17503_12_gram641_right.bind (run row17503Orientation.signs 8 0xa980a04190414310408191a484a1a371)) = box17503_12_gram645_run0 := by decide +kernel

private theorem box17503_12_gram645_run : box17503_12_gram641_right.bind (run row17503Orientation.signs 8 0xa980a04190414310408191a484a1a371) = box17503_12_gram645_run0 :=
  box17503_12_gram645_run0_eq

private def box17503_12_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram645_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram645_left : Option (Grid 11) := box17503_12_gram645_leftRows.map Grid.ofRows
private theorem box17503_12_gram645_left_eq : splitChild? row17503Orientation.signs box17503_12_gram645_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram645_left := by decide +kernel

private def box17503_12_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram645_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram645_right : Option (Grid 11) := box17503_12_gram645_rightRows.map Grid.ofRows
private theorem box17503_12_gram645_right_eq : splitChild? row17503Orientation.signs box17503_12_gram645_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram645_right := by decide +kernel

private def box17503_12_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram645_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a08442814081904184a04210a084408184a0))).map Grid.toRows)
private def box17503_12_gram646_run0 : Option (Grid 11) := box17503_12_gram646_run0Rows.map Grid.ofRows
private theorem box17503_12_gram646_run0_eq : (box17503_12_gram645_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a08442814081904184a04210a084408184a0)) = box17503_12_gram646_run0 := by decide +kernel

private def box17503_12_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram646_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a084))).map Grid.toRows)
private def box17503_12_gram646_run8 : Option (Grid 11) := box17503_12_gram646_run8Rows.map Grid.ofRows
private theorem box17503_12_gram646_run8_eq : (box17503_12_gram646_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a084)) = box17503_12_gram646_run8 := by decide +kernel

private def box17503_12_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram646_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5))).map Grid.toRows)
private def box17503_12_gram646_run16 : Option (Grid 11) := box17503_12_gram646_run16Rows.map Grid.ofRows
private theorem box17503_12_gram646_run16_eq : (box17503_12_gram646_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5)) = box17503_12_gram646_run16 := by decide +kernel

private def box17503_12_gram646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram646_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a46194918460848254))).map Grid.toRows)
private def box17503_12_gram646_run24 : Option (Grid 11) := box17503_12_gram646_run24Rows.map Grid.ofRows
private theorem box17503_12_gram646_run24_eq : (box17503_12_gram646_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a46194918460848254)) = box17503_12_gram646_run24 := by decide +kernel

private def box17503_12_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram646_run24.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420))).map Grid.toRows)
private def box17503_12_gram646_run32 : Option (Grid 11) := box17503_12_gram646_run32Rows.map Grid.ofRows
private theorem box17503_12_gram646_run32_eq : (box17503_12_gram646_run24.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420)) = box17503_12_gram646_run32 := by decide +kernel

private theorem box17503_12_gram646_run : box17503_12_gram645_left.bind (run row17503Orientation.signs 40 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a08442814081904184a04210a084408184a0) = box17503_12_gram646_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a08442814081904184a04210a084408184a0 box17503_12_gram646_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a084 box17503_12_gram646_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5 box17503_12_gram646_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8420429682a5a2856482867182406420429682a5a28592a46194918460848254 box17503_12_gram646_run24_eq (box17503_12_gram646_run32_eq))))

def box17503_12_gram646 : Tree 11 := .close 40 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0a9804280612064a982a5a2858254a041904184a0a9804280a08442814081904184a04210a084408184a0
private theorem box17503_12_gram646_checked : box17503_12_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram645_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram646_run (by decide +kernel)

private def box17503_12_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram645_right.bind (run row17503Orientation.signs 2 0x518353a8))).map Grid.toRows)
private def box17503_12_gram647_run0 : Option (Grid 11) := box17503_12_gram647_run0Rows.map Grid.ofRows
private theorem box17503_12_gram647_run0_eq : (box17503_12_gram645_right.bind (run row17503Orientation.signs 2 0x518353a8)) = box17503_12_gram647_run0 := by decide +kernel

private theorem box17503_12_gram647_run : box17503_12_gram645_right.bind (run row17503Orientation.signs 2 0x518353a8) = box17503_12_gram647_run0 :=
  box17503_12_gram647_run0_eq

private def box17503_12_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram647_run0 0 0 1 8 (30886702029658) false).map Grid.toRows)
private def box17503_12_gram647_left : Option (Grid 11) := box17503_12_gram647_leftRows.map Grid.ofRows
private theorem box17503_12_gram647_left_eq : splitChild? row17503Orientation.signs box17503_12_gram647_run0 0 0 1 8 (30886702029658) false = box17503_12_gram647_left := by decide +kernel

private def box17503_12_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram647_run0 0 0 1 8 (30886702029658) true).map Grid.toRows)
private def box17503_12_gram647_right : Option (Grid 11) := box17503_12_gram647_rightRows.map Grid.ofRows
private theorem box17503_12_gram647_right_eq : splitChild? row17503Orientation.signs box17503_12_gram647_run0 0 0 1 8 (30886702029658) true = box17503_12_gram647_right := by decide +kernel

private def box17503_12_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram647_left.bind (run row17503Orientation.signs 8 0xa840842042964281a08140819271a041843164802180431042109781728140818671804187318431))).map Grid.toRows)
private def box17503_12_gram648_run0 : Option (Grid 11) := box17503_12_gram648_run0Rows.map Grid.ofRows
private theorem box17503_12_gram648_run0_eq : (box17503_12_gram647_left.bind (run row17503Orientation.signs 8 0xa840842042964281a08140819271a041843164802180431042109781728140818671804187318431)) = box17503_12_gram648_run0 := by decide +kernel

private def box17503_12_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram648_run0.bind (run row17503Orientation.signs 8 0xa840842042964281a08140819271a0418431648021804310))).map Grid.toRows)
private def box17503_12_gram648_run8 : Option (Grid 11) := box17503_12_gram648_run8Rows.map Grid.ofRows
private theorem box17503_12_gram648_run8_eq : (box17503_12_gram648_run0.bind (run row17503Orientation.signs 8 0xa840842042964281a08140819271a0418431648021804310)) = box17503_12_gram648_run8 := by decide +kernel

private def box17503_12_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram648_run8.bind (run row17503Orientation.signs 4 0xa840842042964281))).map Grid.toRows)
private def box17503_12_gram648_run16 : Option (Grid 11) := box17503_12_gram648_run16Rows.map Grid.ofRows
private theorem box17503_12_gram648_run16_eq : (box17503_12_gram648_run8.bind (run row17503Orientation.signs 4 0xa840842042964281)) = box17503_12_gram648_run16 := by decide +kernel

private theorem box17503_12_gram648_run : box17503_12_gram647_left.bind (run row17503Orientation.signs 20 0xa840842042964281a08140819271a041843164802180431042109781728140818671804187318431) = box17503_12_gram648_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa840842042964281a08140819271a041843164802180431042109781728140818671804187318431 box17503_12_gram648_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa840842042964281a08140819271a0418431648021804310 box17503_12_gram648_run8_eq (box17503_12_gram648_run16_eq))

def box17503_12_gram648 : Tree 11 := .close 20 0xa840842042964281a08140819271a041843164802180431042109781728140818671804187318431
private theorem box17503_12_gram648_checked : box17503_12_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram647_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram648_run (by decide +kernel)

private def box17503_12_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram647_right.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a980218043104210608484a192a1908140818671873180312180))).map Grid.toRows)
private def box17503_12_gram649_run0 : Option (Grid 11) := box17503_12_gram649_run0Rows.map Grid.ofRows
private theorem box17503_12_gram649_run0_eq : (box17503_12_gram647_right.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a980218043104210608484a192a1908140818671873180312180)) = box17503_12_gram649_run0 := by decide +kernel

private def box17503_12_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram649_run0.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a9802180431042106084))).map Grid.toRows)
private def box17503_12_gram649_run8 : Option (Grid 11) := box17503_12_gram649_run8Rows.map Grid.ofRows
private theorem box17503_12_gram649_run8_eq : (box17503_12_gram649_run0.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a9802180431042106084)) = box17503_12_gram649_run8 := by decide +kernel

private def box17503_12_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram649_run8.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a081))).map Grid.toRows)
private def box17503_12_gram649_run16 : Option (Grid 11) := box17503_12_gram649_run16Rows.map Grid.ofRows
private theorem box17503_12_gram649_run16_eq : (box17503_12_gram649_run8.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a081)) = box17503_12_gram649_run16 := by decide +kernel

private def box17503_12_gram649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram649_run16.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a8))).map Grid.toRows)
private def box17503_12_gram649_run24 : Option (Grid 11) := box17503_12_gram649_run24Rows.map Grid.ofRows
private theorem box17503_12_gram649_run24_eq : (box17503_12_gram649_run16.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a8)) = box17503_12_gram649_run24 := by decide +kernel

private def box17503_12_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram649_run24.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081))).map Grid.toRows)
private def box17503_12_gram649_run32 : Option (Grid 11) := box17503_12_gram649_run32Rows.map Grid.ofRows
private theorem box17503_12_gram649_run32_eq : (box17503_12_gram649_run24.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081)) = box17503_12_gram649_run32 := by decide +kernel

private def box17503_12_gram649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram649_run32.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a28561946084))).map Grid.toRows)
private def box17503_12_gram649_run40 : Option (Grid 11) := box17503_12_gram649_run40Rows.map Grid.ofRows
private theorem box17503_12_gram649_run40_eq : (box17503_12_gram649_run32.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a28561946084)) = box17503_12_gram649_run40 := by decide +kernel

private def box17503_12_gram649_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram649_run40.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180))).map Grid.toRows)
private def box17503_12_gram649_run48 : Option (Grid 11) := box17503_12_gram649_run48Rows.map Grid.ofRows
private theorem box17503_12_gram649_run48_eq : (box17503_12_gram649_run40.bind (run row17503Orientation.signs 8 0xa164a6926492648261826152867184a092a082a042a042802180)) = box17503_12_gram649_run48 := by decide +kernel

private def box17503_12_gram649_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram649_run48.bind (run row17503Orientation.signs 5 0xa164a692649264826182))).map Grid.toRows)
private def box17503_12_gram649_run56 : Option (Grid 11) := box17503_12_gram649_run56Rows.map Grid.ofRows
private theorem box17503_12_gram649_run56_eq : (box17503_12_gram649_run48.bind (run row17503Orientation.signs 5 0xa164a692649264826182)) = box17503_12_gram649_run56 := by decide +kernel

private theorem box17503_12_gram649_run : box17503_12_gram647_right.bind (run row17503Orientation.signs 61 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a980218043104210608484a192a1908140818671873180312180) = box17503_12_gram649_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a980218043104210608484a192a1908140818671873180312180 box17503_12_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a9802180431042106084 box17503_12_gram649_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a081 box17503_12_gram649_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a8 box17503_12_gram649_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081 box17503_12_gram649_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a28561946084 box17503_12_gram649_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa164a6926492648261826152867184a092a082a042a042802180 box17503_12_gram649_run48_eq (box17503_12_gram649_run56_eq)))))))

def box17503_12_gram649 : Tree 11 := .close 61 0xa164a6926492648261826152867184a092a082a042a042802180a94065206420612082a5a2856194608491a290a250a2605292a182a1a2819081408184a082a042a02180a940642050a882a5a28591a48254906292814281a0814081a0418431a980218043104210608484a192a1908140818671873180312180
private theorem box17503_12_gram649_checked : box17503_12_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram647_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram649_run (by decide +kernel)

def box17503_12_gram647 : Tree 11 := .split 2 0x518353a8 1 8 (30886702029658) box17503_12_gram648 box17503_12_gram649
private theorem box17503_12_gram647_checked : box17503_12_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram645_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram647_run box17503_12_gram647_left_eq box17503_12_gram647_right_eq box17503_12_gram648_checked box17503_12_gram649_checked

def box17503_12_gram645 : Tree 11 := .split 8 0xa980a04190414310408191a484a1a371 8 10 (-174951694146126) box17503_12_gram646 box17503_12_gram647
private theorem box17503_12_gram645_checked : box17503_12_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram641_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram645_run box17503_12_gram645_left_eq box17503_12_gram645_right_eq box17503_12_gram646_checked box17503_12_gram647_checked

def box17503_12_gram641 : Tree 11 := .split 3 0x618387312180 1 10 (125243122861795) box17503_12_gram642 box17503_12_gram645
private theorem box17503_12_gram641_checked : box17503_12_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram640_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram641_run box17503_12_gram641_left_eq box17503_12_gram641_right_eq box17503_12_gram642_checked box17503_12_gram645_checked

private def box17503_12_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram640_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram650_run0 : Option (Grid 11) := box17503_12_gram650_run0Rows.map Grid.ofRows
private theorem box17503_12_gram650_run0_eq : (box17503_12_gram640_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram650_run0 := by decide +kernel

private theorem box17503_12_gram650_run : box17503_12_gram640_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram650_run0 :=
  box17503_12_gram650_run0_eq

private def box17503_12_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram650_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
private def box17503_12_gram650_left : Option (Grid 11) := box17503_12_gram650_leftRows.map Grid.ofRows
private theorem box17503_12_gram650_left_eq : splitChild? row17503Orientation.signs box17503_12_gram650_run0 0 0 1 10 (125243122861795) false = box17503_12_gram650_left := by decide +kernel

private def box17503_12_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram650_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
private def box17503_12_gram650_right : Option (Grid 11) := box17503_12_gram650_rightRows.map Grid.ofRows
private theorem box17503_12_gram650_right_eq : splitChild? row17503Orientation.signs box17503_12_gram650_run0 0 0 1 10 (125243122861795) true = box17503_12_gram650_right := by decide +kernel

private def box17503_12_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram650_left.bind (run row17503Orientation.signs 7 0x9041a041408184a0a041408184a1))).map Grid.toRows)
private def box17503_12_gram651_run0 : Option (Grid 11) := box17503_12_gram651_run0Rows.map Grid.ofRows
private theorem box17503_12_gram651_run0_eq : (box17503_12_gram650_left.bind (run row17503Orientation.signs 7 0x9041a041408184a0a041408184a1)) = box17503_12_gram651_run0 := by decide +kernel

private theorem box17503_12_gram651_run : box17503_12_gram650_left.bind (run row17503Orientation.signs 7 0x9041a041408184a0a041408184a1) = box17503_12_gram651_run0 :=
  box17503_12_gram651_run0_eq

private def box17503_12_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram651_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram651_left : Option (Grid 11) := box17503_12_gram651_leftRows.map Grid.ofRows
private theorem box17503_12_gram651_left_eq : splitChild? row17503Orientation.signs box17503_12_gram651_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram651_left := by decide +kernel

private def box17503_12_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram651_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram651_right : Option (Grid 11) := box17503_12_gram651_rightRows.map Grid.ofRows
private theorem box17503_12_gram651_right_eq : splitChild? row17503Orientation.signs box17503_12_gram651_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram651_right := by decide +kernel

private def box17503_12_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram651_left.bind (run row17503Orientation.signs 1 0x84a0))).map Grid.toRows)
private def box17503_12_gram652_run0 : Option (Grid 11) := box17503_12_gram652_run0Rows.map Grid.ofRows
private theorem box17503_12_gram652_run0_eq : (box17503_12_gram651_left.bind (run row17503Orientation.signs 1 0x84a0)) = box17503_12_gram652_run0 := by decide +kernel

private theorem box17503_12_gram652_run : box17503_12_gram651_left.bind (run row17503Orientation.signs 1 0x84a0) = box17503_12_gram652_run0 :=
  box17503_12_gram652_run0_eq

private def box17503_12_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram652_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram652_left : Option (Grid 11) := box17503_12_gram652_leftRows.map Grid.ofRows
private theorem box17503_12_gram652_left_eq : splitChild? row17503Orientation.signs box17503_12_gram652_run0 0 0 1 8 (79149352817838) false = box17503_12_gram652_left := by decide +kernel

private def box17503_12_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram652_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram652_right : Option (Grid 11) := box17503_12_gram652_rightRows.map Grid.ofRows
private theorem box17503_12_gram652_right_eq : splitChild? row17503Orientation.signs box17503_12_gram652_run0 0 0 1 8 (79149352817838) true = box17503_12_gram652_right := by decide +kernel

private def box17503_12_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram652_left.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041904184a042804210a081408180312180))).map Grid.toRows)
private def box17503_12_gram653_run0 : Option (Grid 11) := box17503_12_gram653_run0Rows.map Grid.ofRows
private theorem box17503_12_gram653_run0_eq : (box17503_12_gram652_left.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041904184a042804210a081408180312180)) = box17503_12_gram653_run0 := by decide +kernel

private def box17503_12_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram653_run0.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041))).map Grid.toRows)
private def box17503_12_gram653_run8 : Option (Grid 11) := box17503_12_gram653_run8Rows.map Grid.ofRows
private theorem box17503_12_gram653_run8_eq : (box17503_12_gram653_run0.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041)) = box17503_12_gram653_run8 := by decide +kernel

private def box17503_12_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram653_run8.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a9804280))).map Grid.toRows)
private def box17503_12_gram653_run16 : Option (Grid 11) := box17503_12_gram653_run16Rows.map Grid.ofRows
private theorem box17503_12_gram653_run16_eq : (box17503_12_gram653_run8.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a9804280)) = box17503_12_gram653_run16 := by decide +kernel

private def box17503_12_gram653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram653_run16.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a021806120))).map Grid.toRows)
private def box17503_12_gram653_run24 : Option (Grid 11) := box17503_12_gram653_run24Rows.map Grid.ofRows
private theorem box17503_12_gram653_run24_eq : (box17503_12_gram653_run16.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a021806120)) = box17503_12_gram653_run24 := by decide +kernel

private def box17503_12_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram653_run24.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2856194))).map Grid.toRows)
private def box17503_12_gram653_run32 : Option (Grid 11) := box17503_12_gram653_run32Rows.map Grid.ofRows
private theorem box17503_12_gram653_run32_eq : (box17503_12_gram653_run24.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2856194)) = box17503_12_gram653_run32 := by decide +kernel

private def box17503_12_gram653_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram653_run32.bind (run row17503Orientation.signs 4 0x8642867187214280))).map Grid.toRows)
private def box17503_12_gram653_run40 : Option (Grid 11) := box17503_12_gram653_run40Rows.map Grid.ofRows
private theorem box17503_12_gram653_run40_eq : (box17503_12_gram653_run32.bind (run row17503Orientation.signs 4 0x8642867187214280)) = box17503_12_gram653_run40 := by decide +kernel

private theorem box17503_12_gram653_run : box17503_12_gram652_left.bind (run row17503Orientation.signs 44 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041904184a042804210a081408180312180) = box17503_12_gram653_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041904184a042804210a081408180312180 box17503_12_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041 box17503_12_gram653_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a9804280 box17503_12_gram653_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a021806120 box17503_12_gram653_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x86428671872142802180824084207296427682a5a2856194 box17503_12_gram653_run32_eq (box17503_12_gram653_run40_eq)))))

def box17503_12_gram653 : Tree 11 := .close 44 0x86428671872142802180824084207296427682a5a285619491a292a197817281872182a02180612064a9729682a5a28592a482a0a980428082a5a28591849084825474a17481a041904184a042804210a081408180312180
private theorem box17503_12_gram653_checked : box17503_12_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram652_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram653_run (by decide +kernel)

private def box17503_12_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram652_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281908184a042a0218091a8a08140818031))).map Grid.toRows)
private def box17503_12_gram654_run0 : Option (Grid 11) := box17503_12_gram654_run0Rows.map Grid.ofRows
private theorem box17503_12_gram654_run0_eq : (box17503_12_gram652_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281908184a042a0218091a8a08140818031)) = box17503_12_gram654_run0 := by decide +kernel

private def box17503_12_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram654_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281))).map Grid.toRows)
private def box17503_12_gram654_run8 : Option (Grid 11) := box17503_12_gram654_run8Rows.map Grid.ofRows
private theorem box17503_12_gram654_run8_eq : (box17503_12_gram654_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281)) = box17503_12_gram654_run8 := by decide +kernel

private def box17503_12_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram654_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a285825492a1))).map Grid.toRows)
private def box17503_12_gram654_run16 : Option (Grid 11) := box17503_12_gram654_run16Rows.map Grid.ofRows
private theorem box17503_12_gram654_run16_eq : (box17503_12_gram654_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a285825492a1)) = box17503_12_gram654_run16 := by decide +kernel

private def box17503_12_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram654_run16.bind (run row17503Orientation.signs 5 0x629492646492648292a1))).map Grid.toRows)
private def box17503_12_gram654_run24 : Option (Grid 11) := box17503_12_gram654_run24Rows.map Grid.ofRows
private theorem box17503_12_gram654_run24_eq : (box17503_12_gram654_run16.bind (run row17503Orientation.signs 5 0x629492646492648292a1)) = box17503_12_gram654_run24 := by decide +kernel

private theorem box17503_12_gram654_run : box17503_12_gram652_right.bind (run row17503Orientation.signs 29 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281908184a042a0218091a8a08140818031) = box17503_12_gram654_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281908184a042a0218091a8a08140818031 box17503_12_gram654_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281 box17503_12_gram654_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x629492646492648292a1428021808240429682a5a285825492a1 box17503_12_gram654_run16_eq (box17503_12_gram654_run24_eq)))

def box17503_12_gram654 : Tree 11 := .close 29 0x629492646492648292a1428021808240429682a5a285825492a1428064a982a5a2858254a98042804281908184a042a0218091a8a08140818031
private theorem box17503_12_gram654_checked : box17503_12_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram652_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram654_run (by decide +kernel)

def box17503_12_gram652 : Tree 11 := .split 1 0x84a0 1 8 (79149352817838) box17503_12_gram653 box17503_12_gram654
private theorem box17503_12_gram652_checked : box17503_12_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram651_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram652_run box17503_12_gram652_left_eq box17503_12_gram652_right_eq box17503_12_gram653_checked box17503_12_gram654_checked

private theorem box17503_12_gram655_run : box17503_12_gram651_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram651_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram651_right

private def box17503_12_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram651_right 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram655_left : Option (Grid 11) := box17503_12_gram655_leftRows.map Grid.ofRows
private theorem box17503_12_gram655_left_eq : splitChild? row17503Orientation.signs box17503_12_gram651_right 0 0 1 8 (79149352817838) false = box17503_12_gram655_left := by decide +kernel

private def box17503_12_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram651_right 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram655_right : Option (Grid 11) := box17503_12_gram655_rightRows.map Grid.ofRows
private theorem box17503_12_gram655_right_eq : splitChild? row17503Orientation.signs box17503_12_gram651_right 0 0 1 8 (79149352817838) true = box17503_12_gram655_right := by decide +kernel

private def box17503_12_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram655_left.bind (run row17503Orientation.signs 8 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5a285825442804210a081408180312180))).map Grid.toRows)
private def box17503_12_gram656_run0 : Option (Grid 11) := box17503_12_gram656_run0Rows.map Grid.ofRows
private theorem box17503_12_gram656_run0_eq : (box17503_12_gram655_left.bind (run row17503Orientation.signs 8 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5a285825442804210a081408180312180)) = box17503_12_gram656_run0 := by decide +kernel

private def box17503_12_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram656_run0.bind (run row17503Orientation.signs 8 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5))).map Grid.toRows)
private def box17503_12_gram656_run8 : Option (Grid 11) := box17503_12_gram656_run8Rows.map Grid.ofRows
private theorem box17503_12_gram656_run8_eq : (box17503_12_gram656_run0.bind (run row17503Orientation.signs 8 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5)) = box17503_12_gram656_run8 := by decide +kernel

private def box17503_12_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram656_run8.bind (run row17503Orientation.signs 8 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a082))).map Grid.toRows)
private def box17503_12_gram656_run16 : Option (Grid 11) := box17503_12_gram656_run16Rows.map Grid.ofRows
private theorem box17503_12_gram656_run16_eq : (box17503_12_gram656_run8.bind (run row17503Orientation.signs 8 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a082)) = box17503_12_gram656_run16 := by decide +kernel

private def box17503_12_gram656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram656_run16.bind (run row17503Orientation.signs 6 0x8310809490a2a08290814081))).map Grid.toRows)
private def box17503_12_gram656_run24 : Option (Grid 11) := box17503_12_gram656_run24Rows.map Grid.ofRows
private theorem box17503_12_gram656_run24_eq : (box17503_12_gram656_run16.bind (run row17503Orientation.signs 6 0x8310809490a2a08290814081)) = box17503_12_gram656_run24 := by decide +kernel

private theorem box17503_12_gram656_run : box17503_12_gram655_left.bind (run row17503Orientation.signs 30 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5a285825442804210a081408180312180) = box17503_12_gram656_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5a285825442804210a081408180312180 box17503_12_gram656_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5 box17503_12_gram656_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a082 box17503_12_gram656_run16_eq (box17503_12_gram656_run24_eq)))

def box17503_12_gram656 : Tree 11 := .close 30 0x8310809490a2a0829081408184a082a0a98082a5a28590a49182a08292a182a1a281408184a0a980218082a5a285825442804210a081408180312180
private theorem box17503_12_gram656_checked : box17503_12_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram655_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram656_run (by decide +kernel)

private def box17503_12_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram655_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254a98042804210218084a1a08140818031))).map Grid.toRows)
private def box17503_12_gram657_run0 : Option (Grid 11) := box17503_12_gram657_run0Rows.map Grid.ofRows
private theorem box17503_12_gram657_run0_eq : (box17503_12_gram655_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254a98042804210218084a1a08140818031)) = box17503_12_gram657_run0 := by decide +kernel

private def box17503_12_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram657_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254))).map Grid.toRows)
private def box17503_12_gram657_run8 : Option (Grid 11) := box17503_12_gram657_run8Rows.map Grid.ofRows
private theorem box17503_12_gram657_run8_eq : (box17503_12_gram657_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254)) = box17503_12_gram657_run8 := by decide +kernel

private def box17503_12_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram657_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2))).map Grid.toRows)
private def box17503_12_gram657_run16 : Option (Grid 11) := box17503_12_gram657_run16Rows.map Grid.ofRows
private theorem box17503_12_gram657_run16_eq : (box17503_12_gram657_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2)) = box17503_12_gram657_run16 := by decide +kernel

private def box17503_12_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram657_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a0))).map Grid.toRows)
private def box17503_12_gram657_run24 : Option (Grid 11) := box17503_12_gram657_run24Rows.map Grid.ofRows
private theorem box17503_12_gram657_run24_eq : (box17503_12_gram657_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a2858692605292a184a0)) = box17503_12_gram657_run24 := by decide +kernel

private def box17503_12_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram657_run24.bind (run row17503Orientation.signs 4 0x2176619491a272a1))).map Grid.toRows)
private def box17503_12_gram657_run32 : Option (Grid 11) := box17503_12_gram657_run32Rows.map Grid.ofRows
private theorem box17503_12_gram657_run32_eq : (box17503_12_gram657_run24.bind (run row17503Orientation.signs 4 0x2176619491a272a1)) = box17503_12_gram657_run32 := by decide +kernel

private theorem box17503_12_gram657_run : box17503_12_gram655_right.bind (run row17503Orientation.signs 36 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254a98042804210218084a1a08140818031) = box17503_12_gram657_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254a98042804210218084a1a08140818031 box17503_12_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254 box17503_12_gram657_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2 box17503_12_gram657_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x2176619491a272a1648021806120a2858692605292a184a0 box17503_12_gram657_run24_eq (box17503_12_gram657_run32_eq))))

def box17503_12_gram657 : Tree 11 := .close 36 0x2176619491a272a1648021806120a2858692605292a184a082a0a980218050a882a5a28590a491a2a08282a02180a28582a082a5a2858254a98042804210218084a1a08140818031
private theorem box17503_12_gram657_checked : box17503_12_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram655_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram657_run (by decide +kernel)

def box17503_12_gram655 : Tree 11 := .split 0 0x0 1 8 (79149352817838) box17503_12_gram656 box17503_12_gram657
private theorem box17503_12_gram655_checked : box17503_12_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram651_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram655_run box17503_12_gram655_left_eq box17503_12_gram655_right_eq box17503_12_gram656_checked box17503_12_gram657_checked

def box17503_12_gram651 : Tree 11 := .split 7 0x9041a041408184a0a041408184a1 8 10 (-174951694146126) box17503_12_gram652 box17503_12_gram655
private theorem box17503_12_gram651_checked : box17503_12_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram650_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram651_run box17503_12_gram651_left_eq box17503_12_gram651_right_eq box17503_12_gram652_checked box17503_12_gram655_checked

private def box17503_12_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram650_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1))).map Grid.toRows)
private def box17503_12_gram658_run0 : Option (Grid 11) := box17503_12_gram658_run0Rows.map Grid.ofRows
private theorem box17503_12_gram658_run0_eq : (box17503_12_gram650_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1)) = box17503_12_gram658_run0 := by decide +kernel

private theorem box17503_12_gram658_run : box17503_12_gram650_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1) = box17503_12_gram658_run0 :=
  box17503_12_gram658_run0_eq

private def box17503_12_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram658_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram658_left : Option (Grid 11) := box17503_12_gram658_leftRows.map Grid.ofRows
private theorem box17503_12_gram658_left_eq : splitChild? row17503Orientation.signs box17503_12_gram658_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram658_left := by decide +kernel

private def box17503_12_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram658_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram658_right : Option (Grid 11) := box17503_12_gram658_rightRows.map Grid.ofRows
private theorem box17503_12_gram658_right_eq : splitChild? row17503Orientation.signs box17503_12_gram658_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram658_right := by decide +kernel

private def box17503_12_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram658_left.bind (run row17503Orientation.signs 8 0x64a9a9806194a08484a964a9a980908191a887a1408184a0))).map Grid.toRows)
private def box17503_12_gram659_run0 : Option (Grid 11) := box17503_12_gram659_run0Rows.map Grid.ofRows
private theorem box17503_12_gram659_run0_eq : (box17503_12_gram658_left.bind (run row17503Orientation.signs 8 0x64a9a9806194a08484a964a9a980908191a887a1408184a0)) = box17503_12_gram659_run0 := by decide +kernel

private def box17503_12_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram659_run0.bind (run row17503Orientation.signs 4 0x64a9a9806194a084))).map Grid.toRows)
private def box17503_12_gram659_run8 : Option (Grid 11) := box17503_12_gram659_run8Rows.map Grid.ofRows
private theorem box17503_12_gram659_run8_eq : (box17503_12_gram659_run0.bind (run row17503Orientation.signs 4 0x64a9a9806194a084)) = box17503_12_gram659_run8 := by decide +kernel

private theorem box17503_12_gram659_run : box17503_12_gram658_left.bind (run row17503Orientation.signs 12 0x64a9a9806194a08484a964a9a980908191a887a1408184a0) = box17503_12_gram659_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x64a9a9806194a08484a964a9a980908191a887a1408184a0 box17503_12_gram659_run0_eq (box17503_12_gram659_run8_eq)

private def box17503_12_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram659_run8 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram659_left : Option (Grid 11) := box17503_12_gram659_leftRows.map Grid.ofRows
private theorem box17503_12_gram659_left_eq : splitChild? row17503Orientation.signs box17503_12_gram659_run8 0 0 1 8 (79149352817838) false = box17503_12_gram659_left := by decide +kernel

private def box17503_12_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram659_run8 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram659_right : Option (Grid 11) := box17503_12_gram659_rightRows.map Grid.ofRows
private theorem box17503_12_gram659_right_eq : splitChild? row17503Orientation.signs box17503_12_gram659_run8 0 0 1 8 (79149352817838) true = box17503_12_gram659_right := by decide +kernel

private def box17503_12_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram659_left.bind (run row17503Orientation.signs 8 0x42966482428082404210429684a192a14081867180312180))).map Grid.toRows)
private def box17503_12_gram660_run0 : Option (Grid 11) := box17503_12_gram660_run0Rows.map Grid.ofRows
private theorem box17503_12_gram660_run0_eq : (box17503_12_gram659_left.bind (run row17503Orientation.signs 8 0x42966482428082404210429684a192a14081867180312180)) = box17503_12_gram660_run0 := by decide +kernel

private def box17503_12_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram660_run0.bind (run row17503Orientation.signs 4 0x4296648242808240))).map Grid.toRows)
private def box17503_12_gram660_run8 : Option (Grid 11) := box17503_12_gram660_run8Rows.map Grid.ofRows
private theorem box17503_12_gram660_run8_eq : (box17503_12_gram660_run0.bind (run row17503Orientation.signs 4 0x4296648242808240)) = box17503_12_gram660_run8 := by decide +kernel

private theorem box17503_12_gram660_run : box17503_12_gram659_left.bind (run row17503Orientation.signs 12 0x42966482428082404210429684a192a14081867180312180) = box17503_12_gram660_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x42966482428082404210429684a192a14081867180312180 box17503_12_gram660_run0_eq (box17503_12_gram660_run8_eq)

def box17503_12_gram660 : Tree 11 := .close 12 0x42966482428082404210429684a192a14081867180312180
private theorem box17503_12_gram660_checked : box17503_12_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram659_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram660_run (by decide +kernel)

private def box17503_12_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram659_right.bind (run row17503Orientation.signs 8 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a042a0a980218091a8a098a08190818031))).map Grid.toRows)
private def box17503_12_gram661_run0 : Option (Grid 11) := box17503_12_gram661_run0Rows.map Grid.ofRows
private theorem box17503_12_gram661_run0_eq : (box17503_12_gram659_right.bind (run row17503Orientation.signs 8 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a042a0a980218091a8a098a08190818031)) = box17503_12_gram661_run0 := by decide +kernel

private def box17503_12_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram661_run0.bind (run row17503Orientation.signs 8 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a0))).map Grid.toRows)
private def box17503_12_gram661_run8 : Option (Grid 11) := box17503_12_gram661_run8Rows.map Grid.ofRows
private theorem box17503_12_gram661_run8_eq : (box17503_12_gram661_run0.bind (run row17503Orientation.signs 8 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a0)) = box17503_12_gram661_run8 := by decide +kernel

private def box17503_12_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram661_run8.bind (run row17503Orientation.signs 8 0x4296648286714280824064a961a94296))).map Grid.toRows)
private def box17503_12_gram661_run16 : Option (Grid 11) := box17503_12_gram661_run16Rows.map Grid.ofRows
private theorem box17503_12_gram661_run16_eq : (box17503_12_gram661_run8.bind (run row17503Orientation.signs 8 0x4296648286714280824064a961a94296)) = box17503_12_gram661_run16 := by decide +kernel

private theorem box17503_12_gram661_run : box17503_12_gram659_right.bind (run row17503Orientation.signs 24 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a042a0a980218091a8a098a08190818031) = box17503_12_gram661_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a042a0a980218091a8a098a08190818031 box17503_12_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a0 box17503_12_gram661_run8_eq (box17503_12_gram661_run16_eq))

def box17503_12_gram661 : Tree 11 := .close 24 0x4296648286714280824064a961a9429682a5a2856194825492a14281408184a042a0a980218091a8a098a08190818031
private theorem box17503_12_gram661_checked : box17503_12_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram659_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram661_run (by decide +kernel)

def box17503_12_gram659 : Tree 11 := .split 12 0x64a9a9806194a08484a964a9a980908191a887a1408184a0 1 8 (79149352817838) box17503_12_gram660 box17503_12_gram661
private theorem box17503_12_gram659_checked : box17503_12_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram658_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram659_run box17503_12_gram659_left_eq box17503_12_gram659_right_eq box17503_12_gram660_checked box17503_12_gram661_checked

private def box17503_12_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram658_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_12_gram662_run0 : Option (Grid 11) := box17503_12_gram662_run0Rows.map Grid.ofRows
private theorem box17503_12_gram662_run0_eq : (box17503_12_gram658_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_12_gram662_run0 := by decide +kernel

private theorem box17503_12_gram662_run : box17503_12_gram658_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_12_gram662_run0 :=
  box17503_12_gram662_run0_eq

private def box17503_12_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram662_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram662_left : Option (Grid 11) := box17503_12_gram662_leftRows.map Grid.ofRows
private theorem box17503_12_gram662_left_eq : splitChild? row17503Orientation.signs box17503_12_gram662_run0 0 0 1 8 (79149352817838) false = box17503_12_gram662_left := by decide +kernel

private def box17503_12_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram662_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram662_right : Option (Grid 11) := box17503_12_gram662_rightRows.map Grid.ofRows
private theorem box17503_12_gram662_right_eq : splitChild? row17503Orientation.signs box17503_12_gram662_run0 0 0 1 8 (79149352817838) true = box17503_12_gram662_right := by decide +kernel

private def box17503_12_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram662_left.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041a9804280421084a19081408180312180))).map Grid.toRows)
private def box17503_12_gram663_run0 : Option (Grid 11) := box17503_12_gram663_run0Rows.map Grid.ofRows
private theorem box17503_12_gram663_run0_eq : (box17503_12_gram662_left.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041a9804280421084a19081408180312180)) = box17503_12_gram663_run0 := by decide +kernel

private def box17503_12_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram663_run0.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041))).map Grid.toRows)
private def box17503_12_gram663_run8 : Option (Grid 11) := box17503_12_gram663_run8Rows.map Grid.ofRows
private theorem box17503_12_gram663_run8_eq : (box17503_12_gram663_run0.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041)) = box17503_12_gram663_run8 := by decide +kernel

private def box17503_12_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram663_run8.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a0))).map Grid.toRows)
private def box17503_12_gram663_run16 : Option (Grid 11) := box17503_12_gram663_run16Rows.map Grid.ofRows
private theorem box17503_12_gram663_run16_eq : (box17503_12_gram663_run8.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a0)) = box17503_12_gram663_run16 := by decide +kernel

private def box17503_12_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram663_run16.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a04280))).map Grid.toRows)
private def box17503_12_gram663_run24 : Option (Grid 11) := box17503_12_gram663_run24Rows.map Grid.ofRows
private theorem box17503_12_gram663_run24_eq : (box17503_12_gram663_run16.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a04280)) = box17503_12_gram663_run24 := by decide +kernel

private def box17503_12_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram663_run24.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a8))).map Grid.toRows)
private def box17503_12_gram663_run32 : Option (Grid 11) := box17503_12_gram663_run32Rows.map Grid.ofRows
private theorem box17503_12_gram663_run32_eq : (box17503_12_gram663_run24.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5619491a26052642050a8)) = box17503_12_gram663_run32 := by decide +kernel

private def box17503_12_gram663_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram663_run32.bind (run row17503Orientation.signs 4 0x8621218082408420))).map Grid.toRows)
private def box17503_12_gram663_run40 : Option (Grid 11) := box17503_12_gram663_run40Rows.map Grid.ofRows
private theorem box17503_12_gram663_run40_eq : (box17503_12_gram663_run32.bind (run row17503Orientation.signs 4 0x8621218082408420)) = box17503_12_gram663_run40 := by decide +kernel

private theorem box17503_12_gram663_run : box17503_12_gram662_left.bind (run row17503Orientation.signs 44 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041a9804280421084a19081408180312180) = box17503_12_gram663_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041a9804280421084a19081408180312180 box17503_12_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041 box17503_12_gram663_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a0 box17503_12_gram663_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a04280 box17503_12_gram663_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x86212180824084206120429682a5619491a26052642050a8 box17503_12_gram663_run32_eq (box17503_12_gram663_run40_eq)))))

def box17503_12_gram663 : Tree 11 := .close 44 0x86212180824084206120429682a5619491a26052642050a84296a28560848692a08292a182a042802180642082a5a28591a2408184a082a04280218082a5a2858254a0814081a041a9804280421084a19081408180312180
private theorem box17503_12_gram663_checked : box17503_12_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram662_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram663_run (by decide +kernel)

private def box17503_12_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram662_right.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a89081a041218091a884a1a08140818031))).map Grid.toRows)
private def box17503_12_gram664_run0 : Option (Grid 11) := box17503_12_gram664_run0Rows.map Grid.ofRows
private theorem box17503_12_gram664_run0_eq : (box17503_12_gram662_right.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a89081a041218091a884a1a08140818031)) = box17503_12_gram664_run0 := by decide +kernel

private def box17503_12_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram664_run0.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a8))).map Grid.toRows)
private def box17503_12_gram664_run8 : Option (Grid 11) := box17503_12_gram664_run8Rows.map Grid.ofRows
private theorem box17503_12_gram664_run8_eq : (box17503_12_gram664_run0.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a8)) = box17503_12_gram664_run8 := by decide +kernel

private def box17503_12_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram664_run8.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5))).map Grid.toRows)
private def box17503_12_gram664_run16 : Option (Grid 11) := box17503_12_gram664_run16Rows.map Grid.ofRows
private theorem box17503_12_gram664_run16_eq : (box17503_12_gram664_run8.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5)) = box17503_12_gram664_run16 := by decide +kernel

private def box17503_12_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram664_run16.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180))).map Grid.toRows)
private def box17503_12_gram664_run24 : Option (Grid 11) := box17503_12_gram664_run24Rows.map Grid.ofRows
private theorem box17503_12_gram664_run24_eq : (box17503_12_gram664_run16.bind (run row17503Orientation.signs 8 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180)) = box17503_12_gram664_run24 := by decide +kernel

private def box17503_12_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram664_run24.bind (run row17503Orientation.signs 7 0x95a3938153a84296a38591a264a9))).map Grid.toRows)
private def box17503_12_gram664_run32 : Option (Grid 11) := box17503_12_gram664_run32Rows.map Grid.ofRows
private theorem box17503_12_gram664_run32_eq : (box17503_12_gram664_run24.bind (run row17503Orientation.signs 7 0x95a3938153a84296a38591a264a9)) = box17503_12_gram664_run32 := by decide +kernel

private theorem box17503_12_gram664_run : box17503_12_gram662_right.bind (run row17503Orientation.signs 39 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a89081a041218091a884a1a08140818031) = box17503_12_gram664_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a89081a041218091a884a1a08140818031 box17503_12_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a8 box17503_12_gram664_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5 box17503_12_gram664_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180 box17503_12_gram664_run24_eq (box17503_12_gram664_run32_eq))))

private def box17503_12_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram664_run32 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram664_left : Option (Grid 11) := box17503_12_gram664_leftRows.map Grid.ofRows
private theorem box17503_12_gram664_left_eq : splitChild? row17503Orientation.signs box17503_12_gram664_run32 0 0 1 10 (137670265682877) false = box17503_12_gram664_left := by decide +kernel

private def box17503_12_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram664_run32 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram664_right : Option (Grid 11) := box17503_12_gram664_rightRows.map Grid.ofRows
private theorem box17503_12_gram664_right_eq : splitChild? row17503Orientation.signs box17503_12_gram664_run32 0 0 1 10 (137670265682877) true = box17503_12_gram664_right := by decide +kernel

private def box17503_12_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram664_left.bind (run row17503Orientation.signs 7 0x6120a28582549052428050a884a1))).map Grid.toRows)
private def box17503_12_gram665_run0 : Option (Grid 11) := box17503_12_gram665_run0Rows.map Grid.ofRows
private theorem box17503_12_gram665_run0_eq : (box17503_12_gram664_left.bind (run row17503Orientation.signs 7 0x6120a28582549052428050a884a1)) = box17503_12_gram665_run0 := by decide +kernel

private theorem box17503_12_gram665_run : box17503_12_gram664_left.bind (run row17503Orientation.signs 7 0x6120a28582549052428050a884a1) = box17503_12_gram665_run0 :=
  box17503_12_gram665_run0_eq

private def box17503_12_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram665_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram665_left : Option (Grid 11) := box17503_12_gram665_leftRows.map Grid.ofRows
private theorem box17503_12_gram665_left_eq : splitChild? row17503Orientation.signs box17503_12_gram665_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram665_left := by decide +kernel

private def box17503_12_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram665_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram665_right : Option (Grid 11) := box17503_12_gram665_rightRows.map Grid.ofRows
private theorem box17503_12_gram665_right_eq : splitChild? row17503Orientation.signs box17503_12_gram665_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram665_right := by decide +kernel

private def box17503_12_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram665_left.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5619495a391a2a692659284a192a1a980))).map Grid.toRows)
private def box17503_12_gram666_run0 : Option (Grid 11) := box17503_12_gram666_run0Rows.map Grid.ofRows
private theorem box17503_12_gram666_run0_eq : (box17503_12_gram665_left.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5619495a391a2a692659284a192a1a980)) = box17503_12_gram666_run0 := by decide +kernel

private def box17503_12_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram666_run0.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5))).map Grid.toRows)
private def box17503_12_gram666_run8 : Option (Grid 11) := box17503_12_gram666_run8Rows.map Grid.ofRows
private theorem box17503_12_gram666_run8_eq : (box17503_12_gram666_run0.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5)) = box17503_12_gram666_run8 := by decide +kernel

private def box17503_12_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram666_run8.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261))).map Grid.toRows)
private def box17503_12_gram666_run16 : Option (Grid 11) := box17503_12_gram666_run16Rows.map Grid.ofRows
private theorem box17503_12_gram666_run16_eq : (box17503_12_gram666_run8.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261)) = box17503_12_gram666_run16 := by decide +kernel

private def box17503_12_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram666_run16.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a27172618721428021808240842051984296))).map Grid.toRows)
private def box17503_12_gram666_run24 : Option (Grid 11) := box17503_12_gram666_run24Rows.map Grid.ofRows
private theorem box17503_12_gram666_run24_eq : (box17503_12_gram666_run16.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a27172618721428021808240842051984296)) = box17503_12_gram666_run24 := by decide +kernel

private def box17503_12_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram666_run24.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a271))).map Grid.toRows)
private def box17503_12_gram666_run32 : Option (Grid 11) := box17503_12_gram666_run32Rows.map Grid.ofRows
private theorem box17503_12_gram666_run32_eq : (box17503_12_gram666_run24.bind (run row17503Orientation.signs 8 0x9164649264826182615292a18671a271)) = box17503_12_gram666_run32 := by decide +kernel

private theorem box17503_12_gram666_run : box17503_12_gram665_left.bind (run row17503Orientation.signs 40 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5619495a391a2a692659284a192a1a980) = box17503_12_gram666_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5619495a391a2a692659284a192a1a980 box17503_12_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5 box17503_12_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261 box17503_12_gram666_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9164649264826182615292a18671a27172618721428021808240842051984296 box17503_12_gram666_run24_eq (box17503_12_gram666_run32_eq))))

def box17503_12_gram666 : Tree 11 := .close 40 0x9164649264826182615292a18671a2717261872142802180824084205198429682a5a2856194825495a3659261527261a3214280218064a995a85198729682a5619495a391a2a692659284a192a1a980
private theorem box17503_12_gram666_checked : box17503_12_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram665_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram666_run (by decide +kernel)

private def box17503_12_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram665_right.bind (run row17503Orientation.signs 8 0x846242a1849064808620a285608490a28692605292a182a0218050a882a5a28582a1a081))).map Grid.toRows)
private def box17503_12_gram667_run0 : Option (Grid 11) := box17503_12_gram667_run0Rows.map Grid.ofRows
private theorem box17503_12_gram667_run0_eq : (box17503_12_gram665_right.bind (run row17503Orientation.signs 8 0x846242a1849064808620a285608490a28692605292a182a0218050a882a5a28582a1a081)) = box17503_12_gram667_run0 := by decide +kernel

private def box17503_12_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram667_run0.bind (run row17503Orientation.signs 8 0x846242a1849064808620a285608490a286926052))).map Grid.toRows)
private def box17503_12_gram667_run8 : Option (Grid 11) := box17503_12_gram667_run8Rows.map Grid.ofRows
private theorem box17503_12_gram667_run8_eq : (box17503_12_gram667_run0.bind (run row17503Orientation.signs 8 0x846242a1849064808620a285608490a286926052)) = box17503_12_gram667_run8 := by decide +kernel

private def box17503_12_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram667_run8.bind (run row17503Orientation.signs 2 0x846242a1))).map Grid.toRows)
private def box17503_12_gram667_run16 : Option (Grid 11) := box17503_12_gram667_run16Rows.map Grid.ofRows
private theorem box17503_12_gram667_run16_eq : (box17503_12_gram667_run8.bind (run row17503Orientation.signs 2 0x846242a1)) = box17503_12_gram667_run16 := by decide +kernel

private theorem box17503_12_gram667_run : box17503_12_gram665_right.bind (run row17503Orientation.signs 18 0x846242a1849064808620a285608490a28692605292a182a0218050a882a5a28582a1a081) = box17503_12_gram667_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x846242a1849064808620a285608490a28692605292a182a0218050a882a5a28582a1a081 box17503_12_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x846242a1849064808620a285608490a286926052 box17503_12_gram667_run8_eq (box17503_12_gram667_run16_eq))

def box17503_12_gram667 : Tree 11 := .close 18 0x846242a1849064808620a285608490a28692605292a182a0218050a882a5a28582a1a081
private theorem box17503_12_gram667_checked : box17503_12_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram665_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram667_run (by decide +kernel)

def box17503_12_gram665 : Tree 11 := .split 7 0x6120a28582549052428050a884a1 8 10 (-162524551325044) box17503_12_gram666 box17503_12_gram667
private theorem box17503_12_gram665_checked : box17503_12_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram664_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram665_run box17503_12_gram665_left_eq box17503_12_gram665_right_eq box17503_12_gram666_checked box17503_12_gram667_checked

private def box17503_12_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram664_right.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a451a495a3659287a184a192a1a081a321))).map Grid.toRows)
private def box17503_12_gram668_run0 : Option (Grid 11) := box17503_12_gram668_run0Rows.map Grid.ofRows
private theorem box17503_12_gram668_run0_eq : (box17503_12_gram664_right.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a451a495a3659287a184a192a1a081a321)) = box17503_12_gram668_run0 := by decide +kernel

private def box17503_12_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run0.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a4))).map Grid.toRows)
private def box17503_12_gram668_run8 : Option (Grid 11) := box17503_12_gram668_run8Rows.map Grid.ofRows
private theorem box17503_12_gram668_run8_eq : (box17503_12_gram668_run0.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a4)) = box17503_12_gram668_run8 := by decide +kernel

private def box17503_12_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run8.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a193814381))).map Grid.toRows)
private def box17503_12_gram668_run16 : Option (Grid 11) := box17503_12_gram668_run16Rows.map Grid.ofRows
private theorem box17503_12_gram668_run16_eq : (box17503_12_gram668_run8.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a193814381)) = box17503_12_gram668_run16 := by decide +kernel

private def box17503_12_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run16.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a3))).map Grid.toRows)
private def box17503_12_gram668_run24 : Option (Grid 11) := box17503_12_gram668_run24Rows.map Grid.ofRows
private theorem box17503_12_gram668_run24_eq : (box17503_12_gram668_run16.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a3)) = box17503_12_gram668_run24 := by decide +kernel

private def box17503_12_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run24.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a9804280))).map Grid.toRows)
private def box17503_12_gram668_run32 : Option (Grid 11) := box17503_12_gram668_run32Rows.map Grid.ofRows
private theorem box17503_12_gram668_run32_eq : (box17503_12_gram668_run24.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a9804280)) = box17503_12_gram668_run32 := by decide +kernel

private def box17503_12_gram668_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run32.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152))).map Grid.toRows)
private def box17503_12_gram668_run40 : Option (Grid 11) := box17503_12_gram668_run40Rows.map Grid.ofRows
private theorem box17503_12_gram668_run40_eq : (box17503_12_gram668_run32.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152)) = box17503_12_gram668_run40 := by decide +kernel

private def box17503_12_gram668_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run40.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a24142809180218082403240))).map Grid.toRows)
private def box17503_12_gram668_run48 : Option (Grid 11) := box17503_12_gram668_run48Rows.map Grid.ofRows
private theorem box17503_12_gram668_run48_eq : (box17503_12_gram668_run40.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a17281328186717261a24142809180218082403240)) = box17503_12_gram668_run48 := by decide +kernel

private def box17503_12_gram668_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run48.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a172813281))).map Grid.toRows)
private def box17503_12_gram668_run56 : Option (Grid 11) := box17503_12_gram668_run56Rows.map Grid.ofRows
private theorem box17503_12_gram668_run56_eq : (box17503_12_gram668_run48.bind (run row17503Orientation.signs 8 0x21646492619264826182917297626152713292a172813281)) = box17503_12_gram668_run56 := by decide +kernel

private def box17503_12_gram668_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram668_run56.bind (run row17503Orientation.signs 4 0x2164649261926482))).map Grid.toRows)
private def box17503_12_gram668_run64 : Option (Grid 11) := box17503_12_gram668_run64Rows.map Grid.ofRows
private theorem box17503_12_gram668_run64_eq : (box17503_12_gram668_run56.bind (run row17503Orientation.signs 4 0x2164649261926482)) = box17503_12_gram668_run64 := by decide +kernel

private theorem box17503_12_gram668_run : box17503_12_gram664_right.bind (run row17503Orientation.signs 68 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a451a495a3659287a184a192a1a081a321) = box17503_12_gram668_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a451a495a3659287a184a192a1a081a321 box17503_12_gram668_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a4 box17503_12_gram668_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a193814381 box17503_12_gram668_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a3 box17503_12_gram668_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a9804280 box17503_12_gram668_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152 box17503_12_gram668_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x21646492619264826182917297626152713292a17281328186717261a24142809180218082403240 box17503_12_gram668_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x21646492619264826182917297626152713292a172813281 box17503_12_gram668_run56_eq (box17503_12_gram668_run64_eq))))))))

def box17503_12_gram668 : Tree 11 := .close 68 0x21646492619264826182917297626152713292a17281328186717261a241428091802180824032408420429682a5a285619491a264526152905292a14081827172618490a980428021805198729682a5a2856194825495a354a354a291a26592615292a1938143819081a980428053a891a851a850a891a451a495a3659287a184a192a1a081a321
private theorem box17503_12_gram668_checked : box17503_12_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram664_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram668_run (by decide +kernel)

def box17503_12_gram664 : Tree 11 := .split 39 0x95a3938153a84296a38591a264a953a8a385a2858254a321a98042802180321082a5a2858254a08292a1428082a5a285825440818490a9804280421053a89081a041218091a884a1a08140818031 1 10 (137670265682877) box17503_12_gram665 box17503_12_gram668
private theorem box17503_12_gram664_checked : box17503_12_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram662_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram664_run box17503_12_gram664_left_eq box17503_12_gram664_right_eq box17503_12_gram665_checked box17503_12_gram668_checked

def box17503_12_gram662 : Tree 11 := .split 1 0x91a8 1 8 (79149352817838) box17503_12_gram663 box17503_12_gram664
private theorem box17503_12_gram662_checked : box17503_12_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram662_run box17503_12_gram662_left_eq box17503_12_gram662_right_eq box17503_12_gram663_checked box17503_12_gram664_checked

def box17503_12_gram658 : Tree 11 := .split 5 0xa0419041408191a484a1 8 10 (-174951694146126) box17503_12_gram659 box17503_12_gram662
private theorem box17503_12_gram658_checked : box17503_12_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram650_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram658_run box17503_12_gram658_left_eq box17503_12_gram658_right_eq box17503_12_gram659_checked box17503_12_gram662_checked

def box17503_12_gram650 : Tree 11 := .split 1 0x8031 1 10 (125243122861795) box17503_12_gram651 box17503_12_gram658
private theorem box17503_12_gram650_checked : box17503_12_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram640_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram650_run box17503_12_gram650_left_eq box17503_12_gram650_right_eq box17503_12_gram651_checked box17503_12_gram658_checked

def box17503_12_gram640 : Tree 11 := .split 6 0xa28582a5a28582a5a28582a5 1 8 (55018027423748) box17503_12_gram641 box17503_12_gram650
theorem box17503_12_gram640_checked : box17503_12_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram639_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram640_run box17503_12_gram640_left_eq box17503_12_gram640_right_eq box17503_12_gram641_checked box17503_12_gram650_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
